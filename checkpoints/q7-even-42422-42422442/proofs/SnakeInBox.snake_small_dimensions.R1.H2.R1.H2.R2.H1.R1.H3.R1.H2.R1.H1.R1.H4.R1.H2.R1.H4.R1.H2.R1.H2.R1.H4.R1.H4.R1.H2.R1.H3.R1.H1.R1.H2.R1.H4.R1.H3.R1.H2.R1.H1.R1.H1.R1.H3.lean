import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597612) (lf 57349) (lf 57349)) (node (lf 66524816023577) (lf 1117015864433901664) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369933) (lf 1153025967338799112) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675216444) (lf 855785088431390776) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2080497675) (lf 112163272949836) (lf 2080497675) (lf 2080497675)) (node (lf 141300197744801) (lf 9150422830154240180278) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449927719) (lf 1153011674090078222) (lf 7449927719) (lf 7449927719)) (lf 3522835)) (node (node (lf 160531180961796) (lf 918836583665713176) (lf 160531180961796) (lf 160531180961796)) (node (lf 13893214411) (lf 9150666030031676768320) (lf 13893214411) (lf 13893214411)) (node (lf 139104396091621) (lf 1044936279357980728) (lf 139104396091621) (lf 139104396091621)) (lf 3424585)) (node (node (lf 130304007577741) (lf 1008908577555300382) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898653896) (lf 950363986791481392) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007157) (lf 9003083054849314373668) (lf 2007157) (lf 2007157)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 13087752250) (lf 4630618117) (lf 4630618117)) (node (lf 34638710399019) (lf 112162668904506) (lf 34638710399019) (lf 34638710399019)) (node (lf 140752589619360) (lf 747685508469276684) (lf 140752589619360) (lf 140752589619360)) (node (lf 16846348479) (lf 1062953972912341052) (lf 16846348479) (lf 16846348479))) (node (node (lf 149536802701320) (lf 1135030264486920288) (lf 149536802701320) (lf 149536802701320)) (node (lf 42336097181701) (lf 9298086854736732602422) (lf 42336097181701) (lf 42336097181701)) (node (lf 66528037642313) (lf 8560145012202737745934) (lf 66528037642313) (lf 66528037642313)) (lf 3227941)) (node (node (lf 127005875298439) (lf 1008918473160097816) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912724082885) (lf 1135020364117213262) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929871) (lf 114362363936836) (lf 62129856929871) (lf 62129856929871)) (lf 3424597)) (node (node (lf 11289668611578869858322) (lf 1117004865827602462) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974871) (lf 116012436930622) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 1153051258119880742) (lf 8121147447) (lf 8121147447)) (lf 136352529055779))) (node (node (node (lf 7305658333200028598407) (lf 864791194952532022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1126004372998013082) (lf 113263120072776) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 1153019370537369612) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 1153029269497610302) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330573028832560988168) (lf 136347495153688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15503794375) (lf 9298059835337991585850) (lf 15503794375) (lf 15503794375)) (node (lf 16712081641) (lf 114360216453156) (lf 16712081641) (lf 16712081641)) (lf 3195187)) (node (node (lf 15637880997) (lf 1409054) (lf 15637880997) (lf 15637880997)) (node (lf 12322848423038629232654) (lf 114358739427342) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13577312605488510992432) (lf 1099009161700474990) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3514795)) (node (node (lf 2007205) (lf 13691617356) (lf 2007205) (lf 2007205)) (node (lf 5973385241) (lf 720652915320127496) (lf 5973385241) (lf 5973385241)) (node (lf 113643491687329514818043960) (lf 1071971071932874794) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 109964249595928))) (node (node (node (lf 13624254603) (lf 1116994973108994106) (lf 13624254603) (lf 13624254603)) (node (lf 12953575607) (lf 138552290541646) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 1153052355886694412) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 140753059315816) (lf 3293443) (lf 3293443))) (node (node (lf 10551960965571011592206) (lf 13690830872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 119311039013061) (lf 9298167921729048674362) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 96767761154096) (lf 16040943787) (lf 16040943787)) (lf 3350935)) (node (node (lf 102815948431499) (lf 15033171998) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071970524325265550) (lf 950356289404665892) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057660081) (lf 1062939679261163556) (lf 132507057660081) (lf 132507057660081)) (lf 3162479)) (node (node (lf 135802505339063) (lf 1008908582655885370) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007691) (lf 1098966279136378888) (lf 1007691) (lf 1007691)) (node (lf 8255332411) (lf 1044949474571255856) (lf 8255332411) (lf 8255332411)) (lf 102265520603166)))) (node (node (node (node (lf 155659) (lf 112161730093132) (lf 155659) (lf 155659)) (node (lf 12953526455) (lf 102266795671606) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 1062963870396416008) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 936856486981173304) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5301854223) (lf 1135019267223158860) (lf 5301854223) (lf 5301854223)) (node (lf 869299194036617376) (lf 864791189650931766) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577798375) (lf 936842190511226894) (lf 16577798375) (lf 16577798375)) (lf 3424537)) (node (node (lf 1417381) (lf 1080966172666970136) (lf 1417381) (lf 1417381)) (node (lf 13893197963) (lf 1135017065582329928) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 104464342564924) (lf 139104396091565) (lf 139104396091565)) (lf 3342667)) (node (node (lf 8707655931444491223180) (lf 927847081589604382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 1044951123838697520) (lf 1728707) (lf 1728707)) (node (lf 68727597867109) (lf 9002776811174164250662) (lf 68727597867109) (lf 68727597867109)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 13691805772) (lf 2617319431) (lf 2617319431)) (node (lf 67624059232299) (lf 131953878499386) (lf 67624059232299) (lf 67624059232299)) (node (lf 876645) (lf 114359947853836) (lf 876645) (lf 876645)) (node (lf 140754267586750) (lf 140750642249788) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 1677910035) (lf 1135043458626453624) (lf 1677910035) (lf 1677910035)) (node (lf 97926681115943859833552900) (lf 9150593966940080570422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803303) (lf 1153029266276384782) (lf 136905372803303) (lf 136905372803303)) (lf 3162407)) (node (node (lf 11208532105) (lf 113255335444504) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 1135043453861691476) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194347) (lf 127557308776552) (lf 16175194347) (lf 16175194347)) (lf 3359063)) (node (node (lf 12550856883) (lf 1135020364117164062) (lf 12550856883) (lf 12550856883)) (node (lf 2023641) (lf 129756331606111) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 8707664936990316838954) (lf 16712130743) (lf 16712130743)) (lf 11543273496))) (node (node (node (lf 9740205143286557491204) (lf 1008913531129298998) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1423205656265465914) (lf 136352864600136) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1925283) (lf 140746884087820) (lf 1925283) (lf 1925283)) (node (lf 141304224686305) (lf 1153051259730493502) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 2080595987) (lf 102266124582936) (lf 2080595987) (lf 2080595987)) (node (lf 8486430125394151096454) (lf 8855355991966666555450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 792724804620124198) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 15637815433) (lf 11543412766) (lf 15637815433) (lf 15637815433)) (node (lf 131405666967755) (lf 116009886548010) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419363565) (lf 936842191987621924) (lf 141303419363565) (lf 141303419363565)) (lf 3309923)) (node (node (lf 34638441930791) (lf 16107536496) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 6051171642093026263048) (lf 8120901705) (lf 8120901705)) (node (lf 141303956185305) (lf 1153051258388316202) (lf 141303956185305) (lf 141303956185305)) (lf 13086916632))) (node (node (node (lf 11476885643) (lf 927847087293972544) (lf 11476885643) (lf 11476885643)) (node (lf 35738356260921) (lf 16912449620) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 792721504877281294) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 1153051262549065832) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572064459407374) (lf 16107044888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668971721) (lf 8855337980866691924032) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727060930667) (lf 1044931881311469616) (lf 68727060930667) (lf 68727060930667)) (lf 3473729)) (node (node (lf 1053944578930204834) (lf 837769590141796382) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 123709085573321) (lf 950356289807319082) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419117745) (lf 8707718976887310499876) (lf 141303419117745) (lf 141303419117745)) (lf 3408241)) (node (node (lf 100617327796375) (lf 927851485944463432) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 1153011673687425032) (lf 1728715) (lf 1728715)) (node (lf 16980599019) (lf 1153049059767681072) (lf 16980599019) (lf 16980599019)) (lf 112161125400606)))) (node (node (node (node (lf 1597575) (lf 131954482970736) (lf 1597575) (lf 1597575)) (node (lf 136902151184567) (lf 113261912113206) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818524) (lf 9003056017858387312648) (lf 193520556818524) (lf 193520556818524)) (node (lf 139105000128748) (lf 1098992670636671032) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 13825597578) (lf 1135020366734786638) (lf 13825597578) (lf 13825597578)) (node (lf 1597507) (lf 9150485880549023481910) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 936846588557803534) (lf 16040911015) (lf 16040911015)) (lf 3359007)) (node (node (lf 1324087979878400006) (lf 105558753935384) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 42336231399437) (lf 8855365009061525962828) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127393965) (lf 129753110380604) (lf 139104127393965) (lf 139104127393965)) (lf 3457357)) (node (node (lf 1450033) (lf 1116998268757737502) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230546) (lf 1062965522885083192) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104933028083) (lf 1062940778772791334) (lf 139104933028083) (lf 139104933028083)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (node (lf 105015911276715) (lf 112163071557696) (lf 105015911276715) (lf 105015911276715)) (node (lf 106994141370981130044981282) (lf 936838891842076684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 17181573180) (lf 17249050873) (lf 17249050873))) (node (node (lf 3691241495) (lf 102258473943064) (lf 3691241495) (lf 3691241495)) (node (lf 125357748953282) (lf 7600923351756606799930) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257865) (lf 140751448162318) (lf 15638257865) (lf 15638257865)) (lf 3162411)) (node (node (lf 15637815463) (lf 123151745450008) (lf 15637815463) (lf 15637815463)) (node (lf 130305886822541) (lf 116009886015530) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 17181573280) (lf 16040911055) (lf 16040911055)) (lf 3440987)) (node (node (lf 1515699) (lf 1080987063388209182) (lf 1515699) (lf 1515699)) (node (lf 1728663) (lf 1062977069569114216) (lf 1728663) (lf 1728663)) (node (lf 2023607) (lf 1062942977796046890) (lf 2023607) (lf 2023607)) (lf 100066497314840))) (node (node (node (lf 1006739467) (lf 900822190994817082) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 936856484028383244) (lf 1876069) (lf 1876069)) (node (lf 141303956119745) (lf 1071971073677705284) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1269899) (lf 123156845821976) (lf 1269899) (lf 1269899)) (node (lf 57729259986953) (lf 8855364999165921312826) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 801734202898137130) (lf 7315742763) (lf 7315742763)) (lf 3326265)) (node (node (lf 1044931881714614408) (lf 138550008840222) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 131405666967695) (lf 116011631378500) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074417) (lf 9002803831672416895012) (lf 132507192074417) (lf 132507192074417)) (lf 3228009)) (node (node (lf 34638307581975) (lf 100067101540406) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 738678308946083848) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812229816) (lf 936849889374437424) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 136352529055768))) (node (node (node (lf 5167489035) (lf 1080971125838446656) (lf 5167489035) (lf 5167489035)) (node (lf 1441187619047702584) (lf 136355548954736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 114359947870222) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 1153055660864077932) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 918834384642424856) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 8855355995265201438784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788193594314408036) (lf 140749300826160) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178821)) (node (node (lf 97318390292645) (lf 927841584031383582) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579145) (lf 950363986388828202) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818463007429755056) (lf 1153029267752779812) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3506545)) (node (node (lf 9076653869361651925158) (lf 927853684967718988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 1153018270757289992) (lf 1663131) (lf 1663131)) (node (lf 2056379) (lf 1153022671622438962) (lf 2056379) (lf 2056379)) (lf 123156241842206)))) (node (node (node (node (lf 872488965) (lf 136352529481848) (lf 872488965) (lf 872488965)) (node (lf 2039993) (lf 136351656640566) (lf 2039993) (lf 2039993)) (node (lf 141302345441441) (lf 720654015100207116) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249034431) (lf 9003083065844430651448) (lf 17249034431) (lf 17249034431))) (node (node (lf 3288457225) (lf 136352529055828) (lf 3288457225) (lf 3288457225)) (node (lf 1630403) (lf 9150503894947532996662) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 114358739238926) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 10847144912192639614982) (lf 1117002666804314136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249052438445024641036) (lf 9150593979034708475980) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298240007368015970476) (lf 882809991307231294) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3457359)) (node (node (lf 16174686381) (lf 1135017065582231582) (lf 16174686381) (lf 16174686381)) (node (lf 680007) (lf 17180549180) (lf 680007) (lf 680007)) (node (lf 16712114405) (lf 936856485773213734) (lf 16712114405) (lf 16712114405)) (lf 3473789))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (node (lf 138001528610987) (lf 131954281152576) (lf 138001528610987) (lf 138001528610987)) (node (lf 1876163) (lf 1153012773467504652) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 140753326932028) (lf 17249018097) (lf 17249018097))) (node (node (lf 31337759301641) (lf 113254932398104) (lf 31337759301641) (lf 31337759301641)) (node (lf 6912860231) (lf 7527172404258653405242) (lf 6912860231) (lf 6912860231)) (node (lf 136904835899593) (lf 1153052356020912142) (lf 136904835899593) (lf 136904835899593)) (lf 3178801)) (node (node (lf 12416589989) (lf 1080987063388209176) (lf 12416589989) (lf 12416589989)) (node (lf 1062962225558880396) (lf 950352989259120652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946225) (lf 140753058922600) (lf 62129856946225) (lf 62129856946225)) (lf 3408225)) (node (node (lf 2007219) (lf 12215222326) (lf 2007219) (lf 2007219)) (node (lf 1108004269683425430) (lf 1099008065611399276) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 66528306077753) (lf 1153025969620500522) (lf 66528306077753) (lf 66528306077753)) (lf 102259078152216))) (node (node (node (lf 5033517067) (lf 102260219002915) (lf 5033517067) (lf 5033517067)) (node (lf 34638576148511) (lf 13825114190) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258149) (lf 1071971069919608844) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 1153051260133146692) (lf 3187075) (lf 3187075))) (node (node (lf 10805797005) (lf 12214255640) (lf 10805797005) (lf 10805797005)) (node (lf 12101532535098123534344) (lf 1116994970223018042) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726091) (lf 114360619106346) (lf 15906726091) (lf 15906726091)) (lf 3277117)) (node (node (lf 1342104577679573002) (lf 13422362654) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1071971074416656582) (lf 17181179987) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419347177) (lf 1153019372147982372) (lf 141303419347177) (lf 141303419347177)) (lf 3195245)) (node (node (lf 93696104730989123407757334) (lf 1135007173199233078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007709) (lf 855771899257929736) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 1062946276330930224) (lf 2056315) (lf 2056315)) (lf 13087637534))) (node (node (node (lf 13758472331) (lf 1117002671837872200) (lf 13758472331) (lf 13758472331)) (node (lf 106115691389089) (lf 7527109351664846848054) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074085041038983332) (lf 1098966279539032078) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440913)) (node (node (lf 1368227) (lf 1080963973643681816) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 9150512907644345892928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104396091627) (lf 140749435043890) (lf 139104396091627) (lf 139104396091627)) (lf 3342661)) (node (node (lf 130303739125925) (lf 1116992771199516702) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322191048) (lf 1062965521945559082) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16846332147) (lf 1098992669294493732) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 1515577) (lf 131952938975316) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 114358336585736) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366077) (lf 1153025970157371442) (lf 68727329366077) (lf 68727329366077)) (lf 136352529055774))))) (node (node (node (node (node (lf 90117) (lf 107214598930486) (lf 90117) (lf 90117)) (node (lf 1405158271937331224) (lf 1135030262943416416) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 794719) (lf 936856483759947784) (lf 794719) (lf 794719)) (node (lf 14020088513050138345532) (lf 114361557811256) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5301723147) (lf 1008918479804039244) (lf 5301723147) (lf 5301723147)) (node (lf 106115288670369) (lf 9297996782744185028662) (lf 106115288670369) (lf 106115288670369)) (node (lf 7986798631) (lf 7010510423617259749390) (lf 7986798631) (lf 7986798631)) (lf 3277079)) (node (node (lf 160535408844834) (lf 927843783054671896) (lf 160535408844834) (lf 160535408844834)) (node (lf 15772262603) (lf 9150503904843137646664) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 1062950677867495480) (lf 132507057823949) (lf 132507057823949)) (lf 3457353)) (node (node (lf 130303739076749) (lf 1116994970222805022) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 950367285326413872) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 1153052357497307172) (lf 68727597867123) (lf 68727597867123)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (node (lf 33539064487979) (lf 113262180548666) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589553824) (lf 792721504743063564) (lf 140752589553824) (lf 140752589553824)) (node (lf 16846282943) (lf 140750239547452) (lf 16846282943) (lf 16846282943))) (node (node (lf 3422740499) (lf 1117024659922944112) (lf 3422740499) (lf 3422740499)) (node (lf 46734143692805) (lf 1008906378532257846) (lf 46734143692805) (lf 46734143692805)) (node (lf 13282196226605860044900) (lf 8707718964792682594318) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260709)) (node (node (lf 1035927981061849222) (lf 1080976068271767576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323595) (lf 9150666037728258162766) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143666995278) (lf 1044942876427747396) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3473749)) (node (node (lf 11289920815357227327522) (lf 1135019264605519902) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 103367511432038938879508502) (lf 116012436979780) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130803) (lf 1153052357631524902) (lf 16712130803) (lf 16712130803)) (lf 10938990616))) (node (node (node (lf 1122313) (lf 878307492667850806) (lf 1122313) (lf 1122313)) (node (lf 1126002723126591642) (lf 13422461000) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892515) (lf 1153022669072302092) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 1044949475510779966) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573028832560988168) (lf 138546786844696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13490512007) (lf 7600977394952135344186) (lf 13490512007) (lf 13490512007)) (node (lf 16175145161) (lf 1062939682751217700) (lf 16175145161) (lf 16175145161)) (lf 3227955)) (node (node (lf 15637717129) (lf 100067101294622) (lf 15637717129) (lf 15637717129)) (node (lf 12322920488879339945998) (lf 116012436537358) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171696) (lf 140753461575790) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3539297)) (node (node (lf 134152768077988) (lf 13825835086) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510288969) (lf 936825697433911304) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543862660726840) (lf 1098992669697146922) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 112163272884248))) (node (node (node (lf 10403045515) (lf 1135009371618508858) (lf 10403045515) (lf 10403045515)) (node (lf 12819325111) (lf 15033172052) (lf 12819325111) (lf 12819325111)) (node (lf 6778560549) (lf 1153055654421626892) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 140753327751276) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399830) (lf 13825064984) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035269) (lf 9150666026733141884986) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 855780696961564720) (lf 16846250155) (lf 16846250155)) (lf 3375425)) (node (node (lf 129205167038635) (lf 16107044894) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858317001) (lf 116012436717604) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419314385) (lf 1071946878650122276) (lf 141303419314385) (lf 141303419314385)) (lf 3285391)) (node (node (lf 105015642841255) (lf 1080966176693944378) (lf 105015642841255) (lf 105015642841255)) (node (lf 614427) (lf 140748226887688) (lf 614427) (lf 614427)) (node (lf 8255266875) (lf 1071971072335527984) (lf 8255266875) (lf 8255266875)) (lf 105564055535646)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156846370912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515703) (lf 105565330604086) (lf 1515703) (lf 1515703)) (node (lf 1585320401457348696) (lf 1071971069651173384) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1153060609606975724) (lf 9002893914660080746552) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9597698182) (lf 1135019269370642508) (lf 9597698182) (lf 9597698182)) (node (lf 1153027620231119024) (lf 8855301946572114755638) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257863) (lf 1153014972625010702) (lf 15638257863) (lf 15638257863)) (lf 3473689)) (node (node (lf 1876133) (lf 1116994970222805016) (lf 1876133) (lf 1876133)) (node (lf 8634004080183119200394) (lf 9298167929425630068808) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057627309) (lf 107762877497404) (lf 132507057627309) (lf 132507057627309)) (lf 3375437)) (node (node (lf 1062946280693907596) (lf 105558753935390) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1990867) (lf 1062965522348212272) (lf 1990867) (lf 1990867)) (node (lf 68727597867093) (lf 936845490656772134) (lf 68727597867093) (lf 68727597867093)) (lf 3539321))) (node (node (node (lf 2617368583) (lf 13826023502) (lf 2617368583) (lf 2617368583)) (node (lf 34638576115755) (lf 136351925076026) (lf 34638576115755) (lf 34638576115755)) (node (lf 876647) (lf 1071944681640542220) (lf 876647) (lf 876647)) (node (lf 140754267521214) (lf 127557308317756) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 2080579607) (lf 11542970392) (lf 2080579607) (lf 2080579607)) (node (lf 125907840344261) (lf 9298167919530025418806) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145191) (lf 1044949472289554446) (lf 16175145191) (lf 16175145191)) (lf 3211559)) (node (node (lf 15637733541) (lf 1080977167783411736) (lf 15637733541) (lf 15637733541)) (node (lf 130306155323589) (lf 9150666047623862812768) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 129756332032108) (lf 16175194343) (lf 16175194343)) (lf 3424599)) (node (node (lf 16308953267) (lf 123151745450014) (lf 16308953267) (lf 16308953267)) (node (lf 1777815) (lf 134154580263028) (lf 1777815) (lf 1777815)) (node (lf 2023667) (lf 1153019372550635562) (lf 2023667) (lf 2023667)) (lf 13087637528))) (node (node (node (lf 13490004103) (lf 1135014320695902262) (lf 13490004103) (lf 13490004103)) (node (lf 1423205656265465914) (lf 138551887888456) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990851) (lf 936853185493450764) (lf 1990851) (lf 1990851)) (node (lf 141304224555201) (lf 1153052359242137662) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 2080595979) (lf 109962706092056) (lf 2080595979) (lf 2080595979)) (node (lf 1646665) (lf 9150503897146556252218) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 855775199403425830) (lf 7449976939) (lf 7449976939)) (lf 3506487)) (node (node (lf 15637880969) (lf 123156845821982) (lf 15637880969) (lf 15637880969)) (node (lf 114912858300559) (lf 116010289201200) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 1153014974101405732) (lf 132507192107217) (lf 132507192107217)) (lf 3342691)) (node (node (lf 31339772698647) (lf 16644407416) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 6272532570977943535624) (lf 5973286937) (lf 5973286937)) (node (lf 141303956185273) (lf 1153052357899960362) (lf 141303956185273) (lf 141303956185273)) (lf 123158389325848))) (node (node (node (lf 13624500363) (lf 927848738507571264) (lf 13624500363) (lf 13624500363)) (node (lf 35738356260913) (lf 131956428636256) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 828750301896310798) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 1153052362060709992) (lf 3547567) (lf 3547567))) (node (node (lf 15101075617) (lf 16643981336) (lf 15101075617) (lf 15101075617)) (node (lf 119311039013001) (lf 9150485886046581620800) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129722712141) (lf 1062946279820984368) (lf 62129722712141) (lf 62129722712141)) (lf 3506497)) (node (node (lf 1053936882281627786) (lf 864791188308672542) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595529) (lf 950357389318963242) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818464107210014896) (lf 8781505953182282924068) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3441009)) (node (node (lf 105015642742935) (lf 109962706190408) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 936839991085285384) (lf 2056403) (lf 2056403)) (node (lf 16980598971) (lf 1153051258790969392) (lf 16980598971) (lf 16980598971)) (lf 112163272884254)))) (node (node (node (node (lf 1335435) (lf 136350985551907) (lf 1335435) (lf 1335435)) (node (lf 16711622839) (lf 12214501430) (lf 16711622839) (lf 16711622839)) (node (lf 193520556818520) (lf 1153049057083326472) (lf 193520556818520) (lf 193520556818520)) (node (lf 140754468897004) (lf 140751448506424) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 13825597574) (lf 123158389325908) (lf 13825597574) (lf 13825597574)) (node (lf 565315) (lf 918834385179476022) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1153019370671587342) (lf 16577781927) (lf 16577781927)) (lf 3408159)) (node (node (lf 1324114369164140578) (lf 1116998268757737496) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 51132458639373) (lf 9298086866831360507980) (lf 51132458639373) (lf 51132458639373)) (node (lf 9298240007368016167116) (lf 130852622024764) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359055)) (node (node (lf 7583834161) (lf 1135012667535654942) (lf 7583834161) (lf 7583834161)) (node (lf 729159) (lf 1098994319904112696) (lf 729159) (lf 729159)) (node (lf 16712114419) (lf 140748628918310) (lf 16712114419) (lf 16712114419)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 105015911276699) (lf 113262583201856) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892581) (lf 1153011673955860492) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 1062977062656868412) (lf 17249050865) (lf 17249050865))) (node (node (lf 84022336846697872777953286) (lf 105557411479576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125358017388738) (lf 864793388674187322) (lf 125358017388738) (lf 125358017388738)) (node (lf 136905372803301) (lf 9003056021156922195982) (lf 136905372803301) (lf 136905372803301)) (lf 3195179)) (node (node (lf 12416508041) (lf 131948912214040) (lf 12416508041) (lf 12416508041)) (node (lf 1062963875027697860) (lf 950352988990685192) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080995317913796814) (lf 1062977066146562152) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3490139)) (node (node (lf 16443187379) (lf 1135030259721961502) (lf 16443187379) (lf 16443187379)) (node (lf 2023623) (lf 1071984268823871592) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 140748897353770) (lf 16577781943) (lf 16577781943)) (lf 107214597963800))) (node (node (node (lf 2885787659) (lf 918836589504331834) (lf 2885787659) (lf 2885787659)) (node (lf 35738356244535) (lf 131955086458956) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315726437) (lf 1153029266142167052) (lf 7315726437) (lf 7315726437)) (node (lf 141303419248833) (lf 140751448604740) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1532059) (lf 131952938975256) (lf 1532059) (lf 1532059)) (node (lf 57729259970569) (lf 9150512904345811009594) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 828755800662409258) (lf 7449960491) (lf 7449960491)) (lf 3359035)) (node (node (lf 1044936279761125512) (lf 12214255646) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 113813078204559) (lf 14161674400) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419363537) (lf 1153018272636338212) (lf 141303419363537) (lf 141303419363537)) (lf 3309929)) (node (node (lf 93694038668630720082395158) (lf 1008906383632629814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885001) (lf 747685508200841224) (lf 16711885001) (lf 16711885001)) (node (lf 9187586568371679461560) (lf 9002839867066505691184) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 138549404860440))) (node (node (node (lf 5167489029) (lf 918844288233209928) (lf 5167489029) (lf 5167489029)) (node (lf 1441187619047702576) (lf 138554572243056) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 1044923084010487822) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 1153055660998295662) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 927841584031383576) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 9150503900445091135552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429734148749317144652) (lf 97867272781874) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3195205)) (node (node (lf 97318390292621) (lf 100061195714590) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 950367284923760682) (lf 132506252353741) (lf 132506252353741)) (node (lf 1990771) (lf 1044949473765949476) (lf 1990771) (lf 1990771)) (lf 3539313)) (node (node (lf 9076653869361651925142) (lf 1117004869317623884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056347) (lf 936846588155150344) (lf 2056347) (lf 2056347)) (node (lf 16846315707) (lf 1062947375842558002) (lf 16846315707) (lf 16846315707)) (lf 123158389325854)))) (node (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (node (lf 16711688377) (lf 138550679928886) (lf 16711688377) (lf 16711688377)) (node (lf 141302345375905) (lf 936826797213990924) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249001711) (lf 1153052358839484472) (lf 17249001711) (lf 17249001711))) (node (node (lf 3288440841) (lf 138551552344148) (lf 3288440841) (lf 3288440841)) (node (lf 1663171) (lf 9298077847537477845046) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1062927584633257998) (lf 66528037642343) (lf 66528037642343)) (lf 3522847)) (node (node (lf 12282290311) (lf 1135017065582231576) (lf 12282290311) (lf 12282290311)) (node (lf 12249124496039062568972) (lf 9298167931624653324364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298226494919463764140) (lf 114361961283646) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539279)) (node (node (lf 132504104607917) (lf 927853678659469342) (lf 132504104607917) (lf 132504104607917)) (node (lf 679959) (lf 17181597756) (lf 679959) (lf 679959)) (node (lf 16980549861) (lf 1071971071664439334) (lf 16980549861) (lf 16980549861)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 16913031292) (lf 13355835527) (lf 13355835527)) (node (lf 855786745484361882) (lf 136352327729216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 936842190377009164) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 140753461166140) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261038683667218440) (lf 5637390360) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 5302181895) (lf 900822185693216826) (lf 5302181895) (lf 5302181895)) (node (lf 16712016101) (lf 1153055654555844622) (lf 16712016101) (lf 16712016101)) (lf 3211569)) (node (node (lf 11879620745) (lf 1117015860944044056) (lf 11879620745) (lf 11879620745)) (node (lf 1062963875027648652) (lf 116012436520972) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856913457) (lf 1071986464424575084) (lf 62129856913457) (lf 62129856913457)) (lf 3440993)) (node (node (lf 1515685) (lf 12483657786) (lf 1515685) (lf 1515685)) (node (lf 6510288981) (lf 140753327775852) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543863466164312) (lf 936856486041649194) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 107214866432024))) (node (node (node (lf 9597722763) (lf 102265520816186) (lf 9597722763) (lf 9597722763)) (node (lf 1432179870104240182) (lf 123159127523406) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 7852630117) (lf 140751448145932) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 1153052359644790852) (lf 3219847) (lf 3219847))) (node (node (lf 1269901) (lf 12482723864) (lf 1269901) (lf 1269901)) (node (lf 12101532535098123517960) (lf 1135009369000935482) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726059) (lf 1062942981286101034) (lf 15906726059) (lf 15906726059)) (lf 3326269)) (node (node (lf 1342130966965346338) (lf 13690830878) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 936862535504150670) (lf 17181597856) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057856689) (lf 9002839860469435924516) (lf 132507057856689) (lf 132507057856689)) (lf 3244397)) (node (node (lf 101717107957911) (lf 900822191598796858) (lf 101717107957911) (lf 101717107957911)) (node (lf 761883) (lf 114359947821064) (lf 761883) (lf 761883)) (node (lf 8389615731) (lf 140749300006960) (lf 8389615731) (lf 8389615731)) (lf 1597470))) (node (node (node (lf 13758734477) (lf 1135017068199903304) (lf 13758734477) (lf 13758734477)) (node (lf 141300197744825) (lf 837769591886659638) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 140748226936846) (lf 1892455) (lf 1892455)) (lf 3457297)) (node (node (lf 1400995) (lf 1116992771199516696) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1080969471202066496) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 101165807665208) (lf 132507057873069) (lf 132507057873069)) (lf 3293511)) (node (node (lf 130303739125901) (lf 1135007169977434142) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080978823360118984) (lf 1071972721200316458) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443662515) (lf 140751448342564) (lf 16443662515) (lf 16443662515)) (lf 3342709)) (node (node (lf 35737953558553) (lf 136350985551956) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 1062924286098374664) (lf 8389402717) (lf 8389402717)) (node (lf 68726792364093) (lf 1153029268692303922) (lf 68726792364093) (lf 68726792364093)) (lf 138549404860446))))) (node (node (node (node (node (lf 90119) (lf 102266125443130) (lf 90119) (lf 90119)) (node (lf 1405189058732695606) (lf 1117024660526923888) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778319) (lf 8560172030501967134728) (lf 778319) (lf 778319)) (node (lf 14020088509751603462204) (lf 1062950674377441336) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 2080497671) (lf 1080976073842098252) (lf 2080497671) (lf 2080497671)) (node (lf 141300197695649) (lf 7379562420672666271798) (lf 141300197695649) (lf 141300197695649)) (node (lf 6912794663) (lf 936839991487938574) (lf 6912794663) (lf 6912794663)) (lf 3375385)) (node (node (lf 1315106069256880132) (lf 102260219002904) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758980235) (lf 9298077857433082495048) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 1071957877122252856) (lf 132507057823917) (lf 132507057823917)) (lf 3490121)) (node (node (lf 792728653582860428) (lf 1135009369000722462) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 696403) (lf 114361021128752) (lf 696403) (lf 696403)) (node (lf 66528306159701) (lf 1153055656032239652) (lf 66528306159701) (lf 66528306159701)) (lf 3449251))) (node (node (node (lf 1105927) (lf 13423370312) (lf 1105927) (lf 1105927)) (node (lf 33539064487963) (lf 12482936890) (lf 33539064487963) (lf 33539064487963)) (node (lf 1153045214162190496) (lf 87970325954572) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 16577847487) (lf 114362363183164) (lf 16577847487) (lf 16577847487))) (node (node (lf 10109185075051814371347) (lf 1117024662070427760) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 97926681079912863791333380) (lf 1080963973643927606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040712) (lf 1153025967741452302) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309861)) (node (node (lf 11879637157) (lf 1117004865827602456) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082829) (lf 1117015860944044116) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648379043718709350) (lf 1062957274937262148) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 3490133)) (node (node (lf 11289920813158002606098) (lf 113255335444510) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777875) (lf 140751649931332) (lf 1777875) (lf 1777875)) (node (lf 2040055) (lf 936845490925207594) (lf 2040055) (lf 2040055)) (lf 13086474264))) (node (node (node (lf 1677795333) (lf 918841538581725238) (lf 1677795333) (lf 1677795333)) (node (lf 68723839311931) (lf 123158724870216) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 114358605021196) (lf 1990891) (lf 1990891)) (node (lf 141304224751857) (lf 1062963874020294718) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1261056277933662216) (lf 1409048) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 15503843527) (lf 918836584202731578) (lf 15503843527) (lf 15503843527)) (node (lf 16712016073) (lf 1098968479770247204) (lf 16712016073) (lf 16712016073)) (lf 3309875)) (node (node (lf 12416589961) (lf 109962706092062) (lf 12416589961) (lf 12416589961)) (node (lf 12322920488879339913230) (lf 140751649488910) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662138928) (lf 140753864228980) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3162467)) (node (node (lf 1499191) (lf 1409108) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 1152998479547695112) (lf 8120967257) (lf 8120967257)) (node (lf 13872496542763149099064) (lf 140751448391722) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 113260637044760))) (node (node (node (lf 11476787339) (lf 900825489529700416) (lf 11476787339) (lf 11476787339)) (node (lf 105565935583414) (lf 16107044948) (lf 105565935583414) (lf 105565935583414)) (node (lf 15906709733) (lf 738678309348737038) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 140753461969006) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399822) (lf 688152) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455598217) (lf 7600959383852160712768) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 882802294725836848) (lf 15772246187) (lf 15772246187)) (lf 3408193)) (node (node (lf 129204227498123) (lf 16643981342) (lf 129204227498123) (lf 129204227498123)) (node (lf 123709085573325) (lf 140751649669156) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419314353) (lf 140748494700580) (lf 141303419314353) (lf 141303419314353)) (lf 3342703)) (node (node (lf 105015642841239) (lf 1116994973712973882) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007643) (lf 7010501413119470108680) (lf 1007643) (lf 1007643)) (node (lf 2072827) (lf 1098992670099800112) (lf 2072827) (lf 2072827)) (lf 109962102112286)))) (node (node (node (node (lf 1138823) (lf 123158389948512) (lf 1138823) (lf 1138823)) (node (lf 16711622839) (lf 109963377180726) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348696) (lf 1098992667415445512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140754468946164) (lf 1153029269094957112) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 113259295359110) (lf 1080977171206242382) (lf 113259295359110) (lf 113259295359110)) (node (lf 1153027620231119008) (lf 9298023804341949300790) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 936845489046159374) (lf 15638257831) (lf 15638257831)) (lf 3490073)) (node (node (lf 15369347237) (lf 1135009369000722456) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 9298239987019668127816) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 13959954492) (lf 139104127590573) (lf 139104127590573)) (lf 3391821)) (node (node (lf 1062944631225090188) (lf 1008911876090232862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 1071972721602969648) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329300565) (lf 1153018272770555942) (lf 68727329300565) (lf 68727329300565)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 1335380) (lf 4765048839) (lf 4765048839)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 140748226920460) (lf 942183) (lf 942183)) (node (lf 140753999085758) (lf 129756331606076) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 3691192343) (lf 245784) (lf 3691192343) (lf 3691192343)) (node (lf 112163609419970) (lf 9298276005921082507318) (lf 112163609419970) (lf 112163609419970)) (node (lf 136904835915977) (lf 1062963870799069198) (lf 136904835915977) (lf 136904835915977)) (lf 3227943)) (node (node (lf 12416589991) (lf 1117005965339246616) (lf 12416589991) (lf 12416589991)) (node (lf 114912724033677) (lf 9298276029010826690656) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194319) (lf 130855843659886) (lf 16175194319) (lf 16175194319)) (lf 3359067)) (node (node (lf 16308986035) (lf 136347495596062) (lf 16308986035) (lf 16308986035)) (node (lf 1728711) (lf 134154378182751) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 1153022671085568042) (lf 16577880247) (lf 16577880247)) (lf 1335320))) (node (node (node (lf 13422895238) (lf 864793393975787578) (lf 13422895238) (lf 13422895238)) (node (lf 173731159187514) (lf 113263388508236) (lf 173731159187514) (lf 173731159187514)) (node (lf 1990819) (lf 8560145011103226118156) (lf 1990819) (lf 1990819)) (node (lf 141303956250849) (lf 1044949475913433156) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 3959676955) (lf 113261241024536) (lf 3959676955) (lf 3959676955)) (node (lf 57729259987013) (lf 9298077849736501100602) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255283307) (lf 114360350670886) (lf 8255283307) (lf 8255283307)) (lf 3178809)) (node (node (lf 828759099600830600) (lf 131952938975262) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 131405666967751) (lf 10738098236) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107185) (lf 7010555471708161441828) (lf 132507192107185) (lf 132507192107185)) (lf 3178857)) (node (node (lf 65424767508519) (lf 16912842876) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901657) (lf 936826796945555464) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360920) (lf 1153055656434892842) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 131952334995480))) (node (node (node (lf 7453250302387237781643) (lf 1008911880586788928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35738356228145) (lf 136354475212896) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443613413) (lf 87970460172302) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 1153055660595642472) (lf 3293449) (lf 3293449))) (node (node (lf 15033958561) (lf 16912449560) (lf 15033958561) (lf 15033958561)) (node (lf 128107132035209) (lf 7600977398250670227520) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722662989) (lf 1071953479075741744) (lf 62129722662989) (lf 62129722662989)) (lf 3522881)) (node (node (lf 8633913990596238000266) (lf 900819985864507422) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353743) (lf 950360687853895722) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 1153025969217847332) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3457393)) (node (node (lf 135802505322663) (lf 1008916279237279816) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 936842190108573704) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 1153052358302613552) (lf 2056435) (lf 2056435)) (lf 113260637044766)))) (node (node (node (node (lf 1597579) (lf 136350985904248) (lf 1597579) (lf 1597579)) (node (lf 1581241) (lf 123157516910646) (lf 1581241) (lf 1581241)) (node (lf 141302345441489) (lf 1153051256106614792) (lf 141302345441489) (lf 141302345441489)) (node (lf 17249034487) (lf 1153049060304551992) (lf 17249034487) (lf 17249034487))) (node (node (lf 1006739465) (lf 131952334995540) (lf 1006739465) (lf 1006739465)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 936849887092736014) (lf 15503777959) (lf 15503777959)) (lf 3440927)) (node (node (lf 1324114368157466630) (lf 918844280247222296) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928551661581) (lf 1080976068271833164) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 134151156957244) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408207)) (node (node (lf 167133284139057) (lf 1008916274136809502) (lf 167133284139057) (lf 167133284139057)) (node (lf 974937) (lf 14161674300) (lf 974937) (lf 974937)) (node (lf 16980549875) (lf 936853187238281254) (lf 16980549875) (lf 16980549875)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 16107724912) (lf 13355786375) (lf 13355786375)) (node (lf 138001528610995) (lf 12885590080) (lf 138001528610995) (lf 138001528610995)) (node (lf 1925349) (lf 7010510422517748121612) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 140753058463804) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159239) (lf 109955994861592) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 8855301948771138011194) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 1153049057485979662) (lf 132506789388489) (lf 132506789388489)) (lf 3244331)) (node (node (lf 15637880999) (lf 136347495596056) (lf 15637880999) (lf 15637880999)) (node (lf 936861435992506508) (lf 116012436488200) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974385) (lf 1071984265401319528) (lf 1974385) (lf 1974385)) (lf 3318163)) (node (node (lf 1466533) (lf 1117024657037197342) (lf 1466533) (lf 1466533)) (node (lf 1630359) (lf 140753059340392) (lf 1630359) (lf 1630359)) (node (lf 2039929) (lf 936853187506716714) (lf 2039929) (lf 2039929)) (lf 102258473984024))) (node (node (node (lf 2885804043) (lf 918841538850160698) (lf 2885804043) (lf 2885804043)) (node (lf 35738356244511) (lf 136353133035596) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852597349) (lf 1044949472155336716) (lf 7852597349) (lf 7852597349)) (node (lf 9482761497348356702400) (lf 9003056050843736145988) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12550627467) (lf 136350985551896) (lf 12550627467) (lf 12550627467)) (node (lf 12101532535098123534404) (lf 1008908577555513402) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040960235) (lf 93469226270762) (lf 16040960235) (lf 16040960235)) (lf 3178813)) (node (node (lf 1044936280432230536) (lf 12482723870) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 131405532717199) (lf 129756533358700) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419363505) (lf 7010564478907416199204) (lf 141303419363505) (lf 141303419363505)) (lf 3342697)) (node (node (lf 93696104730989123407855654) (lf 1080963977670688822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354476007624) (lf 792721504474628104) (lf 136354476007624) (lf 136354476007624)) (node (lf 9445854497302006923448) (lf 1153022671488221232) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 138551552344088))) (node (node (node (lf 1207006482449645572) (lf 1008916280780783688) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1441187619047669808) (lf 138555109113976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547813) (lf 1062937482520002574) (lf 16443547813) (lf 16443547813)) (lf 3326221)) (node (node (lf 417827) (lf 100061195714584) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 9298077853035035983936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788191944845590604) (lf 855781796473192498) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3227973)) (node (node (lf 130304007577771) (lf 1008906378532012062) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353737) (lf 116012436766762) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852679219) (lf 1062963872275464228) (lf 7852679219) (lf 7852679219)) (lf 3178869)) (node (node (lf 9076626847213796245654) (lf 1117005968829251662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 137453047988378) (lf 1153019370268934152) (lf 137453047988378) (lf 137453047988378)) (node (lf 16846250171) (lf 140749434224690) (lf 16846250171) (lf 16846250171)) (lf 131954482479134)))) (node (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (node (lf 140752589619408) (lf 1152999579327774732) (lf 140752589619408) (lf 140752589619408)) (node (lf 17249001663) (lf 1153055657374416952) (lf 17249001663) (lf 17249001663))) (node (node (lf 149536802717708) (lf 1080987068958376032) (lf 149536802717708) (lf 149536802717708)) (node (lf 1613893) (lf 927841584434233398) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 140747018305550) (lf 62129454243913) (lf 62129454243913)) (lf 3178789)) (node (node (lf 15503646887) (lf 927853678659469336) (lf 15503646887) (lf 15503646887)) (node (lf 12249124504285601153036) (lf 9150666036628746534988) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007367613317292) (lf 1062953976402378814) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375445)) (node (node (lf 16174817457) (lf 1008918473160097822) (lf 16174817457) (lf 16174817457)) (node (lf 974919) (lf 17180647484) (lf 974919) (lf 974919)) (node (lf 1135043461982863588) (lf 140751448358950) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539325))) (node (node (node (lf 11208417415) (lf 837769597188259894) (lf 11208417415) (lf 11208417415)) (node (lf 1126004372998078634) (lf 138551351017536) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 936845488911941644) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 140753863868476) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261056275853262856) (lf 123151745007640) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 98531217785703672605851654) (lf 8855337977568157040698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 792723705108496420) (lf 15638241481) (lf 15638241481)) (lf 3244337)) (node (node (lf 15637815461) (lf 1135030259721961496) (lf 15637815461) (lf 15637815461)) (node (lf 1695823) (lf 140751649472524) (lf 1695823) (lf 1695823)) (node (lf 62129722695729) (lf 1099008062188847212) (lf 62129722695729) (lf 62129722695729)) (lf 3473761)) (node (node (lf 16443187365) (lf 12886310976) (lf 16443187365) (lf 16443187365)) (node (lf 5973385289) (lf 140753461993582) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164280) (lf 1153029268155433002) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 105564055535640))) (node (node (node (lf 10403029131) (lf 1080966176089964602) (lf 10403029131) (lf 10403029131)) (node (lf 106115691405495) (lf 131955220676686) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315693637) (lf 1153049057351761932) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 1062977069367787624) (lf 3252619) (lf 3252619))) (node (node (lf 1319053) (lf 12885426200) (lf 1319053) (lf 1319053)) (node (lf 114912455614661) (lf 8855446063959214129210) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 140748898172970) (lf 16846282987) (lf 16846282987)) (lf 3162431)) (node (node (lf 1342130965958639626) (lf 13825064990) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1071971074416656526) (lf 17181179999) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419347153) (lf 855774093315112996) (lf 141303419347153) (lf 141303419347153)) (lf 3309933)) (node (node (lf 135802102669491) (lf 927843789363068986) (lf 135802102669491) (lf 135802102669491)) (node (lf 680011) (lf 1062937482117349384) (lf 680011) (lf 680011)) (node (lf 8389615723) (lf 936856486444302384) (lf 8389615723) (lf 8389615723)) (lf 100066497314846))) (node (node (node (lf 112161729912970) (lf 1135017070347386952) (lf 112161729912970) (lf 112161729912970)) (node (lf 106115691323553) (lf 8264979114614571089974) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449944167) (lf 7010501416418004992014) (lf 7449944167) (lf 7449944167)) (lf 3490065)) (node (node (lf 1466531) (lf 1135007169977434136) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 1116998268757901376) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 855785095008075832) (lf 139104127639725) (lf 139104127639725)) (lf 3375433)) (node (node (lf 97318390243469) (lf 864793387331960862) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670284) (lf 1098994318964588586) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16846315699) (lf 1153049058962374692) (lf 16846315699) (lf 16846315699)) (lf 3252619)) (node (node (lf 66524816023607) (lf 138550008840276) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820749) (lf 140746615652360) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347548) (lf 140751448457266) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 138551552344094))))) (node (node (node (node (node (lf 155655) (lf 107214867365946) (lf 155655) (lf 155655)) (node (lf 1405189058262908952) (lf 1135039059036438640) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 778271) (lf 1044949471886901256) (lf 778271) (lf 778271)) (node (lf 139105067245805) (lf 140749836877880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5301723143) (lf 1117004870861127756) (lf 5301723143) (lf 5301723143)) (node (lf 141300197630113) (lf 7600923349557583544374) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040927463) (lf 1153012773601722382) (lf 16040927463) (lf 16040927463)) (lf 3408153)) (node (node (lf 1315106069256880132) (lf 1008908577555300376) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15772278987) (lf 1008916274136907848) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091597) (lf 140749837697080) (lf 139104396091597) (lf 139104396091597)) (lf 3539273)) (node (node (lf 1062946280693907620) (lf 918839882200645662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 679955) (lf 116012436815920) (lf 679955) (lf 679955)) (node (lf 68727329415253) (lf 936842192121839654) (lf 68727329415253) (lf 68727329415253)) (lf 3473785))) (node (node (node (lf 1006706695) (lf 13691543628) (lf 1006706695) (lf 1006706695)) (node (lf 67624059232307) (lf 123157785346106) (lf 67624059232307) (lf 67624059232307)) (node (lf 843877) (lf 855771899526365196) (lf 843877) (lf 843877)) (node (lf 140754267586798) (lf 1062957271447273532) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 1237015) (lf 1135039060579942512) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 8855446061760190873654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 936856484162600974) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3326245)) (node (node (lf 12416508069) (lf 1135019264605519896) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871749) (lf 1135039055815114836) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143666995278) (lf 140750643003460) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3539285)) (node (node (lf 11289920815357025861650) (lf 1117005965339246622) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777863) (lf 129756533751916) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 1153018273038991402) (lf 16712130791) (lf 16712130791)) (lf 11544059928))) (node (node (node (lf 4899151881) (lf 107214598209590) (lf 4899151881) (lf 4899151881)) (node (lf 173727132655674) (lf 131954818023496) (lf 173727132655674) (lf 173727132655674)) (node (lf 1925315) (lf 1062926485121630220) (lf 1925315) (lf 1925315)) (node (lf 141304224751841) (lf 1153049060707205182) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1269787) (lf 100067101294616) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 8265060181606887161914) (lf 13893165191) (lf 13893165191)) (node (lf 9150666052579048063176) (lf 140748495519780) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359031)) (node (node (lf 15637881009) (lf 113261241024542) (lf 15637881009) (lf 15637881009)) (node (lf 114912858300615) (lf 116009483894820) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657386792527921200) (lf 7010528450110397169700) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3228003)) (node (node (lf 31339772796967) (lf 15033794656) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 720654014831771656) (lf 6510288921) (lf 6510288921)) (node (lf 141303956283625) (lf 1153049059365027882) (lf 141303956283625) (lf 141303956283625)) (lf 10939432984))) (node (node (node (lf 13624270987) (lf 900827140743299136) (lf 13624270987) (lf 13624270987)) (node (lf 1581121) (lf 16643981396) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 765699907113009166) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 8781713156148537688168) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613777367054) (lf 15033171992) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595131529) (lf 900825484228100160) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 114361021759536) (lf 1941613) (lf 1941613)) (lf 3440961)) (node (node (lf 837764100167843978) (lf 16912449566) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132505178595533) (lf 950352991003951142) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 936853187104063524) (lf 132506789224625) (lf 132506789224625)) (lf 3375473)) (node (node (lf 135802505322675) (lf 1135009372222488634) (lf 135802505322675) (lf 135802505322675)) (node (lf 104576584825608356753915930) (lf 936838891573641224) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599027) (lf 140751448440880) (lf 16980599027) (lf 16980599027)) (lf 109964249595934)))) (node (node (node (node (lf 1335431) (lf 131952939393136) (lf 1335431) (lf 1335431)) (node (lf 12953526455) (lf 112162400469046) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457348696) (lf 140751448113160) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140754468946156) (lf 1062963873617641528) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 113259295359110) (lf 1080977173353726030) (lf 113259295359110) (lf 113259295359110)) (node (lf 1153027619828400288) (lf 900819986669961270) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16040911047) (lf 1153018271159943182) (lf 16040911047) (lf 16040911047)) (lf 3522841)) (node (node (lf 1368103) (lf 918839882200645656) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 9298276015816687157320) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 127554087092284) (lf 130307497500845) (lf 130307497500845)) (lf 3440973)) (node (node (lf 1062946280693858444) (lf 1080969471201902622) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544200349672429731908) (lf 140751649767472) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13724936103172250681444) (lf 114360349851686) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 1597524) (lf 9597689991) (lf 9597689991)) (node (lf 94905178124558541550600218) (lf 109964048269376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 7010501415318493364236) (lf 942187) (lf 942187)) (node (lf 137455464202430) (lf 130855843250236) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 2080563219) (lf 100059182252056) (lf 2080563219) (lf 2080563219)) (node (lf 1026932878649893058) (lf 7379562422871689527354) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16712016103) (lf 1071971070053826574) (lf 16712016103) (lf 16712016103)) (lf 3326247)) (node (node (lf 11879637129) (lf 1135020364117164056) (lf 11879637129) (lf 11879637129)) (node (lf 130306155323533) (lf 9298276037806919712880) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943823) (lf 134154378543220) (lf 16040943823) (lf 16040943823)) (lf 3391835)) (node (node (lf 1089973376620322978) (lf 138546787287070) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023635) (lf 17181573203) (lf 2023635) (lf 2023635)) (node (lf 2023655) (lf 114360618287146) (lf 2023655) (lf 2023655)) (lf 1597464))) (node (node (node (lf 1138699) (lf 878307492936286266) (lf 1138699) (lf 1138699)) (node (lf 173731159212093) (lf 13690896460) (lf 173731159212093) (lf 173731159212093)) (node (lf 8929278100447367282850) (lf 1153025967607234572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303956250817) (lf 1062963874422947908) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 3959644179) (lf 11543412760) (lf 3959644179) (lf 3959644179)) (node (lf 40136939708425) (lf 927843783457488954) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 792727003643379754) (lf 7315742795) (lf 7315742795)) (lf 3277113)) (node (node (lf 1044936280432230564) (lf 136350985551902) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912858267791) (lf 14161281084) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 936845490522554404) (lf 132507192074449) (lf 132507192074449)) (lf 3211625)) (node (node (lf 30239992635415) (lf 837769597792239670) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 1152999579059339272) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812360888) (lf 936846590839504944) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 131954482479128))) (node (node (node (lf 1155085) (lf 1080969474624847936) (lf 1155085) (lf 1155085)) (node (lf 35738222010417) (lf 138553498501216) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676933) (lf 855771899660582926) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 1153052362329145452) (lf 3178765) (lf 3178765))) (node (node (lf 303139) (lf 837769590141796376) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 8265060184905422045248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930637) (lf 1098975076840013872) (lf 68727060930637) (lf 68727060930637)) (lf 3547567)) (node (node (lf 1053944578863022218) (lf 918834384642424862) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123709085556937) (lf 116009885728810) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818464106941382832) (lf 936856485638996004) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3482023)) (node (node (lf 7010591510958326464662) (lf 1080973873275338824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 936845488643506184) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 1153055656837546032) (lf 2056427) (lf 2056427)) (lf 13086916638)))) (node (node (node (node (lf 106663500660870) (lf 136350985551939) (lf 106663500660870) (lf 106663500660870)) (node (lf 16711688377) (lf 131953610063926) (lf 16711688377) (lf 16711688377)) (node (lf 123709622460577) (lf 1153055654153191432) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249034479) (lf 1153051259327840312) (lf 17249034479) (lf 17249034479))) (node (node (lf 3288457229) (lf 131954482479188) (lf 3288457229) (lf 3288457229)) (node (lf 1614019) (lf 8855355989767643299894) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1153022669206519822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473695)) (node (node (lf 10847144912192639614982) (lf 109956800512024) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601153092) (lf 8855446073854818779212) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8855504637150434525356) (lf 17181179964) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440975)) (node (node (lf 12953460909) (lf 1117002666804314142) (lf 12953460909) (lf 12953460909)) (node (lf 729111) (lf 129756532932668) (lf 729111) (lf 729111)) (node (lf 16980582645) (lf 1153025969352065062) (lf 16980582645) (lf 16980582645)) (lf 3441021))) (node (node (node (lf 10134610055) (lf 16644595832) (lf 10134610055) (lf 10134610055)) (node (lf 105015911211163) (lf 123158187999296) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990885) (lf 936839991353720844) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 1071986461069115452) (lf 17249050817) (lf 17249050817))) (node (node (lf 12215050374) (lf 112155286552600) (lf 12215050374) (lf 12215050374)) (node (lf 5302198343) (lf 9150449853951027707962) (lf 5302198343) (lf 5302198343)) (node (lf 16175145189) (lf 1153051256509267982) (lf 16175145189) (lf 16175145189)) (lf 3326251)) (node (node (lf 15637733513) (lf 138546787287064) (lf 15637733513) (lf 15637733513)) (node (lf 1062963875027697804) (lf 140751649439752) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856946281) (lf 1099005863165591656) (lf 62129856946281) (lf 62129856946281)) (lf 3375457)) (node (node (lf 16443138213) (lf 1135043453861691422) (lf 16443138213) (lf 16443138213)) (node (lf 2023575) (lf 1071986467847127148) (lf 2023575) (lf 2023575)) (node (lf 66528440295481) (lf 8707718980185845383210) (lf 66528440295481) (lf 66528440295481)) (lf 102265520603160))) (node (node (node (lf 2885902347) (lf 927843788759089210) (lf 2885902347) (lf 2885902347)) (node (lf 35738356211743) (lf 138552156323916) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258181) (lf 1062963870664851468) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 1153049061109858372) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 138550008840216) (lf 1319067) (lf 1319067)) (node (lf 12101460469257547055112) (lf 1080966172667183162) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846266603) (lf 855777398426681386) (lf 16846266603) (lf 16846266603)) (lf 3244349)) (node (node (lf 1044936280432214152) (lf 12885426206) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 131405532684431) (lf 134154579869812) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 8781451909986754379812) (lf 132507191877809) (lf 132507191877809)) (lf 3178861)) (node (node (lf 93696104730989123407855638) (lf 1116992774689718326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 87970057519112) (lf 761931) (lf 761931)) (node (lf 9445854496202495295672) (lf 114361020940336) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 11544059934))) (node (node (node (lf 11610988683) (lf 1080973874818842696) (lf 11610988683) (lf 11610988683)) (node (lf 1441187618913452080) (lf 7084387493895012302902) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15369543845) (lf 1071944681774759950) (lf 15369543845) (lf 15369543845)) (lf 3375377)) (node (node (lf 1351843) (lf 1008906378532012056) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 8855365002464456196160) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788193594314358860) (lf 114361155977266) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3293509)) (node (node (lf 95119232770189) (lf 1080963973643681822) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855446076609906966728) (lf 1044951123436044330) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16577896691) (lf 1071971071530221604) (lf 16577896691) (lf 16577896691)) (lf 3228021)) (node (node (lf 9076653869361651826838) (lf 123156845822036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 936849886690082824) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 8707718984583891894322) (lf 2072701) (lf 2072701)) (lf 136350381572126)))) (node (node (node (node (lf 2483134469) (lf 12483584058) (lf 2483134469) (lf 2483134469)) (node (lf 34638710399027) (lf 109963645616186) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709555343520) (lf 738678309214519308) (lf 123709555343520) (lf 123709555343520)) (node (lf 17248936127) (lf 114361960480828) (lf 17248936127) (lf 17248936127))) (node (node (lf 149536802717704) (lf 1117015865977405536) (lf 149536802717704) (lf 149536802717704)) (node (lf 46734412161093) (lf 9150512902146787754038) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 936853185627668494) (lf 62129454227529) (lf 62129454227529)) (lf 3195173)) (node (node (lf 15503515783) (lf 112155823800344) (lf 15503515783) (lf 15503515783)) (node (lf 12249124504285601103884) (lf 9298276018015710412876) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 140750240350270) (lf 1957999) (lf 1957999)) (lf 3391829)) (node (node (lf 131954281685164) (lf 1080976068271767582) (lf 131954281685164) (lf 131954281685164)) (node (lf 581655) (lf 114361960652862) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 1153049059096592422) (lf 2023543) (lf 2023543)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 878304194132918326) (lf 13356032135) (lf 13356032135)) (node (lf 1126004372998078618) (lf 112163608428616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 1153018271025725452) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 936856487383826494) (lf 17248952545) (lf 17248952545))) (node (node (lf 1261056277933662230) (lf 131948911771672) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 13893181639) (lf 9150485882748046737466) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803273) (lf 855774099891798052) (lf 136905372803273) (lf 136905372803273)) (lf 3162419)) (node (node (lf 12416491657) (lf 1135043453861691416) (lf 12416491657) (lf 12416491657)) (node (lf 12322920488879339946054) (lf 950352989393338382) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657386792662171752) (lf 140753327358060) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490145)) (node (node (lf 2007225) (lf 13423181896) (lf 2007225) (lf 2007225)) (node (lf 8120901717) (lf 5239505895649074839560) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466033208) (lf 1044949474168602666) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 109962102112280))) (node (node (node (lf 11476770955) (lf 1080971125435793466) (lf 11476770955) (lf 11476770955)) (node (lf 12953575611) (lf 136353267253326) (lf 12953575611) (lf 12953575611)) (node (lf 7315693605) (lf 1153051256375050252) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 1071984268622545000) (lf 3260675) (lf 3260675))) (node (node (lf 10738679948) (lf 13422362648) (lf 10738679948) (lf 10738679948)) (node (lf 114912455614601) (lf 9150593969139103825978) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 828759099197292592) (lf 16040943819) (lf 16040943819)) (lf 3244351)) (node (node (lf 10994736881380117200906) (lf 688158) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071971074416623758) (lf 950352990869733412) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419347121) (lf 114360215633956) (lf 141303419347121) (lf 141303419347121)) (lf 3342701)) (node (node (lf 105015777091735) (lf 102266124795962) (lf 105015777091735) (lf 105015777091735)) (node (lf 679963) (lf 1071944681372106760) (lf 679963) (lf 679963)) (node (lf 8389615675) (lf 1153029268558086192) (lf 8389615675) (lf 8389615675)) (lf 107214597963806))) (node (node (node (lf 1171471) (lf 927853686511222860) (lf 1171471) (lf 1171471)) (node (lf 141300197744817) (lf 8855274924974350483510) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274535) (lf 936838891976294414) (lf 7047274535) (lf 7047274535)) (lf 3522833)) (node (node (lf 1351717) (lf 900822184887795736) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 9150593972437638709312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900154029) (lf 114361558630456) (lf 130307900154029) (lf 130307900154029)) (lf 3408201)) (node (node (lf 130304007577765) (lf 102260219002910) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670280) (lf 140751649718314) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9224480056519836713138) (lf 1153051257985663012) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375481)) (node (node (lf 66524279136281) (lf 1080987067414872160) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369941) (lf 936853185225015304) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347516) (lf 1153051258925187122) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 1409187))))))
set_option maxRecDepth 524288 in
private def p28987 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c10e823117fe09a41234f2980ca05aa793c6a90d620462792c45b0d391bde39a86f69e473c0434e4f218d421df436b824c9e3b0ca41fa4f1988fe129a782c1731dff017c0b341198442056c0ac842b000a046276fc0fd024e2f9c077816f00ca06bc5e681c50056045a332c5370cc9175e02a85d68ef703f422281ae832b1a7c78281948db703f40068123087e06ba35ec46d024e2f9c011801f18060acc5e146b981de11840814665899613c232cc26b048d195e350877d0dae091a2ebc0ef02b1145629a8512885f049c1248be685f31a740938be704bb007c124c0ef020106de00f816d81de1164083412782122fe40b68bed036e1344604847109a6302c264842f0852195c0958c07024e2fdc17c8bef04de09745ff82211dfe145460785f70c12092460686db0b72163c332877a84bb05b45f68edf036f195c0958c07036e11f46058bf90cb209722e7c5cf0752175a0dbcbf90cae04ac603812717ee0be45f7826f0d7206dc60684550b7219645ff8efb181614ec0ca84a30d7a1d463be87508cb305b45f68ef10cb11ae60b68bed17e6088c32cc10b05f22fbc32b812717ee09bc0958c0702da2fb4079815b0d62196435c86d5032a092429a853b0a7a17dc6058c0909aa1452360c0d5002d196e01c81228caf06ec0b68beb17da03cc5fb8657036a2fcc0e381130d56196c35986c117f2088c78e842f02b53b8e07986a90d620454002815c8cbb09bc0ca465782122fe477182f908562fdc0b68bed01e62fbc137865702b63bc45ff89bd04c226e232bcee317d605b45f680f30d66196c3558111000a197432b4ee397ee2fac2408c0b0392097232ec16d17d62fb4079842b085a11fc0ae8c070d661ad40a0865b0cba2fdc35586c3038e3b8c0884ecf8f3e1dfa757c6b50d5a3b3232bc1b517e515b632b800a84bb3bec5ff416d83762fdc17c8bef02da09bc5fc416d85f22fbc790816d17d604ac08482f901ee3c940b584db09c215b44e4416d82da2ffc0dd8bf704ba071c5f98231038a042407b8eaf035d097617c8bef1e4205b45ff810901ee059c4de825d137105b608481bb17ee03dc0b686590d523c645f580f10392044c088848100563b3a78ccf191e4604244e48f258256301c08482f917de03dc29e8eed18113c6617c8bef1e4205b432c86a91e3206ec5fb82f909b61384605856d02562fac07881c90902044a0b6c2f917de1ae40b68535032905b60b68f2385f22fbc790c05f00ca3c820b6c6d50d720be45f7816d1e32138473d81949e33042478c4f21979a3c7e04b8bc282db042c08480f709b605b428a85f7043a09245fc4f1d81e2071c0d14f1b8efa1b5a78cc0f702d53c5e23e853b09453c5627183f485670a5c19882b29e270c9c1fa46bf8f1a1afa788c26b0442091a347c0c30cd719ac3474f0f87de0cda786c6c30efa1ad2785c03b07713b7e60784d31dbd3c2614b82b29e0f17b42bf47798ec61de2782c78f0d753c0e13782468ebf19943af4f018f1a1aa277fc549181d1ab632e86ac8e9710c4332874a9dfb13440ad4efb8c3e303a77cc5131def135c26c83f49deb02d40fb4ef38d561e3c3594ef184422fe2777c6d5048d3bb626d816a9dd7034c11f46cd8d7e1e343664ee988b619ba773c29708ee0aba772cc0f1dbf187c605455f852e11dc158445b8f1a1ac217ccedf02722fdc22d8c0908e2049409e81b503822fac6038bf917e63034078847f038e11542ba82f90bee303c2af851509b62fb4111811303461dd6355878f0d810be62ba80f502720be45fb445b82722fdc0da81c117f22fcc60685f901ea15d422d82f9824a04f45f58c07038e16e42c787750cb21aa435f82f91dc7001c0d24ee1875607da76fc17f18122fe40be8bc302e22fb40298ede8ce71cd43394edf89a203cc0dd81b503822fdc5f98c0d0446116c2fc857502be1ac435a86590cba1b543ba86c30492163c0fe81a29dbb19c437ac77d0de93b6e02980749db3067c76bc27d17b53b563ad8ed38efa1a82768c03901151d1e32e874708613b3e5e68c0b00ca1476270816a8a33146421a851c9d9b03cc01581149d9719dc049c79f0d210246048800d01253b264da8089164539ce7398e6c9d8f00a423f81149ce739c429b8e729d8b0344761c06b07e93b060758215051d3afe1d2806300ce0fd275ec06509b605ba3c3c2750f061e1437346698832105c31383ef06b1199e3c387890cce19a4381868d05b20e7c0604ebb8ede1c0a75cc19311d13ade1e8864d08413ad61b2830106b53ace27085329d6308c40d7844502dd3abe22281689d5b090c755c5f50be6113a17cc47f022d0bce17c83a705e53aa614b84730565137626f84dd07e93a9e06880169d4b1ce4751c7950e3d3a863ca87389d3f0bf418c4e9d86120d8274dc0f701f2054a30ac3b90c2a0fd2310c3b90c420fd274ac3cf06d23a5474cc61f08393a5e15f830106c60d6a74ac369057e0d7a749c2bf06d20d6a748c5f10c553a3e1b7841c9d1b17ac3084e8b89c205ba744c6910f3e1a1211ec16702d6034c27184e507e908ee11e83f304753a1e23384c69d0b13f4286844e9d070f340ff85be9cfb095c73e4e8188060eec1fb840e9cff0fe42084e7d8162038a73dcc0b181214e45f74e7988060f1c2094e7787f2102e2018061878e102a02ec05d00c20fd273ac0ef0209) (q (ReplayFast.packedGroup 6 0x3df632584209ef718d42104f79879212842e14f7787160fd27bac39d05b13dce2d485d09ee30dcc20e4f6f873e02f27a3c047017910361e1840c8e7f1b8c375879f0e821a4439f8f4701c51a6e377869a9edb0fcc30646c98f0a1b227b5c0bf1ed31cec7b3c7850d11168e2d385a3089d3d962f5860c8caf195c0714f638f2a1e4c3014f618dc61bac3cf87410d221cfc07183db081d1dde126858f0dae1df43bb4f5f8156038c79a80609ebb0c047adc52d06b13d6605682591eb13cd679a86909eb30f1c20180cd1e9a038a796c5ef0bda113a783c38b1e0d1a6634c8f2d04e53d5e0588ede9eab0fec201873708213d4e67e826f19c53d463a0873e9e9f08342e84f4d9d1202fa7a5c0ab1dbd12ce16183b8895312cc2544f498a3e15127a3c397081d3d1624c81f90ba93d0e2c98599089d3d06348879f0e6e39e279fc1a904753cf62ef82450c013cee0d4823e9e73189c79bc5290a56113a79ac79f0e6d30361e0838518193cc674082711e5f1cfc796c7410dd53c9e1e984bf0ba93b661e88ed89e3f141c3074f1d835208340f94ed981d63b6277fc79f0dc609c277dc3d10c761082778c2bf05ed3b963ca87929dbf101c12a80cd01c53b6632884209d630b6c38fc71f0f2a1bfa390c7850e413a861c283bb072239ee7528e80981b0e4405f877b8e3e1e5434346db8be2169431e825f0c511a361e8868c8d7b121c31346b38c02103c358cea10f2512a62d284a9089e17bc29486268d53022404f46a18e821a62346c6470841196e39f87410f11195e138851d8d221e7c37141058046041224ac201079a030a249c05f0a390ca624a8493077108d62f885b10c51041e3c481018e821a3201fc127007e06c40a681010d661a743c686b1007e06c407e812717ce03bc11a8bff03c61dec36d810702de2f345f682f91dc9041e0838156846b2fe411a8bed007e0ca40e286b30d3a1e3435881b101fa049c5f380ef044205640ab8055020e2f32194c03f17de08d45f681b117ee09b4359869d0f1a1b74778825a846b06c45fb803f17de09b41948bcd046a017c78f4235820200fc5f780fd1d1605bc26d82348653040401f8bef01fa019475e8e8b046b39ec0ca86b2820306c45fb803f17de08740808bff04da2fe432b86b2846707242408f2c820f123432d4101843a049c5f380ef04622fb4359869d0f1a1ac477d8c0b09a6056a01fc12717ce00fc5e1801f181a041c0778233043a08c45f6810100a61a743c686b102be13442698c090652302a119c6b30d3a1e34354823517da08cc6074235981a041c07e812717ce03bc0b3816900ca11140d78f31179a07145f5802b022108ce606827f0d661a743c682330aaa302c2698edf17d6078c1324233981a09fc793403f81fa041c1198eff17da2fe411a8c090d661a743c68c0d01fa00fc3508c0b09a63b7c5f581e300721af2350cc0d020e0ca62a68ed8807f08d460482330d661a743c686b1181a041c07e812717ce03bc5e6805508522fac0f18eb105f2302c248854d024614cc01f81af06b610dc1948516846b1acc34e878d0d62049c5f380ef09a208d4027815c846b041c03e84d1024e2f9c22f86b30d421df43ad8c0d020e08d2119cc0d020e049c5f380ef043a08c45f686b30d3a1a843c6877d0d621d6c1198c0908be13440af804f00fa08d618684f30a6a3b62119cc0d04622fb40938be7043a1acc34e878d0d6208cc11a810701de2cd478e8159009e01f278dcf1b0d4130365ff810703622fdc5fc8269181a26f2793c107033d3b5e26d8168981b2f6c1438c0e885f16942e942f989a63b8a083c0fd020e2fb42178beb05f200e40cb8c0d0d7b1af40914c0d885e2fac0838bed03622fdc0f18bff17f209a411081a914391af601c86b30d3a1e34358843f023a124460584d301fa049c5f380ef035e08740af804f01150be65e6810717da01542178beb024e2f9c0778bf905f2078c359869d0f1a1ac40ac821d032e0992359c12717ce03bc35e42f9824e2f9c0778bff0442056435a86b10efa1e3435082f902062f0c22f8181181110be0838bed03622fdc0938be7181a10bc5e68429805603bc2148115084e10ac0818f251dc510a607786a90d561e343c7869d0d66040c2148ee2981b049c5f380ef17fe07245fc8f270f1a1a7435ec1030d72040422f8c0d0d7a3022217ced7020e2fb4772812717ce03bc26984811dbe044c3c686ab0d3a1e3c359815d000610ba76bced7166a07146078bdb1e5e099404880ed046a187420c83f500ce0d4c0458f33806e0ee2334c3a7075219a236cc7630db13cbe11982649e5717943064ee380aa057276fc4811dc504660e481189d6313240938be701de057c1108bff180f078c3bd41658b520f4c26285d2820f049c5f380ef02ea302422f81731786007c5fc81070d3a1e343548f2b01fa06e460685f91e5e2ffc7988beb1d6207140d5816502de3a2c2238c0b002e1204012811682cb049c5f380ef02ea302422f81731786007c08386a10efa1d6c34e878d0d5203f400a81651dbe11ec215847f089e13d4603831508d2300a758c0fd166a06bc758857d1d8901a603483f49e6303f40f181af1d6210fc00681229e5f17e40938be701de117c00f81b117ee041c350877d0dae09a41274f2d81de044a795c12717ce03bc22f801f03622fdc08386a10efa) (ReplayFast.packedGroup 6 0x1d5282ec5f10c51405e06985f1202d416e2d29044a0b318a431382510a3e039c1a190578e321a5a259c03709654156307860d07ea11b426c8516a0a716041c8505186a218ba827c3a10b7d413626285cea0971314824c5a50ba9411e24c82f4a08b08642ea45ad8b5a06ac2bf50438c6a3a3a397c72f0e9d410681581071fa140fe2338e87087e167238fc2db0e3e0e32816c079205940f634a87170ea940ee81581071d0540e62dc80c2a06f3d5c3135035873e0b5a819c3c7206312847b7cf6f05b13f460ff8fd09d4b0a7c7524ff98b4a3fe2817c6390b9d40b61828334a05702b40ff80c2a0530adc1a05027816a005a812d01b0e39408e1e8864d083940861e886470839407e784846f08e6184280ec0930e6e103a752c3f70b163a04752838ca037024c07050198e221c8a80bc62706920fd280ac38f1d461ce4207501389de150a808c4990ba5403e23982ae9f1f0f042c583ff0722303475183a11f1d0b3e2d083c1070a162c1ff8e830efe1e043948ea3059e0e32806c2fd0681402e1f18340a0130fdc803c58b081e40167528390a00713742994ff5844e1a027efc5e50c553ef676982488cc3198437d4127807e049c0e14ed78c6a3b5a7b0c63504693bf623482ae8ef71dec05e4ef582363bd2750cea10b753b8e2c58e829cff030c7b38e7e9daf16c47c14ea1873a0b5273fc73b08251e7e070879581261cdc209478f8bca189a3c6c2fd067d1e1619183f48f07042c784476f8b52174a3b2c0b50ec700d41dc47618582113a385c317067e3ee438547598c723f7a3aac4051fe91d262018e7e8e8b100c7b0473f88061cfa08cc0f30231199e1e58666847b03ec11e44a98c7212a23a0c3f71d411cd61b58fbc820b118c082466588a61992399c0fb1dad1cc60788ee28ddf03cc77e40e5880e0392088c0f10221104e2018412834b03d40d241a381ea068a0d3c0f5034d068607a81a0822b03c408a411381e2044a0aec0f302b90566079815882bf03cc0af415b81e6056a152c29305490a9e14982a685530a4c154410381de040a1a0c40506810e361c2838c8823100c20840e9880e03a2070c40701c1039e20380e6868b10141a2433f880a0cfa1a1c4050685029637780a48d071d04341467d8e8219f2382c7410e091bce3c786f28d3f1e3c34f472f8f1e1d62388c76f0e2119ee3b7867a87471e141d1470d8f0a1e0a331c7950cc51b863ca870c8d031e7c34046d38f3e1b4a17fc6e105fd1cb637087648e571b843aa46f98dc21be215ec735057919b639a866c81671d8c05946cf8ec61b3a218c78d086115b63c6856c8e131e343b046dd8f1a1b72218c74508611bee3a4843087cf1cc41f346838e660f9a340c72d07cd198e39783e687471cac1d142ff8e120bfa15ec6fb057902ce34180b2814b1a04052400b8cc6002a32fc65f0015400623f811781e2045a206c40308193ffe05880e3880e038a741c5a11d0539f62038e7c85f303cc17c4f2981f63ca20b2c21302c9124e07d84929d7b03ec75e4ffd89223aca745c0fb1d150ac614b82b08aff0e2c2bf412381f2048a0b3c0fb02cd0c2e14d830a855b0a5c15642af852e0aba164c299059105be07d816e82d303ec0b4416b81f605aa5f3c12717cd2fce01f8bf2835f03f40d74fc5879e3f123c9c5e50f253e8e1308fa29e0f16ac7834e8f879e3a3a7fdc63f1f113fe631c85d49fef0a7c16b4ff581c20f8c1a04ff3878e3fc4740468986020cda030c40301761a243c2873b00c13fc634787429fdf12fc2e64fed8b2e3fae2f286310c191af62d786bc9fd3165479b4fe789f23d5a7f2c5010b36184a7f1c2bf07713f161b7841e884b0dd421247019f8a1c027f0c7250f353f7e2e885d50b2612a2381c76f073a1c0c16c440f8806103a7eec0c3020e170a7edc5cd0c16126427385409fb3101c05580e28edb1b9c37487850ede1e0c3b685c30a8a3f5e2cf851f0c4d3b3e7b380c28d230e5c34847139d9e1c4a2f4c5e90bce113a7eac7850e011df632484208d871df43614f4f8b52165c7a74fd38b6209927e8c5a10b853f3e24c85c09f9b3ee437e438f870a0e3a7cdc4071f351a4620382750dc61b9c3cf87850d221e0c07183a10b853f2e26a8f569f930a7c72b4fc78f063f163c2876a9f8716942e84fc18c6208d2330c00b0e6a19827afc4071ebd3efe05580be87230e141c84fbd857e3d6a7ddcebb0d151c963a087248cff1bbc33f4fb98f3e1c4a776c5eb0b2e1832062c0fb1dd902ee062839701753ede3248f889f6b3d9c3734fb3856e0b627d8c7430dda09da7d7c76f0ed91e4e31885a50c51195e203865683e307c43c9451d84aa02ac138851d1dbd3eb677286e49f4f0f347d34f939f2616fa7d5c30107e93ea61f883389e7717c40698f3a9f4f02fc08385be83e31e543c041ef83de0edc0f84fa58c820a327bac4a11eea16ea7d1c5b11f4318dc7c14f9f870a162c1c84f9d848a09c211ac26304693e6e0718f998a3a09d27cbc35101213e5629b85fc9f273a8c3c046b388060f141fd86b29f230e1414f838c8d8f1e7c3634f8f8f0216fa394c79f0e520e8a7abc5ab0b5e113a77fc2571dfe3d5a7c6ce791f173cbc13a4f8986ea3e1e1e7841c9dff1a441228efe9f0b1a442c0879f0efe16fa376c6ef0dd91c663b787189f0717943144f81808e030a7bfc30106b1))) (q (q (ReplayFast.packedGroup 6 0x435410189d313d6252c4a48943128a0fdc0568047081a27b639d8f67017927ae4de86db13f627f44fb89eb13a2277c1fd89ed211d27ee4fd89b894030fdc20749fb937a1b6c4fd86db042e18f4500908f0d26024c77287371d0220344058a0307fe177c0ce84c10b9e16042c985990bfa3cdc8324a0193c23a0439b80931d4927ee4f18a0713fe27bc84783ff13db024c39b840c93a70f4c31e85a5102b085c86947ab9e6a3a0237dc2171e4d080e4de80eb137a435437d8203102a23444f689d3008e1eac8728a00902b080c37d89bd1f46435446287ab2122160440a89fb13d62744023903a902b3a0439b90e1012620544a75033a03a423a3d5c5972121080e10189c68da3084436847a78b1640ea101c6fb04060f541d583a9137a40cc46788ab1d021cdc39e80931f5e435c46382110f561e9c31e82610c5218b40fb85ef0a3e12447a1828b0b9e064424c8544a1af423c36d88c8a06726f437d820307aa435481989c507560ea486b50eb9fb203344dd50d7842218f4130862d03ee03e424890eb0fb2435c876c5990976173a875ce810e763d9c0558f47137d40ce4de86fb04060f54819894913a239e439b8093211e1b6c4ef5033937a1bec101903307a943a61238602a0673a0439b80930db62504752c9b9100b423c4dd47a98126423a368c5a90c7a3dcc13082ff8baa18a43168599090e3cb2101c4030df643544de880520661ea446588cf11ae22ac75284a1070a0fdc740858b0e6e1ce439d80931f723b9438685c50b760e842d08755118e43a446480cd0bbe080c07085fd0d021b4404084e905fd43a61308f3aa067271437d8e810e763f547b39033137d439e02390e589424102402c9bd0df6435440288cf1156235474087370126251e3d587a70c7a169436d88c9211e231c13082110c5218b47b985d50bde17b4403c48708ce113a402c9bd100a272c13085b10c7a08442ea85d10c5218b424385ef051604c40f780fd10023d0a402c9bd139639e439b873b01263ee47ea85a50c7a086c2e885d50932119c40287d70fb2251402382d9095e0adc7a18f2d128e14bc31348058156201406680e304b226e2402c0ab08ce1b6c2d2863d13b6201c40287550b26277486584af20973cb431346fb937a1bec82590e5138d274e7d189d2a1cb0ea487288cf11563a0439b809321ce3e8c46350e79f42094412f8fff019a2322872c3d321ca39e47d190e18e761c3439b80932122160474190e1128543964a78e790e6e024c40a50e389ca01ac0b5504b938e435437d83d3138a272c80489cc93cb253c4eb89e5019a09647ec46fb8df6412c4de50dd896212f4227504b842a271c46290dd138a18dc7d18e810e6e1cec049870d209643844a18e83129d43867d188151d0626e240acfa3103220544eb8fcb04a2097c7ff80cd13c93f2e84885e50c6e183c2368fa11f9618aa86ec581212318dc795508b88da401626a844e8df71bec4e24f738c7a3f0a37dc9cd118a1bec4e349f38352205e2f8823e9027040406146fb93e626f486a8813102e08542c0858b0df63dcc4a746fb8b1a161c2c58e810e763d9c86a82150156401437d504d80a201d24fac08921160d0a4f9c3ff137a08544fa904d13a602b4848904b13e62802869c4c50ba942462c0858b1f862802826c9f5137a0854740873b0e1a41344a18ee32096253a826ce810e723a8c4fa83ff137a435410a904b072202ac740873b1ece162c2c3858d0df702f4740873701263ee487080ab0e723a8c1ff909109321bea802c581209927d61ff89bd1026274c056863d1402162c4f9c1ff1819204e86a8813102f3a041ff9004902743744de46fb9d021cdc0498fb921c21cf47d787391d461b841ff8043008a0e3c14e82f10df627cc27790d30a8d1bee40b881305960c341b182a513ea1bdc044905f0572038437d83e30a420d0a848c0432121438615a82bf20be27d286fc08901c143762c5863d1395436e39d8f6721b302b405f50d784c23cb431450d5a1aa233c1e389f6a1ab0f041dd88d0a1a7026c04c908b0639434673a90cf8df21a9a866c4c10b9d432e298852f089d432623782aea18f0a7c72c50c58f2217f2861c089205140661c69019063d43062ef8680a127424c07050bf8c763f0a85ec305067142ee34d878aa1733d4420750b78cfe1e7285ac70d0b7d42ce2f8862e9ebb0d9c7ae50b1857e0d62857c3e1063941c62779071062d42b63cd90ab9ea21042854c52d0c4d3f9e2808fe6a14f0fc419b50a588e60ac2851c2b70f1942861fb83bb053e40523aac2b70ea9427e83486108eb316943ac509d8c62179484dc5a50c4d426625d844e9e9301fc04c8f4906c1425e1808360a12342441c750958e321cf2849c39f0681424614e82f4a11f09640668ffea11b0d141a1839f21170f8c07050898066053a819c0472065421e31a860ca10b121c2994eb1853e0ff4758838ea1073e4c1c850818bca184283fcfe10bf941f60558089017a41ee7b3903ca05f1304817507984323fe2817c219205d41de10c842ea0eb0adc044907520791dee3bd8390a0eb3f5416c5073863a41c61f085fca0df082c683506d8b020e32767cecf207941ae16b8fd520791c861c68721207941a61f78338a0cf04742d98496a0cb139c2b55063883603b282ac0d30bd64152830c02f0099417e05587558112) (ReplayFast.packedGroup 6 0xfd24f5c297053627aa7adc29b05323d6a3d5c7ab01c5471e0ba8516a38b04240cb8156a387080488e51c18212070a380cfb30e02151a8dfc639213542668b3851309ae189a83fc3ff20fe0e42302c4af21310bfe1e8863b0b4a0bfc85f45ff8bfe0f6430251bd8112270a8ddc3c5201146e63ca80e6a36f0f641f28f5e856711bc15951b5808602828d9c8391076113a8d8c0fd01f6090a0bdc05f02f53b1e0788ec68e8b1d1413a466d8cda39d28d7cfb11d0146b60208016a357134c0ad51a98aea069a8d3cf23022146960668fd88cdb19b435251a389a205727eec0ab1fb94686353875f09e1467e0448a5ca33b0224519519b899613ca7facf23231108961128ff4a33304840fa51978052460a8cac05502b9464e0148116a3233c8c081518f89a60572884c4590a7611f48848102a31b14ec8c5c47d094946260159182a30f00cc00b51858d5a04528c1c481022946060448a22a2ff14d48b3517d89fe113a8bdc02b22f311fc08a41d580ca3a2a0e9c1d50742074a8bbc01b1ce93ca626d81751e5145d622f91711daa13ca8b9c47d08b244248b8c01f1ce945be213842b09e545b6029815ca2d702243ca80e4a2d30edc3138629092207ac091516789aa144a8b2c2e722c711a41585019877a40628b0c46508da17328afc3c31f7545761e18412a2b705a40b7805f031d456625d85d2a2af11a417382aea2ab136c23881790a2d34d669d8ced0a7a34d28a9c16f0309453e1e2914f082545467d7873ca29f447c39e514d8596131a41fc46f08e6184a2b8c52d06f215c232dc3c50cb520f641e883f1ead451e031808aa27b18dc7d0c5e50c1d153631b85e50a9a183a4f1c22313c515367d086370bca18ac89e854d228e085414685af09aa14cc1d785e52122166c28b830101ae0fd28a5c89f094221d28a4c00f00223d5a89ec6372279451e31b9145842a450e0cb828aa2831b5c7698e74a27f088c6dc513d842a0a2a89dc67f0e8544e61b2841ca03b025c80e80e0a26f03dc07d8d4aa26b13840b45133878a103a898c343225f0f5c207512d8c5618b42d78f2ca2570fe42075129813231ea893c3c7008e104c7b4902a8017002c15351258882111c2995123886a14ca890c1230b5e1244317511f9f5e150a7ddc3fb081d0f7634b87190d2a101c1ee42db879a128402380c31f760b6a1eec089056e0e8c1ee8340a23b0f3405f511b879a439a88cc0d301bd0ca61948122a22f0c2400b511589b20c2a889cf570c5944462ef8600a21f016c047510d86d614b42b7510b9bce026c62d5109894a441e39586a69fff1eac7ff510588b239d47918114a207144430751018a220ce287fc35106f91426284860ea16b42d434a50fd8bd608fa87dc3ef0c5543e61df83c9122d43de0cb85188b83162c2e050f589de177c3014425879e10927c9c29f1a4d17067c9838c81d31704074501987fa0a7c80c46838d061e6a879c09918f141f615b907ca1e3168477150ef8bde18ba875ced30ce143960c28ebd031d43861e290e09e9b02ac7a68fd8a0fb011c83e50e1877e0f3449850d7891612241dc50d587ee0e4249ac935078e2c92841c0f302093c6e081824f9e36093a7b5cf6b1ced41ae1fe9082a0cb0a7c1c7465b8b7e196c20750078b16420a7f4c3cd0e1a3d9c2e183a1017d3f2e1b6842282f705ec0624f398112327279ac197031d3b8e1df858b07fe420a752c373084530663a586a6978f0f3c2104a0798322f1c04d8c68940b095c058874504e1280e0698816940307bc0da814c93fb1d7c27949f788b605724f5c507066527a639d8e8093cb162c2df49df9dca1a4a4e7c089192d002e37c800a92a3019400b48d18096005a467c4990322151a464c4ef063922ae1a8837e840726f407582028faf022415b906a8b83415c1a24203840626f42e08fa30fad20462c0870d1d05202e02f816a8faf43544a487d7119e234445588c713ca23223ebd0910c6e1794307846d0fae20344ff880b1fce203e7f486268faf271486a8949212218dc2f2860f08da1654407825110221f5c3ec894d12973f9c79c481193d243aa407c6370bca183c315880f042a1534145480f901e20447e54949a12218dc2f2860f08da034c12f8e9104823e8426a80fb075e3d5c4a3c29b07e91b4610a81548b831b444de90d5040617044de89c7138a273413089470c82083e10789ea928f0fdc8038a048b8323144a3894b129225444a788cb12850b361c283ff03fe1684023858b01861a1434381010e523a8c3c4838d059a17024a3d0d5138e251c4fe89d113f20fec4fb903313bd251e4a389f7139e279c4ec89e593d2423a4e7c641042a02ac50087370e76024c38689e51dc6273c066819d01c627ee128828a93ef190412f821513d706741454947940e275450288cb9dc6196c74046d1937a435410186d1119e234446988ab0c9e0fdc2d289e921ae251c46383d304c2232c316840d0a3e14b439b88cd1f720adc044834493d3024c39b8a0093b71d0c33f809e928b193c79346d1937a43541018945042209843688941138a169431e86290bda18b436d89e913b628024f4c80d13fe202c79b84a90b32173a4edc0ab0c5a1cdc39d80931ece276c06680e101123d1c4eec9ef0a5a27a24edcfb90126276c4f187550a5a2772368c5a50c7a08441e98f27101e20443684945937a)) (q (ReplayFast.packedGroup 6 0x278c13387dd01d6194c7e58423051e15842b3926b1be216e471a926d8bf239a26f8c091237a32ea4f1c2670fba03ac2fb85b524c206e40df8643051e0a34130825f24da065c0b489e313aa36b60ff88d293c7381c6f889e31b5949b60758643239d07ce1d483ab03e544361d583a903ea47fc886526b812246f464b4fa781563e9a934c0890681499e3218d3ea4cb13bc69e526383061462930c435088a167292fc3bf079a24ca92ec26101d6190c146525b81d6190c147525982fe146292bc109040549560a7897702ad494e2778401051229f46815251886e4942923c0ab21bd079e0f381e5077148ee7de86d6a46f16c43164a7d84a2098448385df0bfa1e4404991a5211e23da483c90703fe29f2862c5df20d64312918c1810a31489e0848186a18317dc28c85130bde136426d83f501b204240c24437886e1114289506b880e43027d2c3bf07922c1a3eec7a91cee3e94456906b078a489c9188fa30fb948c6918897aa0d741ac91583c5244d48ae8dd88baa0d748c4819d1bb12e53e9645e9247079a16840ff8fa5136642442c0906b13553e960ff85a11dc626aa73bc7a91f4a48ac73b9033246e252447652379f4a48ac73b923aa06739dc81992372483162c47250339cee0f148dd9032896b190425a503387f240ca73bc0b11cee07fc7b4911ca457239c7d2922b24a63e9491581ff0162168488e8fa70d0a16040499091211e2b82915c8e7206f16840ff8ee314c53e963d492411f4a40dc9158fa5237623d281bd2310f5107c60f885be9f4b3e941e28e770e763d9c7df81f9206d48d60b082409f4b0f1473b873b1ece3efc39b80931f4a1f7c91a4fa59cee0f1439d8f671f7e07e47d25253929229ba928c46d0b3912d629684b4a49f0b1c1b0524d8932492e02191c4a49309e468b5247a46625d2922c2b72425490692087a8a4870bf491f5241a466285291fc08920b1443608d8016a06f067491444b58e6a44341f78307096a40da91ec25f1d2140ce8198904a4770f141fc840f0e6e024c91cd08f11b548de1e2825f2256168439d870d0b7e48d60fc91e8a153190485451e7833609848f344fb89f6113a844d1c50212422402645718ae215aa919c20904c247a2918c2091f4b48c41308fa4a463082413086410516066c101522f842a0a22916c25f20b9252e10a91e88fbf09448d28a088fbb19043ee87df129625ea915c6410f621ecc47e894ba12217947f285951296183a914c64104be0a2a913c1ff015a3daa3d4c7a9147148961d4905ca44711bc78449b1853e394a2decee51d4610041df858b071a26c42de47a98f5229aa910c62f07de0d741b082bf07012b762368aa7a2ce43bc2894a7f8be23b0c12047a98f520f14200840f0e723a8c7cf8a6493630c3c2fe49778066048a3d4c7a914e524e650b908f14511ea63d489b107f222fc49c8fa312ed24e61e6840f10221cea3d4cfa314fe24e41fc8939078a23e420789490e6e1ea44844a7f9f46252453f8add154e423c34a88119022424253fce77212215342c082510e6e1cec049870d234a3a0c53f521f9ed2102a90ecfaf0dd1486e122851ca433100412291e11f5b3eb413952178b16289290ac6e70dd21c347d785bf1fae150a348c0cd04aa1a44857521385fa022407090570681337e6e88cde99fb33f467d520f84ae02ac100903b1d061dfc3c580930dda483a908c0ab04021b2c36381010d421b8c24a920f81ce026413a520d9bde33bc20d8de4a15f033412a8f9a9bef37dc6814fdd9fba34421ecc3d9215d482e27785fea4133384903cddb0836375a7eece39083638b26e8cdd108363752744c2550156469474484949bef385c20d8e0e9be70f347ee4cfd9c06106c7034cd399fa33ec1108cd2896f18d47c141f183e217f2255c4ab096e3cb2467c14d119e054a5dbc6810ecd2e2e5c58bb10a762eda6dbc0d100ee037a6d4cda91b6e37dc1118e209b5337cc6d8821f1b5137ce11582211be5481614c83890771480e7068e17062a310a900c0d1061201b28ffc0fd01f207d28fec2f705e247ee2348f08a3f337146fe82231c6116f61c283fd0cc50e562de83950b893ac62508eb0a1830334860507f877e41fa8fbc7dd0fbe005a8fac3cf06d2107a8f9c401053e17027f0c4010b160a7c79e8fe1071941961fe9064818302b42d083cd0e1a3d9c3648fd10182076424c8043021e04240a8483d8b6220f287ac40121e940ee1e6903aa0830f348204eb1877a3ac20aac21b02a9471e26d91c6a38b08548e2502b88b2040a49ad0e1126927ce13189f29fa30f347e84387879a40aa052c38701490af614a82bca2d300f48b451f1806202da87cc3cd21f1059e03281669e77098c79d50bf87a242fa082c0ef02093c1607d8f04a02b0eec1fb9014a3df1a64072511786be0d741639116a3db103439e91eb9f5e151a8f4c19d23cf190414545ab8b5e16ac7968f370c55479604984070bbe3b7c066839b0d011c2e17e870aa0530bf481451e38b4a0ee28f0c24521e93d4e7a9826904d6337a40bc0d304be205a8efc80d1106477603d8338a3b713bc2c58e70a3b33b942fe51d78b1639b28eac3bd0792226283fc58b20fd474e0458360a3a31f4425087c08cb70fe432d514ba29622720aac19d098205528e7c19d051d08de11b83f4a39b456c0c351cb85360e248e4c0d30bd6) (ReplayFast.packedGroup 6 0x2a2c1b4820b15ee02444e7478b879a1a1433580930f1646942df82510b3e12da37fc86710ca461c57442db853e0b6a0f8c6ff03e243dc5164687840202ac7c841f18dfe080490d91fd0d0e485c100921b03e23842345c20b19fd1a1e8fe820124361a1c90b868a9f23095c7b18e0f8dce09d2345c20106d2486c907830d0b6a28a450484ef0416383a343d1fd0402486c0558a1f0802080402384950d0e1a2c7518faf1f22162c56b84ef032612842a34f91879a041c7c88ad6a3fb080490d840101563fec57d87210b162aec56791d9808e022415b907b09291c8605583cd1446287c5128089053e0adc39041f189de07c451151a980ee409a862c089179d409610582649c23080490d8a288dff1bfc51e4e0f9c2249447074df39d96027237fc0ab08021bfc7fd8df315662ad427790c51562022483f890707ca4092862c6ff1be60f340558ab30b16100418690c500861dea862c2bf06d20f3c8fe4df39ff6100405580cd0bbe0e6451a83850b1616f434980e100fe28cc2008e9305f643142778a388dff100405583cd0dfe2acc557858b008e0a7c1c6871f0e3a12840498fb9156a1d5457d8ab08dff37cc51a858b0b7a1e0437f8a2f008e49c451c4df3815610042ef80cd07322bec5194703808e12840618df30e061a2a57dc63f0a5a0db47e5866908392b9e5738afb008e49c2894d0cb0c4d0e662038398a18316c4313439985fa022490980e10732198c34950bb8b623f8c15f8369016a409c20e8ea706120fd430b8358a03701fc74941f1880202ac1e6808921760e740f885bf07ca406c3bf50bb81120bf4200921306820f948ec8714820f0f3402384a10186041c1ca4ecf81562abc558804701120adc7674ae595ee12845724ec39d8608f256ac5a103fa16fa361c465098d0306473912915aa17dc8608201015642ec4e380c1043a44743428f670cd6024c36386e70f163f6413880c9049a1b5c3618a150b42075c8d48e828183080405580c1215e289a060c201142a42ec0c880c10d2a423c5135225a1d609228f5c6330c1e461e7f3880ea2533cec8608a2721ef02ac76f86951ec73d9c8e14ad5a1822b545378a1514c6162c9074e718b16180256acf3b218208040f18e7115a92b8637283e51ec52b56055911d0d0a024c8d28ae11f1e2b527f2c1091379203e2f286331fca203c30650c183c628da85dc25714293f2625085448a13179431985089f8f3a2c6d48f9381a20fd279ac7190e453bf61ca8fc70a7d39c651b8255144d37fe100921a9b9310cc8944b278872110426349ef80b6235a2dec407019a177c2de49d982ea146246bc02f0115078e18681e31b9203ac4f7853511ae3df432583a921221794307862708da13544f1851691af078c6e489d901d6190c46b89e3842a278a4ecc9ef13b2085429a80eb1efa0f3c186864b08460dec1d48dd3061a14d40cb90910bca183c313846d0a5e145a4ecc0eb1bfe190c10a8197051a098468381ff13b12c362508fc893df37fc0758b0d1efa192c1e7830d107e06740cb89ef1a4e0a7c4fc4b0d9bfe03ac186819d164e190c5e38b0d055a3e4a70ec54b0c4d386614f89049c17194c7604dff842a496a1f3c3a307cd20fe41f82ae9ba703ac325828e9b93239c6e489491b923e8c8488581142a23445134dc983c629ba6d6c1af0385036e06d83f49b5301ac0b74b9381ee03ec0c2431f8c6e183a18dc31b07ae0c7a468ce832176423a3eec4a11cc109fe1d483ab03e9078e13f88d101d6078c321825f244a10820f1c7dd03c613bc5c94d5ba3d61e625c9c0eb24cd078e10a80eb0b021f7429a85f7061a16d428c8437032e36dc0f182889547097c14448d184fe162c53145f5a4ee11bc1fa85f50a25205e1718efc84ff09fc07587dd09de205c69e830d0fba14d410a80eb0bee36b428c41e38212070c07e81af03c605340a784650a2610f422388d1098d241e1df8f9e902f1f7429a85f7061a16d4754925124c206e40e08817042a03ac27782670c860a3c72c8e391bfe35fc0cb802308c639d40b486a31b921b64111824684ff09fc06e8267120e080c53ec1091e69241e3ee827f1546085406b80dd09de14d420085f7061a14640cb8a7d0502241c2f88a03048203f40bc84db02c2144c21c8465029e461c0ab49078a6a0c342fb84ef08022e4c48385b1154e11c423281570086356c2ef8a269ab7438483f85fd12621e6c055810101792e4e18685f70a6a14645c99275059604248608d5b08de382c9378f8f11cd29f60cb82151c3a0a2c53e8109238208c40c24aa381ba14d42fb8267061a16d492881c11e6a080a4f0c0d30be2090213fc7dd09de14d420085f7061a09fc4f09273042a43840cb828904c2097c30f89071ba6386429d83950f023a8c7728f9f0bfa177c56a49e1842a17dc14790f71ce109fe10a87dd09de14d42fb830d0b6a494493081b913c2098412f89071c2e09fc92949e18512280c0cb81691b522782483c90724f2177c83f8aa2a4f3241c0ff85df20fe24c293bc46f09b2144a93ac535061a0e0470852738a3234f2938c3c91ee949be011846321a20a9a935c4db0a2544a621e85128fbb08543ee4df189b605ba4eacbe3225233c23eec2670fba03ac4ea8dad8c86278e0cb828e93ab278c13387dd01d637c4321828d04c227546d6858b13f136b66d68e1c9be3)))) (q (q (q (ReplayFast.packedGroup 6 0x18342d08f85211d1c162d88eb9096e1dac03f808911be3a54471433f8bca3edc3e087bf23d50b561cd86350bca0af40f8830d05960b5419f870503fa16fc47787b10f6623e447a87d71eca20fc307850d09fa165458686bd089d1c1675c83c90c6a17942df870509421db413a825711b11c1648488f91eca1a462d082570b021e1a2dfcf6111b50cfe0f8839b057a18d42f28afb101e16840fe860d0a1216042df88cc85ab0b2c31a85e5061a16d434881fd101e0b5447c88f50c1a20fc2cd870a85ab1a440fe880f1d720f2431a85e50b62189c28f833f1f921d9c3b4877101263a8c3828edf073e0b54472433f8a3e17943e787cd067e1834298852f109f166c2ca844e8d2308741e482cb0c6a1794186869110d624cc30683fd053e20fc2c08e0d071a1c74049820b1271203e407884e90d72bec066880f109e02c492285091199213e2f287b10f6647aa407c5b10f5e1eb440742d587920ff414f838d0b720b52348c19309421a423ddc08911c51c5617e92688e172c3435e84c6867f24ac49982fd056e0ff414f833f0e161c542738ea320da182a3b5c0cd04aa3e64072439b83e20e6c4764713879e0da420e45bf8792125438985be8ec30e343918ea31d761e04750439b83e2490415e81f10ed60e6c3dd81fd10d61d823ddc86f0ec3213c46d439b8ed60af41cd840103e21d8443881fd10d60da41e7830d0b6a1eec3db890911de13bc85d8bab24a22e9a438c76b07360af4200876103e2236c437cf3b1d7223941df88d90b42095c3c3c7870b7d21ae79d88d8909f09541cc892b03264862426c5f114fe0904421c4e506151dae7fd839a8ec3033412a8f3d0f22024c8f282fb203603921cdc2bd03e20e6c46f43d9810a15b21cdc39b248243e420088e5053e0e3438e8fb9092a238a1cdd0f907362bec1ec858b120a24cc0c984ef0942151c3b58f3b0e1a1d8447a43d987b224cc4848f3b11f216840fe91f28b8b06a48e0439b9fc223921ccc08905fa100420380cd04aa177c07283990d260e6c33143d9832613bc25085470ed61c343b887050ed23b94370876701260f2420085ff0bfa49c42e283e507b2025413480e48f2f1e5c3868791012616ec1d08ede8ec316840fe8f78892b0bf486142bd91ba07c618683cd03e2034c3b082010be20af47fd8495239618d43eb91b11eca183c2c084e708da13f47ab84b704a2210c0c9921504e9125615e81f10ec2213410e82cb092a080450d8f8f1425213679d81f0857b1d8410081f101560af47b086351eca16049078843020e2832421c6351eca160490785f101a646c48e58f6123d6285a3ebc6351eca17c4307846d0a2e415426a82db875e189a15ec761040207c40558f3b057a064c3438a0d05b6284a15ec1f11e7617c43b0821d01561f5c31f8afb057a292c8ec8a60857b080405583cd1086483c7b182bd0b161a5438b875514b1210e5068a1114260bf404491f30b3e41623ebc201079a291c5328a1714e616848f941db83b60ee2362c3cf057e0da41784495a41e0af610080ab079a101c2d082571ec61a1c908869503b2075c73e80e7005615d41ef80c9011202640d3849520821b14342847f057a1ca23b0c1f10ec23d8431a8f650b021f5c50585a11f4d1d860f88f3b0fae1d8241ec6e11dca41ca3b0cf3b079a20f42d08a350ec228f241ec0ab151a2a24200858b18191f5e0ff8a0a8ec30ff4803472184163bd237fc63f046907c60f886ff0ec21c8431a85e50c1a183c2c0846d09ce179431a8201079a064c907921504ea094425b862b09aa20f2390c7211f6e28a2390c6350bca18342c08a2915f61c841fe8a248ec31bfc10080ab215e064c3b0478b8b0223423b0c0ab0dfe3b7c34a870d0d261b847448043040242bc06681f1079a1e2c1e78fb7013618d42f2841d0c1a183c1b485810b36165427385bf072a0c6c2cf839d09320a74313921305ea1354446888f0ec11e2e37f820101563b7c34a870d1d1203340f883cd008e18d42f2860d0b0216fc2cf839d0c4e484c4ee8509148d1bfe0f880ab079a1bfc3c581ff14ee2acc3eb8ab510ce2abc4218ab105fa022431a85e50b624162421c3cf06d2210631a841c8faf2acc055830d1f6e1924557883f008e0a7c729836d0fae2ac23c5c6ff109a213c0f880ab079a2acc3c58ab505b62abc1e786350bca1074306860f06d216544388ab08f172acc1868fb70c922abc41f829f1d9e0db472946ff83e202ac066878b03fe18d42f2860d0c1e166c2ca86ff10d60f3c20e836910de2a1c420884310e30bf404490590b5e3a144de486f8bca18d405585b1248628ca435c5350c6a179430784e70c1a16040ff80ab061a20fc435837b083a0ea425b862704a2147c8d286971f5e14fc9218ae490d70f344358a8515121284023829f07fa1c7a435c5350bca18d42da85b1096e189c1288531234a131c34a870d1faa2b9c5868a2e8dff18d42f2860d0b2a166c307886f10d60bf4044924520b21bfc2d88fb7151521ae2f28af710d221ac8f5486f95f62a2c438886f0b6244a2433c0471d611e2e06681f101560f3431a85e50c1a16042cd85950f16234443383cf083a0da45198089242603841ce90b490cf14d4186810710ce219454285b10416189c70990cb06f51e2e31a85e50c1a160430780ab079a23443c580c3008e1bfc1e78fb7083a) (ReplayFast.packedGroup 6 0x3ede086818e9eef0c041b190b09e6b28a41e284130e6e024c79a4f5b80f629f279ac8e9019a02ac8cf80e09e3f0f147d190910a9a160412884130e6e1cec049870d09f2236c4f8ce83141121fe023809e90131a5c04987190e6e44bc1a0450187de3cd218fc54d04a23e8c1e284f901261cdc895831e89f3423c8d288d8863f153428485e51e3e0c7c27c90a913e113e627c85010a120ecc312914910123f9c00a829b23a621fa255c6270c52147c12884ab01ca0f6c1f1840f212a0d0a3d5c3f9081e1cdc0498fb90f5527ee2278eab1eed24de2d882610c591eae17e87358112424a25ac52d096a1cd413e90fa8da31cdc20543679eba0ecc1b390a889571a5c04987190e6e44c21b3c36709551b2649b86c915b6022474087370126067410a89fb01cd1b260ff85a1078a033484782590f561a547b386c907ba0e1c0ec8b0900861b42255c3ef0a5a0d747ae8f5b0c5a00ec13e808b0ade004c25546d1821e130c0ce86d0926f243412c890d126e03343d54fa7894247b27ccc5e50c663c7a7c8d13519b916ae2d586289f0b034c8d84f5f80363d3622f8e749d0f117c08146c38d7a1b0c743860a91ef07f410088f69e6b429419c4f338236010277fcf4d1f7e0f6c90f4ee3856e457439b8fb90f193b3e85c86ea9c3338644804eb18162095c0734ea184ae282274ad1510a89245606089149cfb3dec1d484b69c2709a41368ce09c2334c430f8d1a9c1b01fc74b4df39ea63422606c0fd01f608ea16bc2b705ad2eae38d869b01c12c3612c8ae6907b0fec1e28e7709de103c41e873895ef0fc406f4ae980763cca573c3fb1ebd2b162b2865494f329e44658ac4957700bc00b49e5877e2792557c58b067d2a362009070951702ac05888fc94ef0e9c75a49e7a0563c8c80048ff815623b2083c8ff020e43dc47649d1865a0ab2498c25701623e6a47fc9d1126223fc20480c1020e29da47fc10704ce2a0c48681f1159a041c47f86951cfa031c06f807b13cd24c679d893093a3041c4e88a6e93d31e5484749d1820e23b447f89e914d124e60448a609263041c516488d9be603923bac255078a1b2e3ca91a4899f0ffc0ebc58b1e79069e26783c51f761cec38687370d8e024c2d081fd04ae02c40eb8a8b1cfa07642e180e70b060324015847f034e1dd408a44cf955e133a083c88d020e24e44e888f70d9624c24e8c2011f1e298a49cc939111a236436588e491ff02ac7b1488d911a23fc49cc3cd040224ae7dd873b1ece3efa47fcf3b0402486c0838a26911b3cec0e2810711ce236c267c3c51f761ce477287370da6024c1fd80cd04aa09142ef8f3d23ca3b7c11780e5045a180c2c184cf015e015444681a4901f1bb41394797832609ca365c5a103fa3b8a345c16111ad0b360b08242820f0b3447c81070599195e0488c7a820f3f1487c880f0cae080490d8e110d1608042c5921b0156041c7e28a1e8d1708047e28abb21ce1a2c53d4657901e23941ff858b11d23f1432b841f074e1e5c0668255048a3cf4365879106020d6c049807f01c91e5e2da879711fd195e1ff858b06ca236c06682450cad203e407820112563cec7c780ab0402034c0c980df00f644747b386e704ea095c4e8493388c639d2495c2011f1e2992407c5f11e7624ac20f83a5101e0c04350480f9f8a203a495cfc506ca203e40780d31256037c0fe807b118d24ae06980df00f63b8c2d088c6901f23d448b893912511a2e499868b06ca2b3a365c6cb0b16195a365c9050d9624a23cbc4a11a5e40fc69446cb8326022412a91ee8caf195c0c988db04aa2a3232bc92b1212022412a8f3d13be0392166c86f0cae18fc2128b5b15f610841d4879715ce203c87c84070d9602ac90d8a79158a0b3455c4ae78be2034c31380df07ea14a402e830a8f2f41bc10088e08caf21bc32b8797101f07f410088f08f2f1b2c7c78a4e8d9723c42d08ee3123d195e4378f3b0cae08044918901019a095412285df0d9624541e484a1123e0ffc2c587968d9747d40c986cb1239195e79d886f0cae486c7c78ac48caf24040668255048a203c32b86e70e1a23342c5891e8ed70a7c3b590a28d331a640714ae59d7209ca483c3ff120d2ad61ff8f3c956708047a64ab184021472557c1fd1dfd2a362ef8fad0c011e5e3cb8600950b064c365c08923dd1a8606983f483af168405881d70d963d443508a8495172b543bf878901263d44542ce7d07b6103a53bca57139a277606989cf80f6037a2dfc2350b7e195249cc0890792168412b80b107ba039a499c0ab23b123e631f8ea491df3ee44fa48cd872e413a447c34d07712236786815c90e30954516486f88120302435c0ab01c120fe200860307c20c5a407c2551f391f5e066825522d51f3612882748f630f140fe8a048ed73cd43b5476d853e1daa19fc3fd053e128419f476b877e0ff41c647618bca47aa385c84d07e91c16535852d14b51a4661f8bf1012a323a2dfc553073716c413190b2867f0f243b042d58926090215ec2650c51078e2008f3c8183078c06081f107360af416a833f0e0a16fc34881fd11b11a4675c863511b6239446c8f65077e1a42382c33f0e0a07f475c88d904aa033419f86350bca16c4313851f11d2237c1e7841d06d2183c27385430ece024c3dd80e48e0b0cfc31a85e50e0a1c2c0c990af01622362385d25f11f2)) (q (ReplayFast.packedGroup 6 0xc1403648478a22063241ec19314511eae1c489468dbb02ac10090ae8d930fec301468b83263e9a2ffc06f236914fe250853e8b87157470e45078a0e0dc419942d581a601ec16a458986020d720ecc5a101621cdc39d80930d8e1c3484780e703b2170c126802b08fe461436b44b58bbe0fec7dd86b10c050f861fb838c876f0954750431f871606ba12dc40904b603b215dc4c305dd096e15d84b50812099c12d85351cee25247cc831f12010aee25a840904ce096c29a8e7711c212d415d436781123ee404983e507c2424a15dc25b0c820aec06985f104be162215dc3b704b619041b383c50bfe3eec39b873901263a8c15d88f5211e24122ffc8fd125e2a2c36444b58812099c12d85351cee12d42f289491f320c7c42a885323d50c7e2a682510c820f14066916b063d12d61db840904ce096c29a8e77096a17fc0ce8215245229e456645ff84b6102413385351cee0edc25a864101560f141b385ff1f761cdc049894b04a2097c8c080e68bff096c20482670a6a39dc1db84b51296097c51644b5819a17fc25a8ae704b2283a25ac3c51536449c25a45ff819a19041e28367042a47a4128916b15ce2a840ff8f58896b0334320888b11122a6c5828259096a45ac5894589a45a280c12083af1d86142c0cd807b036a063a1dbd23304b50ae60238e7e852b0fc406c833884b7096c14a82b885770fec1e28f9e852b46ec472425b878a0ae47dd873b0e1a096c1338409052a0aec74183b71cee3cec54b43b784b6097c5018f3b078a0aec15c8fbb0e761c347ea8f751d060a5405587391dca1b841fd826708120edc36e8a9309de20f454692570bfa06e41f2926f203a35421dbc2670bfd0aee14a82b904ce10242c582bb1cee2c5215dc25b05720edc14a821d1e760aea1dbc3c503fe24aa15dc5890b160f147dd873b1ece02ac39e8faf0e723b94370873701260fec1338a9309de3dac05e85b9008e01142a382bb0132038214ac3c505723eec39d870d04b60a5436e83b71d062a9406985f104be090450191b1035a0f147dd873b0e1a3f547ba8e8301561ce477287371f72024c1fd825f151e1a2c8598f770b3e2a7404489f501c20f947ca468b908e099c28f84e113ea437454e8203238a1a2c74b43b784b6034c2f8825f048216bc36e8295078a0ae47dd83b7154a1b7e0ff90da8b5f0a1c3158629075e16bc7d58eb2876f17c412f8a03035a034c8d886df0a3e42cc1d483b7075e0ecc2d787ab050a48f23d5c2670516185414d8303089e3f2410146df878a3eec39e8faf04ce080c03d81b51256063c2dc84e70a7d1b761e290090573096c4a482b911d91986044908c8bff065c10142b984b60a544a48e790e763d9c1e28fbf03fe286a14acf3b04b70f1436f825b052a104c39b8093211e17fc2a682b911d917fe13088d885730f14209873911c216f4472429584b61b7c1e282951e82423c8d282511cf21cec7b3854d143602ac2a685ff13990a5636f826708120a5473b8a52852b096c06680ab078a3eec39b809301c21cec7b383fb0e723b9439e8faf0dc22b9c12c82510bbe0a5436f8409057217f42778a0f0bfe270215cc07f0b16293c27782b90a3e48841d9836105f60c7404a80bc857313bc809853f013240e212dc8db08121b7c15c8e7904b61cec38686611d0628247d18a2c8bff16c42a6834515ba17fa330c4090dbe0ae412d8581212228b22ffc5b121220d145538465073b492c05e42b984ce0ae212dc3c51f761cec38687391dca0fec13392171d06288427785fd0bfe46dc12d86dd1ddd0d1606e8a7c85770f8c27782bb062e1b5c37a82a685770f9427790e8852b1b7c13383c508120a5406682bb1cee2c44491808901561e7a15dc0cd078a104c39b8093211e0aec1a2839d0f5623c47d18926873b23cc7d1892e868b033405591a501c20944044854d14c10aee1e284130e6e024c39d870d0e723b947dc80cd07f6177c15d839d0bfa13bc48e808901c20e7c1d08f9506890e761e2858b12521eac48f42bb819a02ac0708089149a16f452c429584ce102414a82b99cee2b2214ac3c508261cec38688db052a28b47d190910b0227c214ac3fb078a104c39d8f670e1a1ce477287371f72024c1338a23011202ac07083e5052a17f42778ac320be27d41ce8f94852b02ac07080c90196039c2c585830b122b3c82f89f5052a0aec15c85210cc11b7e1e28f1f1e6a104c39c8ea30dbe216447683fb1f3e239242cc3c508261cdc04980cd0e763d9c7ea87391dca02ac070807f0112216474b8a431496011c8184a43878a104c39d8f671faa1c3439c8ee507f6177c52185fd09ce3d6c7bac0471ee93d6e7ad89be9487162c7a38a4290b3298442c858b14b121662ef83fb0bfa139c7ad91bc8dbf236c13386df10b202ac1e284131fc31cec7b38f47143d216618080ab078a104c39b809306c63a5c7bb807f0a3e03841ed83e5145a0f14209873d1f5e1ce47728267040601ec19b84e7125617f42dc853e8dbf28b41e284130e763d9c38687391dca1cdc7dc809307f6288c055808920be27d407080e7052a0e7415d82b90a420f9406580c91f2a162c2c185890cc321643a386610dbe01141c3825a88ef01ec287818f08ee0ce27cacf950b753cd65148f35078a104c39d8f670e6e024c06688e90156038403f8e971e8e291a7e4c50f00f6) (ReplayFast.packedGroup 6 0x14643308d3f0c8626f2328c9c913821a344e6851909de413c4de86511a7d415e77d89caa09f1a3433089cc9cdb49b4736503fa1a20a9281cc197238a053c0199120a063005c36092348e3f0a7c38f40e9856e02240744f598a9e3d62366c2070d9a3dd280ec01b2326406e7918e74a017117c8b85009a01235d422e8d6ea013118c22f8e4e8b5f16bc3cd4ea58ca63a92776c6471dd93c762d48f1ca00f3d0c2e64eef81563bba7acc4a90bda46fa767c3fb078e3b3c7ac4ff5a11e024c7aa4fe784b6041a7f0c3d10c8e3d3a7e4c5470ee23d442094fb78c1a173c2e884890bd13d4e05681ff017d2e065c0861f171d384e2cc84650b9d37ce6f98f531c2633ea757ceaf0e613ec62d2862c9f4f13448ca4cd59f4a342410f822b19a93e9610f822319ad3e7e268815e9f3b3b5473a4f999fea39d27c8c36106f53e066788c7b012e30b27bbc53923353dd62ba81a48d5f1abc35b8f5b822a00140ae4f5983f61aca79ac1fb21b13c7e1e58f808c9319247e54eef819a1a62770cbfd05a638a2761c3d307a20e02750c30706c139fe29d853d1cdd39de18a91749c3b1d246d4d13b013935466f485b91bdd2eae6f3853b1cc11bce22b8ec7054a1bcc3554b838d3e39d2590c06502dd1c2e2f8870a962b272c0d3894096270f142094b118a5a17948df4b0987a21072582c35906ba0b1c0454add80560452552c5e5210d2a4e2f5860e8e6b3ee40498734951f16c431744b3846a16c40b784e30c4d0d0e259873715260d0a52cc5f10c4d006600c8453062a288e16982a4903701540ac479f84623a2a3cac21b239d1ace1298f9c8cc3099c2fb89c1139214640cf84ef032633aa0ecc1931f6210420d3c8c50cc226f435989bb1e7627144dc8e81034e0762330c661137627144a48f3b139a232c4dc4661819a19844dc825911a22b9c2c0909113991ace4de8775118919863308fa31399198612d80cd118a2b9c20486610b162712330c5df138e0fec1e285f71282041c06680ab081626f439b87390e7619840498ee50e1a3f5432080e10bfa272403f84ef138246f47ba8e97137d198612885df043a09644dc86b30b6208847c8862c8a033b644e540e5819a095407244f98a22184225dc2650f2512e612a8392895b12e42568f2c89673ee404986608687104420983d7068511de04480931f72248c1288a8f0c590e4e49187370725039e1e38795047a1e7c2d2840901da18f40738fa30bca426c3c9825104f2183428f84ab08ee16441e38fd909f20f6c25d840e88ef11dc04987371d02296223bc4f91445039e20480ed0f3e18f42d280ab078e039c18084771d2e3ddc1b183d300fe14c449784b30c5209448dc44b387d612cc0458013205a0aac7964477878e2a9423b82510d9511de1e3841301ce1e7c2d2840901da18f431685310c522a9418080ab0e6e1cec0498f67211e206c56e8267040601ec23b850f05060ce428084690b9d2b761e38add1e59206e07e80f9103608440f74add9e8e2092552c0ab078e08f45528fe1081d2a961fd8a2c89771024076879f0c7a426c2d2823d0e6e024c7ec8821103e031c8658fab074a12ec2ea479f8f3e1024076854d04a20f1c3658aa4959f0eec86a43e187760f82508c3c51f4928061de906489cb13946d4494587963dba167c0ad059d1e9e1df87a691fb082c500471f877a1c7a3bdc3c10ef5202620091e081cf1e7c2d2840901da18f447e80e707a6202413c90d290130f4c2d2863d0c5a18a42f78533095a085c2ea40e781ce024c39b83c71011039e47e879f0b4a1024076863d015608f407380cd211e46940708251011218b431485ef142214cc108848709223b842ea48fd878e1024076879f11fa251404987371013103c1fd8808928b1024076879f0b4a18f4055823d01ce033484780e1011248cc50848fd8b4a23be10b894481cf288c055808901c2039c1ed8251081618b439b851f11dd1e7e1e380ab154a033447e8acf1d2e01fc3cf4acf954a0334055825b1cf21cdc0498a7f01c123f6055825b078e23f439d8f671e8e2922552c23d04b628aa404c0930e6e2a944048e8116412a967408b08901302244044aa18086131417a43d981020f6254ec1f904e929fe0448a5e8727022453f841307b60f5c1c980e520ae49a254bc0651da10d0e1cb834295270f6c208434381122eac1a14a8f8a3e4232255c62904a202242558397072641641f180e8951b095c50c480f901e1d0a404c2b710112a2e285833894ff1044491873694f313042ea4a438426174a4fac5a70ba927c660d809b1919252e2f887ab066e0cd423789fa8a0718e411a423d8a0608f22d7cf511f75140e204826701d90b56180924e847b102407686db04b623ac20480ed04be280c0d680d30be209048d887ab01560f1c11e85af05aa06d4209873b1ece02f40218203031e13fc2878f57089e42cc24391c485ab097c03d8858847b034c2f8825f048246c43d586410b5648b43158503075e0b5453f823d03363eda4a3c3fb07ee2ca2495c3c7125524fe5c183f4925f004400a829901160d6a491cfb90126022407380e5073e402a48fc0ab01cd24761e38fba91fb104c20883c707f624fa47ac3f7149d23ce12a8a2083b30f140fe825703b21ec2478c09518012226105815690b317c406982411d86124c1d790b290ab07f412b827490a7))) (q (q (ReplayFast.packedGroup 6 0x177c20282fd0d05083e0fd8f1e8147020c4118155014621e443b87c10fce03a60c986dc8147020c4118011009a0554593882b0896005421c808d014647542ce820f01d21fe43fe87f50fde011c250858b182103a67a586970cf602ac0668255008e02240748e8920ea027c29d88a4841f112c21c859d164e1f543e887a50f9e1f2404491d10b1632ca051c011009a2c9c31a80a30f4a1f3c04491d11969028e05180472189028e3fc87f5008e128460940839046055441580150022020c051808d041e0a8628483de841f18fc22584390b3a083c3ea87d10f921e942c580891975083e22584390b3a4754008804d052e0a843fc820f008e02ac044837311f241d2150c011009a18fc10082a11bfe1fbc023858b182d0a8682b87fc841f0adc443820f0ff102ce0238bfc8147020c411815510f210243f380c110e627ac43e8dff0f81020e41181551056020c43c808790ea1f9c1e287d681072a2c440882b061a208c0aa8379078644ac39b8fb90e723b941fc82fd056e020c41d85df048a180441b883b0b1649a43f74083906e0a5c148844b078644ac39b8fb92052021c04182b705fa49a4851851f0e861bb439d83f9043a10142f28633175e394c31590c10f1a0a8412881af1bfa03d411280a304e2197c0fe8201016522064158a8b1046055400a80111f4a0de48ae87391dca220444586330fd602340448cb09103177c12283fb110218027d2c8ef10012206443858b11012a2e545880d910623bc4064a8b82aa227c06087f291df0a5c14d807b15150aee14b8299079e0dd415d420f819a02ac9094155a0f6208c10e908711de0044026863d088e112c00a844102de083c0d7812302aa0dfc8fc420f8c7a098449b820f224923be31e85a507a648144778011126e02da477c5a511de449240ac3d3102933d66848fa519e942360669246a10f41ec76c8822a0f741ec3d74ebb9d760b5a83dc82b080a0a5c14d907b0bbe09143ed82551e9603343498ae71dca421c449838507fe198c30182fd09ce477a843c82b002a004431d808d1e73091479c4fff819a3ffa83dcfed107541ce2f880d30f5527ae1b989ea8f0327942c58781156b3b9455a507187a24812837c3eb07713b56265845f09e23b548bb504f8156413a27dc50509f517361e8863b0b9941b6268916ca0cb025c64e4fcd812e2f021a0c2b7053e0bf416b8fcd06813da605681ff223a3da4899505f81e212043a54f7981ee03f46ac80f71aca088c89b40c3815a030a46ac1fb03fa23527b1d21d0a8537467b186e68187011c1e581fb1ba2030a361c5e50d85199e02384a10cce3de22f3c5950bcd19362d482130c991b2e1e386ca94f30e5c76f464d87a2193453c46838d0643d21efc40908490f767918ec687470f741d183df21bd3d1e1e58f46a0af022415b80ab20f63c7a827c3cb008e41d2824c0f901ee053a4e4c01d139140e62d283d3095a1752803c2790a993f9e7b48f34902f0cb440b456d81e60154013856c9fc715a432a45238e12148a7ebc2e500993f2e6a28fb59a7216e46834fb385960132381c0ab079a08043814f738bee3f9a728c6312091302e60582d31ca13dc61e985a90426434a7aed0cf02093d6e01c808e9e9f033412286988d6707f43594bb38a7214f45d945e78bce16b23c6c4030f1a3f5c1d14edd8b4a4172466c201119a470a766cfb501753ade08490389c1f137c1854dd19ece383a611c0cd15cd085e10b83d30b4a3dcc2ea85990b2612b48944bd587a63f8a5c0c511213d288e57b8338941703f407c81ee9393115c5114009801200140e381a5138f10b408b49c38902134c7ad47318e6235d40be8c568e6306040bf8c3088573c0422d8ecd08561cc24dfccab11f32f341698ca690cf36ec1698bec8fff096c060477d88ca144a3b5c5970e3f0864866468584ae095454046618c320fd2328c941020e20da324cc23012a2f521dbc3b712a61466129895480bb185c02e851907e9182e76e807480c7018c04645c3943a255c12c8a0a8a3313741a4830a8a0315a40cf4425918a271c28c89cb084a140407589bd128218d431f89cd139237fc0c989bb0d0e3cec4dc45198c76140628c89cb07a2140458489410b8626e430589cd137a095c0fd921b137626f440087ff0b4a296432489c9033e064c5c08275202e1b8c49189c28c9316947ac85290a56401a305c519139617462cb8aa48b8714644e585a9128202ac58483d11e9e08344e289cd0ba217541e083ff0b02126426289bf008e41d438f89c106ca270a280c5010a3310940758519137a08047c48941137e02ac0f88f1f13821a147b880931f720e9c3aa8f5d1385146628c89c103e2250228cc9bd139208042128e8f137e12840cf8047032637446f4814b17e1109646284251f8a26fc1e585191392170c210842307a20d9402389cb1386128415b8fb30dfa024c7dc905f1281170e82b8519139210947e289bf118a128432189bd0402067c023819317aa337c0a58ce88a3323e4212c5190c7e14642128eb7139510964e289c10a3210944df85c3139a162c3b687231d7627144e08519084a26fc14f88c507823f2c4e1804705ad170e28c8425137e27144e0877d0c92179421183a91386189c2e1851f0c1616043b54519938223144e48651139614644e68635178e271443389be8a3327244e085f709de) (ReplayFast.packedGroup 6 0x9cc31a82971cad14fe139883500c60a5c008853f0d1a18d441b91f50d861ebc412882f09420a7c0268047180914fe139883500c620ec29f883723ea20bc55788248a7f3bec139444b85a63022139c835106609cc3e1882522ba1cdc049868b070214fc273844b0f6620ea29fc83322ba1cdc049844b10760a64031829b0022005404583610a3e1a2c3ed873d1f5e150c29f87c1032220dc197863d0f5e039c7c047c3906609cc21c883500c60a6c14c80150022022c1b08e9710521d2439b8093089620ec8b384ef0f81112e4a48fa310421f6c847881c84e709cc839882084e720cc3e1883704e6112c73c87ae88970f4c3d28823052e0a643a1867f089601fc550809e88971cf47d787430dda1ce477283d3106a018c14d844708960a64220843906c23a5c28f88290a8a202424c91b31ca21e4c0fc87cc84e71f0c41b88330f4a20d42208439088e112c031829b053220948ae87430e7a1bb47d7827323661f3c1b0851f0bca18c42a184e70c1d1f3e00a8011011509ce411824504e609543ed47c390461e943ed86dd0f5d1f06031851f10660fec3e0873d1f5e14b42a181910f4a1f0c36d88370a7e209434580630db620dc12f83631052085414487cb8ffe1f6a3e1c0151d16489c40047c1882220ca3d9c29b052e13bc41491dd10011e9641181931069093e1278e748e5f016c1a88f5a8ccb114c23e86650e5e12922e1c55721fd0ede1db85c28de7007437941a7834e109215cc3cb05710efe1ff83be8ca3008c32847a1879a3d4a3cac06511ad1e361e5907c8a33095c28c464f8c9e1e5232fc4630cbd17362d285cc8d170a6c34541078bee041a39ac06b10851bae0cb90888da313847e345c1878e3daa1dfc3bf0b811ace1e38efe8d1724bc0314683878e3efa32fc0230551194e0c9893104ea0f6c85586ea8ca3118c81f464b9a560c5469046019da63d7a274cd3509d214e429d8d3289d333ac29b8ce88973117c7cc447785960b221ebc9931316162c4c8437789a6088c0ad43679cc2398c29b8e64866732b420d8cb685230ea43c741d78b4202b439440a38b4a18e452c408387a60bd2031d07300c6208203ec0930da1018e27480630106028c32980eb08420ea42118ea5002a382c0cd855700fa189c0aac3f301bd028e05187db0106030440640a38fb6096c1e280830146087422581af00c6190467c8155043e345a0aac0cd22d620aa051c7db0106018c320825b043a111c00a826102de347c66e82211a2d020e41a882b01061f6c1e280a3019a018c58987370e721cec0498ee50e1a05541a1836721be1cd431b83a107ae1f547ca858b0f910556589873701264232041c0831065028e041883310561f6c58987370126423c051908d0f65028e3ed8b130e6e20ac2d884768107018c0aa80830c86112c21c859d01d62f1c59382151f95020e03180eb088e11043258f7d075212e2031c1d7010613a403188231056028c1488333019a09541bb87cf0a0f0f345594377819a095454281930182091436e87d520861f0a148c08309d2018c0aa8291079e0ddc7e28f7b0fd61fd4223844b08721ff42ce85130fde162c932437780c60a441e780a3010613a44118155052e0a643fa87a5032608041bb841b05de0bc40a5814919bd0dde2d8844708823a3c1bb84b98a661e3a1bbc7eb0fea111c22584390ffa167428991db0fdd0a460eb87f28147075c04184e900c6208c4158291052e0a6404480e50d2a024c38686e30146285c44e85a103fa1acc1e788a70f9e18d42f283cd1d12183402185811f9e0bd2051c08901ca024c37180cd04aa2a140608193048a223442a806f01450a4600a801123ee020c3fa882300c613a40eb825303fa0aec373870d1ece0a5c14c87f3079e1e947e88291070d0aee0c9827483af208c41582bb09d20f1441184130e6e024c7a587da810720ac411808303ae0aee25c87a483af208c27480830eea10240768083104613a40aa8063078a104c39c8ee505761fac1fc81d70a121f6215dc297053623bc283865083af1ff40eb87ee8107018c15d80830667208c3e584e9040220ac00a80110fe603b40468089041631aa041c4e900c6208c19982bb109223dc14b829b06ee2284283808286ef168435986e70e1a2794449433389d2208c00a8011078a0ccc3d984130e6e024c7a591f686670f1420987370e76024c7b3908f1e6a1e92148c043208d028e14b829b109621148808802810f094c7ff40838fe6030444140638146020c031808710ee227444b90a11109021e051808300c60ddc2748155164e209414b84a11c9a20a414f882e80c720ac41180a309d2284403188930fae1fba031c823014613a4415808700c60fdc4118083014613a4415806314220a5c14d837f0666139c3eb868b0fe9018e14880a302aa020c593914b0bca1fcc3d5882b0022018c1bf8089195513a60aa88368523028c0aa8083164e208c14886550c02197c44f87a110f2251c454889922be177c12287391dca3cf4301858d0b0e13a440c8683093a14dc21881090d3a040c8928d828d07091471a465f889610e40518155010619542ce8b270cbe452c45091d71125197e05181551046020c300865f10fa226c2508e810e761f541008fe88cbf208c0518a1107f6103c39c8ee51e7a162c4174601914a227445388971d02162c55a87388787)) (q (ReplayFast.packedGroup 6 0x2dec8cb813485a3006c1248099167e1a9c395869d1e0211648c68b7b0e5e3b1c5b34189834603fc02d82d103110d4e186832d0ca22dca09ac13516cd091e5ba824716fd0b4616582d316e60cac86441a1890e0682123c41b1691068e5ba8b7f048e14040d1428785a61bca123c1a30002091c5b6428387ba05b2123c2831691068e5b48b6f00022db410a89bd04d62dc45bf86a103462ddc22c800116da040c353872b0a7611f488484a3041606fc5bf8b6f16fa0a1c4e685f90b162de412389f8850f0f245bf8b3107d60e0c30883df048e234c4fc8a1713fe02b47408ff30e6e0b440eb42478aba2dd20d1cb6f16fe00045b681a316ce052c10a8b33137a006c1358b710c3e2dec8cb86ab0d3e09220d1c001026a2db20d0c38b071211948024001969200045b48b6f04de03fc06e8185040500060d181a116f62dbc000826906a900060008b6703422dec0978b33092203e40fc838b07120eb41d783a5048e1354227846508da11bc5bb8b7d0ba62dcc17a85b905a62baa123c0ff137a043c0c641a589aa14ca0d0cb7f0a3e00045b383e9075a04bc0988b7708fa069429a853716ea2de40d08361048d06861f583af034218ba123cb49075a0e9420d837d06fe0cac17a41a59666006c0b686a70e56116425184a50b720b2c1698b7d214a2dca0d1c2871691016e16582d316e627445ba400796d22ce404d8b3280030004003846308be11645b98b7916ee0acc8b2868b1671001e000805b000e06860338b48800f068400381c716d60e2c0e281af16de087435186d91e062da202dc1a103462dcc0118b3f1f322dec1a98000800f091c59c81a10d3a1afc7808007166600a408840078226044421680070056069459f8b6b01fa016a123c1a103462dcc01186a30d9e000407f806f0d8a2dbc3e08b7d048e07145a487b3040a16e45bb820302920612123cb490d8a00040d0869d1e021a8c0d18b7300462dbc07f838b0f5e2dac0d7821d0db21ecc12347c181fe00040d0869d1e021b145b787af03722daa3d9c26f16d22dfc0338b3f1f321a823d7c1c700de0fb406f87af030a2da413782028f5f019c59f802b029240045bb46c58d160002346c6110bf227320d1c1a316721a9c395800116ea1a34599916505ca0ab45bb90a5065611fc5be8b790b72128c5bf85370d43187c5bd468d884e0002345cb33084f025404d8b3f1692019c5b441a38d4e1cac5ba8817065a2ddc75482ad08fe2df416585b9094d068621381a080030004355869f0346109e231845f16e62de4159825d1671068e00086ab0d3e068673a801f1672043e06e8b4880032dc40e4810f0d7e1a740009001022e2ddc2138e750046006c5b991651665000600080291cea05b4599846316ee45945b9410f96de2dc40e483af03f20ec408781f707da0fac1c58241035e2dac10f81a10346001c4e34287850e2dfa02dc38900b62aea1aacb7106a7187c5bf410b874a0fd2033c09100ce042c345827d01da0da420c861f0d89019e13e806704ca034c0768091021618641a9861f08360d641f4868c80cf09f4076810b04fa186430f868b012218fc20d819f00ce4184105810902a5019e01c8ed1228e019c1a9835883db016c768410b84fa042c1aa8f9704ca29641d785f101220d2c350410b86aa3e5c860809106aa0d3c7cb87cf0d16419c0f680f702163cb20f6c09106aa0d3c34587af0f661db40a981eb03da41ba3d9c35504fa105c07647af86aa09f4048802f01da1e961b4804c8edb077c0f0906e8d8b42c4778830911ad0d5613e80ed0d16024413e8afb033e107408483a50cd20d543118ebf07ea235c76880d3204a054a361c6c31ca50d4e1d6835307e91b0e731831518b51a2e048868b15f609f407646bda1820992346c6c50612022a345c27d027a067c04880dd01ae1a2c35e82650eda0634232868d07d20fbc18090c10f4a3be2346c46504ca035c07686690d1a0eb41f586c28d1b0fd4346861922711db603284e50966418c58246bd8d16035c06e827d027a067c04885f10d7a063412181b90eda0c04183877d1eca1e9631a80ec8edb17c406b83f5075e0eb452c906306b11af62f8868b01ae037413e819f012205d4032808b00761e9425886bd0f5e0fa48b1876d06b11ebe048827d0f5d1e96032808b007609f40cf816302ea17c47c2809101ae1a2c06e87a507d21ebe07686c5806e00ec33486c48f4b17c43d5835907ea27ec1d78469097a29643b6c33908360e02345c0d704fa02441aa862307ea0e9434580ec8d8b0ee430e862106961072361c35908364302346c3f50bca3be2345cf971d3114fe34f844780360922220c3150ca10e36269838c8873134c029838da32e3bcc0ae4237847208da14bd0cb2139038e03180e305360a6400ac0150022022c296836084e7162c3b640e380c609cc071882906ca1a2a071c53f01c61f2c41b40e384e60a5c41280e3105d0a5e03182970536005474988d70d89038e139863b106a038c41d84ef0872111c1868513052e431a071c53f04e620d403185e50c6a1eac06384410b4a427481083d10f2641c428f83690fb620bc12880a7104a0ff41de80e3053e1a4c34b8ea31f5e0e342c090bf1fb6401c3d2444184e618d441a8441087220dc41786c3083a0f3c34646c3906e20bc139883500c6110421c83690d1b209426384a1053e) (ReplayFast.packedGroup 6 0x64c6ed8e2304ca16941098f710baa26640a480b28d3313bc71c880f0f2e1b9477288092416260c2c5897e8d0305245fe41e38d02030434c8a7303c6147612a8a2883c7078c42f890910ba2b8c2d283d10a3a07e47e184270baa164c25784c50c0a3cb44e3852f2135147605582710dc61b9c4918f6715a23c7c3898abc83c723a4055851d1e963d3c0fc86931dca078c453858107a23f0a34cc6810f2221c451680cd032623fc34c479189de38e4407879104aa28aa3c8c40109de1e4448580ab03261e5c57086988f2320243c8879d01261bb48d28ae48d03294c4798681124e2b340c98eee8d03288447080ab0fb50f0e4778b99173a24ec4c7892f130e264c4be8e390802177c87a8e310f22251406380d907861a04624898906220da48648e28928b263c4978e3917363bdc77c877d08da38f42e683d6927723bc51880c1147224ec51e825109de38e451d83d11289271e1bd8e30928b16948b08aa6927728f42778e3912762adc407c5a507a2203a49dd0f50f22024c8d288dc926b026c5fe492f930e13bc4c948f981d6345a47bc4e51e2923be0768d1691ab3ba48c748d3924222f4142c0c112750a0602383cb1faa3d9c469427b85020a1413d9248850333ec70382811c010a161428e2291a740d47a348c79da640aa439c1a910e51c1604487048fdf07f43f748ab84ca388a454d16902a51c662d081fd0f0d1a5e38c86968ccb14dc33248a7907628ea293c4810a4d22968e58760909b0fc442642998532445a1aac59906a91bce22986f2852318d414848a1803605b2362c3150d8915fe2f9857e85a311b416844278c76109a44fc52b0a5214b4031844e913b085475b46eb842a1baa10bc63d042d21361f4884c83af0f340eb4649940e192404c8fcc9137064c4b147198e3240a244cc097179d225e53f896491273eac801488b84aa1a62443c0b5023607d2329c1fb04ae194a442c5c71d351dae0c98a648c8b19143b548838a5a46fa440c5a9148521f627f915286830ef41a045c58416171243cd053038516ce0b18161089e005c2d9919890ef12644a248759b4e106c6d24873a0a64702425d0110a8d0b3605a90270d820b32424c11d029d211628f911e9087143c8be483b832629c241bce2304da381a41ac3650d1120ce2f78b2085371e3c27e8f56802b0a6c00a482f801e013474d4445887e1112415cf2d2135111622285329053086485f47079c2234b2347c68f0e0d209669f81811859208e7a88748904314f4694481d8886112429948198b4a203e8b09098901b0fbc1f8823e8b73121c2ea45ab8b7216aa146c20305191fbe1e287ee8fcf1f9c208480787de0cd2401c19b051d0a161428d089003144489e47fd88d611d42e947f98b4a18ba3fac32d031d1fbe2098f2f0575190e075864313c51f9e0c9880e8fb7064c7a747d98e6a08da32fcf5d0cbd1f5e1d383a9092d1f566a88dd485330a6414d835900c51f468858c0e8f9f064404c89f08f9b097c3e5c197245d1f0e069824085230a4421047c193b639e23d9cda91cf11a2e67a8cd50d16088466847af87de188c1b0457f835a15fa342c3fb215a20220b5cf670f4105a6342897904a6260a06ac16b21c605a406a83f4848f091c46a89d68e7f033412a873f04e11d4e1e985a50c723fba306c84f0bd2183210dc21b0c0a173a396c02f06a2023a379c53723351b1622e80210549023e032808e8d63339c5ed809b18511a863388ed302d9077e0ef83b88c97192c614468d926a43841dd83c112751a2e66a8cf28457388c1158df48b7317b42f78f37222508ae1158db2802b0a6400a80628a03033458644558d6217f2216c3c507762ca2213c5a507a242fc23385d4874b13bc6ad88088713064c4a6438388be3e74279435584324562168c38b05a10d4e10e8ebc85b70fac16d42d18c1216720ddc1bb1761091e10088d5118d06ee5dc85b9172106d61c58389100d068e2308e7483133ef435a411787160e24845410f89a6463c29d847d0d6e1cb4292405b8dee1d743a9916f094900060878000800f14d49314001800e045c0008b5f02120854094814316ee2d9c5b6800116be0ebc1d883a5038206d45be85d316d607d42dc81c713ad001e02d8006822f016c5b48b6f00022d7c0dd8b6d04de3f9202dc00116be04240008b5f0382016c0008b5f07d60eb41d28b7d024a04e409e8b6716da2ddc22a85b9022e1e0c2af82f706562dbc3468b78822f2ddc23f8b33005200045af8b7305a6129c3a68f01022e071c0da8b6a80b7000409d8b5e800300045b6805b028a068c07f810f030904d622c847f0949016e02d813516d200040a38b6c80b704d45b4824716662ddc0c482cb00b62dd459c8095084e2cfc1f583af16fe15a4828837e83132ddc599801b04921a9c3958459026a2da40d183eb075e2dd40c48b7b08fa129429b8b7903022ce4213862e83132ccc09a8b69048e068c0008b6d07120eb41d883a50aae062459f809516720d4c1c0807705ea3c24096843b2359062609a8b690aae091c0d180ff075a0e941a890ff06fe0d4c17a832b031904d65ba8b33026a026459f413596660644168818916ee04d42a782cb048e22aa09acb3303220b440c4813485a32ccc168809b16710b465998099167e091c1688b7706a604d42a790fe826b2ddc599801b04921a74780800116da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc8b9410f8032047c22085d71892376c0ce8e391c620bb471a80110812091c6d98053012e32742b0810f1c75091e17682df08e203dc26d915502f2146c1b5854b0c8a018c025813f0c1a3a9c703906701be091c101419d8596177422e86c50dee067404b875d1c62014c64e85231b65175e220813b023d110608f8c4900320b2c00884091aca118c2eb8e390882376c71882ed1c6a06dc353872b012e463464e8e3b0ac3152c87f44419892006408f85d71c7235940088409173638c42b084411b6618ac71d81050d3a3c0422d89c3025e364a315c5c3025e32746c9860b88561a74082444182ea11044ec419d804206722ebcd6508c6008416590d10d89148e176872d1c6a1bcc71d411f98922ff408f85178136376a08fcb9b023e148c0bf84711c62158428b862b01ae3bda291c11f1892008400c82cb1c720c5436286f90cea01d40298db302e2270208fcbfd189200641658d65023e38e41bcc3791c61110682a873286f31804008840906f238d4450869d08b6025464e85c31e5238ec8c78db286f31584008840908ca471c6d9809506fa32741a881310bad047e2208d648033047c00c8ddb1892025c184d061193909ee04b8c9d00ea014c3ca8db284e3359423180211ce9047e00c8ddb126a312200cc27b023e00620cec60b0549006613d8535003200442048e391c62155c1bc8e3b099604ec6b282711c52403c830804d033206740a28309137a381c866824684e339dc6244019989209ec13885350022102471885670aae38ec00c833d06f100662658e3508fa2ff400c8e291dce35947af85230d390066265847d0032148c378462ba4b207047b680de8c03014c028864d1b6509ee008840904f5177618a8e3105ca38a22ebce3b0872364a1b6ce3b0e5a3272194c1c92001086e06e8d168167026c6244011843602cc00884250652034c5cd836d15f61c2a1b6c21d0bba141430081091b663e246b282af1c52420c34e845b0bae32741b680908c032e6c3ec836d86da38c22eecb9b244e2bec3ec432983321092138ce39023f158471840118436004476080111bb602cc10d811f0e26024464e827911360f3c0698b9b0be20fd439a82430bba169426285cd0366175208fc9c70166086c5cd811f0e0a20544ab411f938e00446ed80b30436034c5cd8d171d7217c41fa811f04a21c1441d820104e21b8c0498329123e226a194c09701ba3122008c0b3043623e411a801086170d1c1dc4309838a009405a811b058e364c0208149027638d44f38d64802302cc10d801106121c4c048827919390c264e380b3043600440698b9b0be2345c1fa8309023e0c2c37d411f8be2047a185cb9b01a617c41fa8067193a271c0cf81091aca0ab4714846300461e5c6c98131006638d47708a2e8023034c5cd8267033e17c41fa8011079e1c4c42680910fb232746d9830b173604246b280b708520ca46c9430b8be22e6c1fa884d0fb236cc006804b1c1e0c2c5fe8e3b1dee0be471c81090d6a18046b240119736034c2f883f5138e004408fc62b20ba0d241d4841c8023345c0338c9d138e2e6c06985f107ea0c1c133819f0eca004400781091aca0ab47148463020a008c35286f70f2e364c0988033023e38d45fe89c90f3a3d0c2e6479d806604c471a8ee10f3a25b40608a908f2f3e643cb479d826204b40198e351c0e3b840fd849b893622d23cbce3b069238c23b2c0d3173617c41fa83090df51c1658485a5202d1bee06987ab1f0a005a242c095189100b6242802d022919367948c9c8a5b14b4051428586a23aca141c45f2039086e05988ef12c21b6c14140b38166086c142449b922a2462142c49b11de3e2468b8afb0b62024464e82850c9a17760448a7f0ae303045264285915a2e6c4ac80471c622ff420b8765009909e68ce895684ef2a540608aa8843709dc76c80b304ee345c142821b06f238c210dc0150b4a2c4429690a91f6217b42f7827904fa1304417821b0ae211b4375851a850b169437d427791f202cc4b082850f3a177413b8a6c8bbb14d449b852d01221c1464e4277818209da059c0b31fda177234cc0cd1115177605985dd11de1f6c34c885d1a2e1e5c5388ab10ffe2b223cbc5e50c1e126c76b90c104a2147c3cb485d8166177447787db102b28c40608a3a8d3323bc34c87da901f243c06089128fb7255c2f2849b1dae430428f896304a2179430787978f2e1ba47d784e70326150a3cecac701822b7a142c28512411a6647080c111d50a0e1418a508bbb23e42ee406989b61394034816e8bbb02cc4b08fed212216047d18283158e248458c88d11529126e1db88aa87871ffc5284283818229b2059cd17050602cc0758960850702cc68b80eb05062c6c06083c316590a0e1338283162e1ea459583c38b4a205413d428394a203042778e3914da169484c91611d8638c213bc277152909ee1c08e3084ef09640ff827a83c720244ef8f4a8167345c47783c303c6258c477895b0166259c2778e39101e0a0c2778e390326376c92c8d65115a03bc0c9840109de080413b86e50dd21b847728faf107e482c30185470526118c08285830bba126c60c428384a2260c0b48193101248dc3cc851f1f5e404a059c95b11de1a6446181931bb638c420b80b3136e0804703812d028a04e40a38d9317fa359471a804505051e4622c901a8167) (ReplayFast.packedGroup 6 0xadc1e48407016216841d1903c82cf06740b344a3a0ae3d148274497812e32c2202c2b7080a0f34055808920ae413c81e85b70745124e0238c0e806b00d475a4483a11a3b2c35443a1879a080426787810f360e84409446b811225aa220c6e11dca20fa0efc1e103bd0f9e055869887bf203c4594379995e025462c436d98760254644433d9c2620aa184c38b0bda18a416fc623039d0b667158bf905a63892157c34b0e690a6e286829a850f0a1c5eb428b8a9e0a2a06ac0d519c10aa62f29102854b0b2c1c042959c42019c688428b890e0a12143cc25012a31b2018c0310ec509ee834860e84e344646db8e8a848f164c44f421b9272259a0e8c4e12109073e11b86d081ab035463641cda04e07d209ac08d026a3c2a0cec5f10bde3cb4889811d04c9059e1d383a9092e412a09ac037011904ae22d89c281ab02645eb405785960dea016c2cb055d004606c83f4800b00b4008812b00220c34002805702762ff409e8e35024a059c6c940579aca38c40168057000a00441868b9b06560cbc7148c4901aa36cc08fc08f21d6041206ac4d502ea1ccc2f880d4805b0734002811f1c6200b471a8011000a015c71c8135189206747cb8056839b3594008800500ae38e40168e35026a312400f830d20161a94339807500a232747cb8e30826b04d46b2811f026a35940928d931c620c341968167850e38a209ac13517fa04bc6c9847f00c636cc2688eaf193a00bc0b3910e826b0c3445086a50dee2724714832d1c6100b6002802d027a3592016c011000a015c0168d93026a312424385511c720c3400f900b0d4a19cc04780751b6601447598c9d02cf0d447184135826a38e2094c023025104d609e8d6500c636cc22f8135193a10ac34e8f5f0d0104d609e8d65028e381c34091770d3a3c040148d1700ce388c0e4811080c7138402d4057800a0044186805700c604ec5fe81671c6a07346c9828702690736002812500c5059e002813d00c502ce00f8f9880c7359402b8011061a02cc71a845900c636cc10d8c49018b023c875917080c73594059806300ae359471a8011061a05ec0628c49009e007c09fc6a100e902ce6b28057000a00440598db31c7605240988bfd1b2610e48cb8c490d560cc434f81051c5102ce0028149016504d6714812b865638c2094ced3126502ce02b80051e5232745fe848500ae086c008406380ae38ec0028011061a06040ba8c491b661804269808f13ee19ba02bce39000a015c71a80630166047e09d8bfc8167018c71d8011061a1bcc3ab8f0101663b1c6c940b3824a0012031c0631c75023e00f8eda80c7004418686f30eb63b4c6b288a117fa1d443ab8f010a6e018c6c9813523120b2c18440639aca22845fe812f0009016e0b9880a80af001409e80051c721a046b2845f1c76015c0168d9280af45dc34e8f01232d00b609880059c620014016805b00220cbc624832b1c52008418680571c76050c71a80631b66014c03a86710d5a04a46c9917b1f2e3272031c05b00ae38ec0028011065e31240598dda80af0014016805b00220cbc624832b1c5200841918ddb061a2e6c02b8db302f204fc0e6823702ce419202bc05311aa01d2016c00500220cbc624832b1c52008402d8ddb061a09c4352867304f500167188e3900ae38d42298ddb0a7a001402d8011061a018c624808f1c7604a46c9847f005a36cc059c72d20c9023e71c801100b6001402b8ddb1c6a14f418684cb08fa1bcc3ab8f0108b61c240948d9322f6270c2938115193a36cc19e8025011d018e71c8e35061a018c2298ddb0a7a0c340948d9308fe00b46d981770925018e71c8e351bb638ec23e84cb0a7a1bcc3ab87090a49015e002814300b500160028e30805b13444fe86ae800b38e46b280051892007c6ed845f00b600441868f4d0d3a1a9c22d875f20da025c7bb836d1b65001671c8ddb1aca117c02d8011061a0cb47148023000a38d429e8f4d0cbe1a9c3af872b22de13dc27984a307fe1334738879b0e4a241a002cd65004638e46ed845f17322e7424c81371b263d34328865f0d3a1a9c1de8f0108b61d7c7bb8e3b00c636cc8d1802d0296001402b8e0680c7010c5cc8b9d00be1cb464e802b15ba00b4088848305b21bf439481d1039e388c3cf8df480b7016c5fe8ddb1c62004419780b280b72ff46ed80b31c6238e408f8bfd1bb60044186832d1c5211740318e350a7a3b8402d89c880c7376c71c812b1c7603dc235848700c507366ed8837051626f2031c325065a2e6c04c8d17193a0d4403182951e5a0fd202bc4d108ba1a7435286a71e02116c37b875f0222468c37782a909ea07340e5805700b20ffc2ef83e682570cb4714845d061a3ddc3ab875b1e021bd48cb89c91b2604ac71a411f97fa376c008811f0166086e1978e30823f2ff46ed80b31c6200441868ddb1c72359422f8bfd00363d34353875f1eee38ec35286f70d3a116c1968e29054a27241658e35023e086c1238c9d1f4e124c6d9424786a20f7c1bf421b80f6004208fc5350a9e13cc2658e3a821f454489540118436004200cc5372315004600c810f1c52047c0878e290f0631245fe80110a2e3594624837917f9067604a8c9c8023043c71480190022047e1728e30802338e40878e29189200643c18bfd0a2e35945fe82cb0022102471882e31c6a025464e85c31c76)) (q (ReplayFast.packedGroup 6 0x26f47d189cd1f761ce47518261138a08241ce8907129d080e05f81d3137a098413e863d04220a320e9c9bb084a250407ac0ab1e823b7a05fc0bf1372074c07a419f813246e207ac425081203b44de851904ca03d468f89cd0c6218cc0cf8ce31376272c3ba838883a7109420480bf01da26f44dc81fb2232216412886b31281069e7f38e8081eb26f42128ecf137503c607880f503a502fe10181a7017d080e05f84251286271474088cb0e7620444e640bf84ce250c4e284251d021cf47d7873b1ece02b41338203078e1d0405f80bd03f2253c2c09091139a010c31e864f1a2e0a3c2e7894d0bf204f409888ce84cf102c4dc89c5084a3a0439b80931009080e13382028817109436d8b1487cf16cc8ae43c987760fdc22a42478c721c7c0518167048d0f0e12283e6873b26f431e828c870f32ec2fc8cb686130fec122873e8513086427b427f8b0217e4425427d834e272a13bc07b108d097e5d58e6484b3047413f421786060cda10ac1b9110d065e43e818e81d7169c2dc40e1992a32440e38c8480fb03847f6807c81c301f47d180e1032e254a070c0e101d601f440081972122160445689651d061e247a889610e92256a0cbc215032e038403e880101d609da10ac197042a03840758a6c842b065c070807d042a1534400827d1ba6252446990910f1619320cbc0e104b62864070825b00fa25242a6825114563ffc533416b8f42254a070c07d0c6e278a03ec21501c2497403e40e7853e299a070c16b01c225940b580e701c229b2073c0e702d705ac03e40e781c2039c53a416b84c218f48a240e780fa085413080e70c7a450a073c07d02d609841fd840b0e763d9c0738f3b078e02ac10a8a0b070e065c08480e30a4e47343be839c81cf039c3e5416b91d603860708a6f02d6038412d896681c303842da807d04ce0e1c12c821704be26742778f3b0c9a177c83f89aa84bf05ac07083c304b3099c03e80e1070e05ac12d868104be09642ef83c51f761ce477283fb051217f42c5895e851308541308a0b09ce13bc3f581970212149c8e6425f9e7601f2070c07d061201ec79d80e1130226ac2ef828881c316d4070807d070e09842d8807b042a29f477a850f009a1bac2638197091a23f2070c07d0612239c79d8a2701c21a4c12f8a6281c3033405580e11c1a423452d4387842a479a184c16b04b646ec4af425f9d46241a12cc3c502d63eec39c8ea304b60fec2da867512fe162c1c842178f522c5a0b5c07d04c21f2a03ec64300fa28540b586db00fa18ac10b89b3127a02c412f86951ece274c7a38b0a842f1b6c10a863d0b4a085c4d587f10fe622f41ff80ad13a6265402389e3032e04240b380dd0ef60614375858109ca12bc6d683091055085e36d863d0c5602c4473825f0d2a3d9c4f189d31e8e2c1c1e0838680fb01f450d821502d618f403e8217115e25cc1e083fb081e1cec7ea8f6713a625b402387410b02153a10bc3fb0db618f446c80ab078e0f24205407d84b205ac36d863d00fa230c4d783c7015a0f24740407d82d61b6c31e8259042e278c0738a2d0d1e01f4847425982d6096405683c70db618f47dd83c98e763d9c4f18387832e042406e80bd21ca010c1a24259915a085e36d88db04b23ffc84783930f921f1c04989290e6e085c8ae8916868b1a440cdc3c90132026c60e416b82d629b40b5819b14290a2653e84e720fd066e0b58a6f02d640dc0cd425fa34a289a0cdc8e702d705ac53a816b12ca05ac50c816b0d1a251c20788eb0e723a8c10a85010512039c12f819b245228aa12fc947042a097c56c810910f203740d7843714f9097e2f8825f13c2058c44e877d06890a2610a8a2b032e2a8a0b5c68d02d6096c144897b118626bc36f8e80851305ac12d868d1f761cec3868f67051240cc7e8924d070d0a260b5825b245505ae346816b12ce286c4f487cd145905ae3468fbb0e6e1cec04984f3051205ac4a94289842a05ac0cb82890d421f7a279cfbb0e7a3ebc3a1867f0e761c3439c8ee50e6e024c1fd8641042a1b1445788bb117e16843e6858b1162065c2ef810909e51b1646c87cd2471190610a864110051156277845522551b0647b816e8d5f12bc4fa45bb858a3a72279cf950b7617f429e84f28c5718ac51346a1842a2a8a34cc5f10d820902347c3f911e91a063d4899e8ceb242c12d88b08c9b2b7c32689808cdf26cc0608b1a8c9b0304563462b942a09644b0460fa27e37e2306c32b0fe90676044819c87230f041c8460193662c6c0608b2c8bff317c2fc8c628bbb487c341423d847a27722ebcbd717c217e45ee45c3981a40c22dbc3c7015627b42054527886a10f429345b385021cea2d7ce95081d16b607e80f710f1158607e80f70385154607e843b01ee11342ce81c28a9f21dc2e7454b886a043428291cc8a4f3cb454784e109aa061a00cc4530031148e05a8f328a3703ec2d94517815a374227bc57f0c0a174a279c5450a86126427381570bfe063a15ec2db07e9059e10c90ec802b18e42d28219002a40bc26082bd0b323fe42d5862302cd0e5e1168397015e1b34268401589820052268c3fb09a1005610585b10c721c7c793882f1ff2164c2cc8015113e13ca27ac5930b5913ce0b3909a89a316bc88844cf828a1752266c2fd20b10b5e1e5868f05ad0f2644c8bc487470f2c0238ff6833b) (ReplayFast.packedGroup 6 0x1e406f42038bce142a0e7c6351f4106f600d8f98836b16cc313418b81ba331a09cc0a10cf61cf43a440119db20042075c46b150d004677d863b16120f44075882908860b240c58599002216e410c863b07a21aba008c5a5087a17bc34a8f97034a3acc26f8117027208640c685d500ee0044098804083173bec31d8b0907a203ac2d29139031618b452c8067036a084c132418b9052110c29785310b7104e609c83b0822f052426740eb81d620a4221863b07a2107408b818b037a159c0c3818f0b26166431b86f91dba1f641928236837b03ac0c58187031e017c31d85a514b21c442f7816e836b1c441f78443059218ec2d283d1084e1754340869509163e420c5c63b07a220a42d2818b037a17520c5c82908ea18ec22181171df603ac2c98605087a17bc268869507e21a84008818a822f20a4221863b05b6045c0da81090acd045e31d83d120b503ae41482c90c760f4408b80eb0406174208bc63b07a216948b0882908860b2489c88190b220a5a075c829037e045c0c280eb0c760f4420e85a508860b242ea82ff039e0dec19182df095e0cf20e7c44305fe0f442d2863b0baa3a3c2568735039e1c4208bc1c1105103ae31d82db07a220a42218117037e03aa2e8c5971031173637c856789c213540c344a980f60ce2221c0fb01ee0f44164863b08863a3c2e88819031a03745e3444381f603dc164863b07a21744221839d030e080c40c44438322174407d80f7059218ec1e88efb088644e440c84a381ba0632221c63b07a2003c02684251db2174400985a5011a110c2548567094621443f283c30f7d159e3f6885707861f12251c4a30f6e3ce43d144a38946011c3f0824517f912a644887fb0fa6128c43d444390d21f8c3de84a310c90b2631d85a507a22bec5848efb1ff612a400784430592102c2ab8567237e18b47fc906f0eda02da254c4a90c760f4476c8b090c56193c2e6859904ca1aca254c5f11f0a1694051852b0a5216e432384a90b9918ae106862a8ec70fb4018854e8807033420183fb20d6177c39b86631f761a4c53c476187da0fa4036804080b70fb41f5805b04851d763b58a348eb70fb406f475980ee005a3abc06d002d0ec609e85d480830ec41d680408eab153c06f4723878e3f9c48e471d83f63e2a388c63b21351aa676682748c8f113435444d18bde13420fbca0b03ed099e32382668df3456c0c344c7895e131a350c0fb0d4115ee1c488a4877b03f42bd844e848f082c37c4015848e0052139c29f077a09cc3918ebb0e461c4438e8fb9053e0ff474f809520511a5e34b891e8e7f2afc0608ab88e6701e4036455f8f7622b21b9c3731ff6157a020c041002d157e03d82610e6606642af818e8e6701ec130833a8e632ff460b85f918291cb66738c7101322f6a354c5b90afd1a8624386a08b570d247074035805e00d227bc6a90cee024c7dc875489bb25ac11a897c89a3137484d44b39d1612ca263c213109112d631c85aa845f122c348422d99ce30a404b8c7083a713dc5274087898e42ca02cc5df019a09541fd83bb1d02021c25a84d10e6e024c36991e51dbe08b41178059015e074a394c5eb0f851c963e789f1012a30f21f0ce7b07c11c7e3fe859903851c1679f81610c791bf62cb8e8c81c72bc43d48b00817f038c05f4197832e02fa37dd0e5017d183630680be8b87170c05f454b8a9602fa138c271017d0aa615480be8df321cc05f451b8a3602fa348c691017d17162e280be859b0b3405f46f3a38202fa378c825017d0a6e14d80be8dd7273c05f44fb89f602fa36fc731017d1b6e5c080be8da3277405f44f989f202fa285c50b017d13fe27f80be89fb13f405f4183830602fa0bfc17f017d05de0bb80be82fb05f405f4181830202fa0bcc179017d05c60b880be82eb05d405f417382e602fa0b1c163017d01de03b80be8213042405f4199833202fa0c7c18f017d143e28780be8a1b143405f45058a0a02fa086c10d017d06160c280be82c3058405f45118a2202fa13bc277017d1b3679d8a168d8b034c2f59119048243f40bd81b91d191ace31f85aa8cdb06a40e1412b9e0204aa024c66d00911a86270844e83ef16a431e81f681c7038c8d445c381c6170a00ac0e300290a260718288867b038c19e469981c644b20e6c0e303991a56071882a8a37038c28d469181c6210a166c0e305990a6e071829a8b47038c2d145ab81c616aa14bc0e3052d13ee07184fa8d03038c81c467581c6213a327c0e31eb112b607184ac8c9b038c4fd464381c61d82320c0e3221918f607190268c0b038c30242ff81c60bfa31bc0e3219517a607185e88c57038c3ac45b981c63d0a254c0e3095116ce0718f568b4f038c796454f81c63a9a2a6c0e31d55149e0718eac8a17038c742444f81c6113a00bc0e3002d14267518a008a03038c34c44f79356030459241ef823a07ba279cf2502b1131e74885a50ca911565b183f4886f142405f423d847a02fa212c5f11f09102e06e839d972602fa0c3c187017d0e262f58f84851f36dc05f428d8866448a13ec0e301f62542133c0e30c26384c1e88fb680f701ec05f42618a1602fa087c10f20250846691841b1cad082612886290b620eda0c5c18b017d01f603e80be84070cbc20e418d831a02fa0e9d1a31e1a3dd205fc8c503a63cec05f41d3840610941e380bf03a6))) (q (q (ReplayFast.packedGroup 6 0x1f41db46bd80fa1af23c8c07d1fa51e2e03e8ac48b7f01f42df41f180fa07c23c4c07d0fc51e0e03e886c8f0301f4576477580fa261a3b6c07d15e51dae03e8aee8ecb01f457c475380fa28ca3a7c07d13111d3603e89108e8b01f4544473f80fa2bf232ac07d0ca91cbe03e8af48e3f01f4487471d80fa28f2388c07d14391c1603e8a308da701f451a46b380fa28da357c07d14711ab603e88dc8d5701f44c8469580fa2632340c07d12d519d603e898a8ca701f44ab464f80fa264a323c07d1165190e03e8b008af701f457f452784c20dcc03d851ba14e141e06f80ed80fa03b224dc3d3056105960b2805887ff175c2ae8bda87330bcc02c439380fa25f410088b086133f1402c42cd9dc60162150c30121620162074cbf917fe087c5f940a380fa28ea02ec49f018901664ac80e9148e10dc02e8059014601741c98a4501ea246a02ec05d10a20a843218ac0854301f40518a4500ba21441c98f73002a2afa02cc39304aa028c52282451846016448b40a380220dcc204805d0e7e2bec520801106e610241c982a101460e645818dff0935028e1c980cd04aa004458785071235017605180e9148e0c2402e8958814703a452383930af62924051839281d303a44ac42398e3a39e2074c8df072603a411c8a450ca6283211cc39301d20c2410082390576145c5064239872603a412b8a0c81d30e4c07482cd12b208e46ff88de872f13bc02642cd92b20b34184c01114910b3607481c50726291411c81cd84aa033412285df0612308c7aa80930da60e5c76f40e98726292c0748a4511be0b347f6899701ea0732166c9590726237c52580e9148a1dd411ccf3b143d03a62f28ed71ec218d412890c10a3e073c2738011072603a445a8997032608047b182ba81d300445248393047203a450f423980221024255849a839b3cec55f41218b5206a4106871f051e08340d485a901a61d6411c81cd0242149a11cc3ff0352083411c84f5059a146a1ffc7051e39091e1e083ff048d099e2cb856104cd137e27e84de8c77042437d452d84c2140e084818e895718d4154439380fa28ba051c503148a028c4ac8257072614b452040a392da17c42d280a30c72220c28f84ab148115ee4ac8a451ee615ec525462b80fa195400245d5841633f22e8c0b1078e07ec3a2459188362ff2107c0ad041d05b606981ae8007116478b874d0e9e116c34f918f000605b2295c0d30a4d14a63a9852b0a5216e225dc07d097515fe466858109f3179427c456794de29cc1b98a568a7f03dc07d82768a5f0b6c3138ef70b65137e298867484cb01f413244d59f2e31d2268ceb303190f760dc8eea8703013471a85371c750cbe62f8cb7012a3052194c8671b7d0a561828f92850b061419781868467094411d83b6823b03e408e867483db116478c41138be220ca06cc199031d017620480c11ff60dcc51f404d809a38dc0898dd903da326c04b8c471c5a344471c8b970466036402e4233822637640f68c9b012e01ec62341ed809a07b471b4113809a38dc0898c9b03db3e5c716412582120632089c113188e04946c8802b012a2fec09d804d1c6e311c6b0801f029205147198e05052a1a74780832909aa3882089cd1102262fec11981251b223814014804d1c6e018c6d8817d1ac207b471982851936019c71081c902220be629f86aa850b182c71388171c5908ce0a3811317f605f46b081251b2238cc0f6c3dd1141044e688804d1c6e018c6d881251b2205f46b08149028a38cc23f84590226388403384291935044e7028d61039246440894125809a38dc0978bfb1c5a155c09281ed1936025462380dd1a2107b6248872f050a0632026c10903da3644119818f009a27bc17c8bfa83db013411981ed031d0be6119818f1c5a35848cb8f230acd08ce1c08c471ac20be47198131028e364411986ab0d3e0972119ce05009a08cc6b042f985f22fec6b088a10d3a3c041c0818d05f22fec0268a971d8e36421c0c2f917f638b40268d610ace05cc34e8db1025607b46c842f9829238cc6b08459009a040c34e812f1b2204ac3ca8db0852b09246b0423384660a52026cc9b05f23764026809917f501362978d611c5a013401280331b22460c355869f020a389c40b902b1c650136716838105f237646b084d11c66137c02643819c5a14bc17c8dd91ac215fc09b80331c66116403d8fd71c4e0414353872b231a0b2c1c0457f8a5e326c6b08d910056460c355869f020a389c19682e507033f741c044df85960b9422c918d1c4e1d3c0118b8285f314bc64d857f17f605cc6d882f90d6a1ab409784de8aff010c64d852f1ac22fec71681731b620be435a8ed30acf22847198817020a389a297cc9b188e14bc0c78149188e14bc0c7812f1ac238cc623801f1b221e448c4452f812a2fea285c2cb2149137e8c48d9089ab187c71c44d18ac638e2267cc03062a3022256cf2502b511d623a8e6b1cd214e46f4448b913e18dc7fe44759cfe37ac29b853d1bd906ae10685b90356070a164c43b0892144c164446b952605d439444438afe113a21ec0951961109e5c58bb3171214dc5c640798a9e01e400b43d19fb225521d8c16f1d1643ba1bdcc7318ee14dc63a433d8b6618ba192c251151e0eda191c18500d2063a17fc46108c63952024c01b00910b2607b80fb030d0a5e26a85b280f3) (ReplayFast.packedGroup 6 0x10c167829d03ae0ad417841ef886e09443c380b883b301ec0ec41af85a60bd20d3c261017105a621b80b88143289c0d3827b0142242c7b988b08143069c13d8a2707f624141dd8e810e723a8c2d28219021221e40508901037207ba050c1c504f605a40d389050432289c74087391d460fec1dd810910f20c7c18c80b90326169439e8faf0e8619fc3db87b90f6a0c340d78741202a15cc2be858d0bf209fc14a85470a860aa400b849d0a3e0a8c169809f014201fc028807505aa19c448185210e8d0c6613d8639120a289c0cc902f09820f540848581055215ac1f082611c3109ee5138723034f09ec4868a27034e2b6a13dc437144e09ec46d41d98e8240542c0829d0db5069e1dd81a683570f5405c416982d228940fd8a2707ee06ac3f38257116106ae0fc8a2707760fdc0fd81fd1d021ce475185ad017200544854169944e05a40d583bb140a261451383f7086e076405c41ab838a25fc56d87b109762b620b4c81f144a289c1fd81d91e6246bc46d819104a202e451388cb02d2152c25a4169838a05a2078c2bf05dd032e08484c7043213040a7811b0eb206140c784db035613ea064c1990171002e5138257032607ec13a86e30126247c04286c701e21b9c7b386e50dc2145c49880cb01920f8c1ed80c3038a3efc35483c1008a0254005835b00f60dbc1328c4a80170c7418c845d0526002a1adc011159509ee05c81930a3208e2138c2bf00b108f602c91fb05e107be85082a9098a174a0cfc2bf06b502e6357819f017229ca0cfc96304f629ac7b988e9033e07bc538419f92c602ac13d8a6b078e113479d8a1704e2067c11e41ef92c609ec226825703de285a226c9630a3a09ec535896311d2308c514427b8d5e004420480b904f62cbc05c89630182159a0f7cfc103dd09c612b85d0835711340d5406380c609c2280c5ff189112ce11a84b2899b12643ed448b81f6122a261c0d10e6512fe606850087ab130483c42ff88b20bfa1bfc5a90f450b2e165837e85ef0b2c1ea42b185960ac2156c2cb0559016617b805885df0bbc02c42f185e201621b1c36300b10dae1b5805885c70b8c02c42e585ca016216ec2dd00b112f62618058896312fc02c43d389620162155c2ab00b10d0e25e805885d30ba402c42e785ce0162176c2ed00b10b86170805885d70bac02c42c385860162160c2c100b10aa61e9805884f709ec79d88e90022258c50b86430552145c42a90f10eb90aa60088a7084f723a40088a2912c637fc538423d923a0f1c05681fb1fe102e605c86ae81c701ec288827b1d1e429430940b98552258c318863514d623a4055823d09f2133407680e30c6a02e211ec2a90c1218d4474863112c603b411e84cd068602e605c9118899b03d45354343815629ac071cac915c60fe4071423d8b0223a4535807b047a288c14e83e101ea2b5a154cf2b0b0216542cd8597068629ac26682a912c6030452944cd839e13f415485e512c6228c58e829b0b6618dc4748b231d9202ac26643438bca0aa44b18a710d1e0f1420787390e763a8c3868ad5142e430428f83430c6e03f407b8895041621e21a1c34314b90a6e14d8fa08ffb04a435a47fb8a6a1952366c7730a8916462c88286898b131402c437586ea0162319c581154913460d284d086df0dbc02c40e3878a103c39b80931dbe28a205cc63314d618c403d80e3078e02e4347840f0e763d9c79a86cc817318cc53583c700f618cc53586310d1e038c20787370e76024c7b387fb01721a0c4b140b9840202e45718edf13691fee05d85b7040226d23facc4f11e232923f9cc9f189602545ff47ed8fe602546518c7d190632843f68f5e8fe730bc61a8c4d11421fb688381ec8f9f1f3c67647eb8cca34123e7cbdf013630aa0eed2231e12166c84041db83ba076a321ca1711d207ec0ff864285e70bcc02c87cf17dd1f163e28bd88fcb0cac91147e3865a3c223dece69182a0b4c72c423398a22f0c62a81f385e61ef20f7c20d04c6282c2d88235073606a479f865509c208340f781f304650da61b480588d2f2f3c20d8bcc8b2316445fc426d8112125482b86970e3609b433f887e8b9b26b444b83408b7332f45e8809918c9168e5f090f319dd15ae2e6856a888716e42d184428007339c6968d2919b2000c66044ad895a041229ccd2b1a5a14e467347df81a6090a225c44b1c9d1f6e17989bf00b118b652c82650c59020e04180588fa72f3c65482d319691f3e6ee82d31bc11f365fc8c99012a311217ac2f500b11e162f880d30f090dc61b880588e271c4c02c47cb831e11b43d547c98c6e0d820e0c5d30b3207043d5447f88fe44123e3d0810ca90b6617982d900b11f166378095184d1efe79081048f7b0b4c02c47bb80022e841108b948f57063c93581848097012c02c421581be034410a80168a5322142b042cda37e147c29482cc8f53042444447a3841a47fa15fc2bf00b11e8613282968f1f2f5402c43cf879e01623c3c1cf09ce2a942c086350f0e09d42cf86e9108a1e3a3cecf8700b107367fa81cc896f20d40484297839e2a942368635096e0a5c7ef42338b720a2203ec07d04650c9603e83248ebb01f43ae40eb80fa03aa26ec07d09b91e5e03e8fe2810f01f404340e380fa038a104c07d0411005603e801487bf01f41ef479580fa24ba13cc07d04f10f5e03e83d6876f)) (q (ReplayFast.packedGroup 6 0x466084805f02e20464106813703e508360c38331030907ce05c805f0212046418681710932330466c8191029204c45ed8ccd003610a4124869d0d4a04ac339808f013a19fc36641198212017c0f9818702e233048ab8bdb003634ac22f8e750d3a116c7808cd91a1a051c0988cff199a0464095870683e705c423481f3005a12f20f9c17122ae2f6c234805f0212330466c8d0d03e6060461480530262111c666869d0d4610e422d86d91a5a08341108e1083e7017c08481f282e3017c0848171030e07ce159818482e3042402f81f3031a11bc0b88f08841b057c12684c90bee144a0b8c1f30212017c0c68d29033205c45a98277061234c432a82a90b4a08b412586191e261b4402f8d0d0016083407e854e8497017c66c8d0d1a3612fc110800a845b0b0c018805883e706640c08d2b017234a429b8d2d1c22017c66c8d0d03ab094411081c993c2002a0b8c109198211640b8819580f60ab20b8c05f0212330466c818d185211bc016830d018904de2b28d30822334a45ed81f31a41017e02f8c29022204dc660817102ea339c11686b10df6087412e86a30db20654694853b1a5a087468686591c210656686814b1e0633fa0b8c111026e330402f8c291a56402c088813700be063c0b88bdb185202546388d2b0d3a3c0488c81d51a5a14dc6948131232e33320bbcf0122f105c6088813700be063c6958cc118520524097900b1a52333434e8f0102e245ec6384171822234ac09b805f031e05246948d310a6e34b46608c2920161a8c36c8d0d03aa087412685f91a5e055430f83dc826f017c0b8817919ce1ac469581431041044602f8111045a05c402f8111045a05d46988d2b017230a4660801f1a1a155469684cb026e34bc1c1830d1d52192a09bc45f0bf246840d14111817204440cc8ce68223019402f819101f60a8a02fc11102e6339c0bd8d2b02ee3304686805f04b209bc10e8cff1d0e1a8c36c824d0bf206fc697405f80be05cc6738177198205ec695845f022227bc5ed819522ed044603d817319ce05ec69581771982117c02f8d0d0a72075410e8e1104d627bc5ed91770d461b6438284ef0495017e0b9805f18e2339c396817702f633046958e870d3a1a7c78086bb026e3334015918922f604446968d29029633fc0e381c919ee1e7c68d41379a1a04cc09b8cff1042197215ac02b08fd0a8e11686b1005e005a140c4bd017109660058d0d198234ac122845f1d0e1a9c3af84f109921be210ac3cf083d083666c822319ed07661cd800a833b07541ac40cb9a7e17e46a240bd9e4a46aa05ac68b0476002a050c5a915d2148a005c81f001602f403d80b511b603b40aa80a109ea032c5138e790e76084c2d48079042a0674390811b02ca174c30f82810fae0a743488a22833b084c2d485cf208a059c0dc8593093609643208691217902f605e8a208197236c05a8a271cf21cec7b38fd5078e002c24c84c5008e3dba063c2130b520f541d591ff002902f605a8711017a289c05080c70016131415482130ede165c41e80b90b02236c1e3912b0e7a3ebc39b8093145a289480983c90a3e0f942ec832507a1031e106800a8143028450440bd8016031c7b3873b22ba02f2063c8db0e220f2c05a8a270196031c05c8193021e011c09c80730f820c34152819d093e07640768bdb025e04ec6668f99198107660768ce6818f002c05e8199033a1264050800b0432412485080c68197028400581d9017206643228a8310c6032a0ecc0b50e22064c46d83cb144e44ac39e8faf03b2150c151829f15b6147c84e800a85470f9c46d41d991b6289c0c9804702720c541f3419d801602f446d8047079644ac39d8fd51edd031e0658a7a817b004451340a1816a028438840b58022002e46d8711018e02d40508409017a002c05c40bd91b61c4405a80a1018e02f40f8837315f60b3c0ce8ac2816b02d450440c7816a25a438880a1018e02d43f087a11309031e15180bd93061c4405a8a81017a1c4446d80b5150207ec0508afb15a6415c16740bd81720284204800b11b502d651580b5017a10244aa80c1144102f64aa88db0e22289c10080b511b617741fc8a20816b02f45138373017212ac05a8a2c817b02f451587111ee60ad205ec0c706321cec3868f6700f601fc20488db01da1c4405e8043012a19246168c290f2e13e40ec8581119a2b6205ec71111b60f1c05d80bd040202ac4c140c7881203b418c807b0e763d9c386873701261c4446d80df018e21ac4c1857f13090c6673c88da859f18fc1ba879c83bb0774177427f86de1e7205ac711016a09fa151c8db07260a8a13fc2b5130502d63888535016a041c13f8193059d09fe46d85f7144e195413f86ea859f236c05588610612011c27b8ad306ca2f6c03d80350ea90ad646d820105473e3c4bf40b581da236c38880b50e0628aa05ac3cf06de037406b80b5056a0cd41f4902d054616c431e83b8854740b41618016816b0aac05a82b505460eb416085a7052a005a15ac5f711b6216c2a8886103f23e3a151c7110326005c182833705460fd42ec84e7145641fc51242a3860a0cdc1c582a30122130c0ba8b86854718dc1ac40b58b62003c05a82c307720e2c1f483370d22012c1e9805884ff031c1f9820915cd083615484b1041a3fe213dc301033d075e2c583850b423a0c81d83bf0efe) (ReplayFast.packedGroup 6 0x1f8c0c680d9036610fc2bc857703be02640b780d11e12224c31741df88e61f8c0ca41b382121f9423987e3031a00b417182e503be03ec2d981b302de034428341b3940642cc0d9848b02a5077e23987e3032a026623987e30212026430e802d05c60b7417282e104ca061c0c5c1df077207ac0a9418787da141a04cc1090fca063407d8473005a0b8c16e82e5032a1394249806505b60b7a02dc0990fca00b417182e505c2042402d8187210202e410f800b04ca22043e3862b1ab2062c1118d4a843f02e410e85f10fbe062c3e3861f0b6a087c0768cc2843f114c29b8d811aae358c2fc85750eed062e6bf85370a7a360c6a98f97043d061e02d80990fca00b417182e505c204240c38a030315087e0b9832a8317002c0c583b711021f1c315821f1ab1062e05c8d6d1aba35a45f28d550f8e14dc29e82230b6a16946b58d4d1a8e174c7cb8173025a1fb20c3c7e52101016e22c8037830e00b417182dd05ca0b84084818b01220d2c11d87e300ee05cc21a808b007200dc0a9838700b6082c132405b81a6016c310423b805a02441b187e5021206340328f09086a05bc0cac0ed2231062e04c87e5005a0b8c16e82e505c2062c1be832d032a109c11d83d5043a0e4a213d0770f8d0e4e07d82650a460a262a78506831702640c387e5005a0b74172810903160a243f1807702e610ec1c382650a46005a1c3c0ed01690a26005836305c60b7417282e1031a13941b08f0905120f543e3861b06a90a263c882650c3e1ebc16d888f03be22a20c5c099030e1f9401682e505c2042410e80d30316063407d816304761f1c2d28288847700141908f210205062e01682dd02e6090c3d7823a830f02643f2802d05c60b7417281090c1a061c0c7837d0fc601dc21a816f01a63a3405c80dd03160d2c1a8808b084e11d401b8392831702e44ea8a030c3e13a204cc7e5005a0b8c172810906d60364048843508a211cc1c38099086615a40c5832a8867063c06e85b8813310cc04c85570ad2040c35380ed0e5600646a14433813215a419780dd1a7d026629a818f01ba27542d185530d721a9c39584a508fa02621c3c387031e1be406e821d01aa168c2dc86b90d461b6412685f91a650e1e29a85570ad235f471a8e6d1cd2304c76a8e6a81b31f9408487e301b10cae6408be9012a30ca190c7310a0202541c341c38de22f8c04a8c7a813331dc5ef809919d906667238e4b0a6e39220cac10900f60cac0c6402d83860c840cc8109032a00b4282818e833306640e14321838604240cc860c857b0fcc06986bc8387070c152832b057a03b436842db967a2cdc04a8b44857b042403d818d056210d40f2c16f01da0a3a0e1c1c308de0cac01641c38a1604240ca818d03860a3c88c816f086a0ac20e1c41b021206540c681c301a6058c2f882b1055a10cc190837306ca14cc15e41c38836184c20b818d055a0dcc1b284b70172124c00682b1086611a414684771ce60b6c7628467041616c491b81c303ca41ba233c38104ca0edc65284670435124e07d8e8b096605bc13284350d31119e2fc8e4882e30f4c0b8445f8a6e344a12fc25f0171117610d8c7318ee199463a43ff87fe17e404c8c74889b153c3ab42df84ca0b7c291801720ce169c762443786d602e220fc63f0171098e131800a87ef4724005432986520e621f3c24523550f96295800a87c30dd405c43d587aa00121eec07b0a2505860b0800a87ab1fd410f8c93188202545fa43d181d21f343f9822106d90f2610c84c502a50efe3fc8654833b13940ce43938caa0aa430a43859b7a19446a5438388b20312115c0fd01f63034005822b0706088410f8daa870703f407d8c0d0016183c11542f78c0a0f4c17b90d686ef385c70a85371c350d6e01b808a86b30ac41e74331995e32ac29b8cac85830b041e982f4863f154c1a882ca863305cc0be827685f33bb400542a3a362110a145cafb017109f620e8493079d09be0c9875284d7452401842598ea60914530424f80161f345f98b3504460fd42728bec8497011c124c6ad048a23b2116c0d70429083664f8d671b6a10a46ca41f3840203aa0bbc2b102e30b0402c415188c624cc7cc869d02ee399a09bc21d0df50456084818481370424324818500ca3b44324818500be054414587cf0136332465e81370229026e324818500be054414587cf022a026c60f8c21026f0be48cb4115821204543248109152e061208acbd31782017c324818502a22f4414587cf0902097434e8f01022a009413e412b86fa017a088c3ab076a0bba065cd1708ca119c065405f9a62000e02f8cd91a1a07540018ce702221c1a08cd1ff002d04460848cc10232348402f81050d3a33640958ccd026204bc08840038212330408c8d2100be041434e845b026e33646868191030e06140b881f30b6a01ec10681d51a363844696800302560ddc8d5877d199a33dc10e8c0683e7042466081191a42041435186d9026e02e40f98d290a7634b402f8cd91a1a3c44708420d8212330408c8d2108c6008c1068d0c83e705c4084805f032206140c381371982046469084630046343403d81f3041b17dc12741f388ca19546e4914d042905c609b8193017104de0848cc10232348402f8cd90a6a06640c381050d3a1c2409b8d291a62152469684d308fa149209bc10900be06640c385591a61)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c6f840f99c8238a41108dbc8143005c002c39d000a05142b0858110621d04416400581ee03ec29f839d01fa016c016830d014200141c2842500163de411186511bf5028607b80f907921e5a02dc0ed00b5026e59e8b45012e2e3a02dc05b008600b40dd82cb06020ce427f850f0a22139c05c86eb22320a3c7d9800f058e00bc01983610a3e026c32a85b30c3e14c410c81f70ec60ec41db85c9021249540c885430ee219f465f8d19013e335c3058cca8137016c7d9802f1f02016c0dd82cb060200b419c80b9061a05fc0ba814900f334e46638cdd00ba30b202dc02d03760b2c180833909ce03b403c805b0386192202dc1bb00f203b488c86eb051e055401682cb06020ce41a8809b02ea0824045803900b501e607686eb07da0a3c0aa9119005a06ec16583010672144432a8079063e0d3c1df863b02fe0994045811b042602842e4815280f306ec01682cb06020ce4288865501da44640aa81c70f8a0efc1a683b70a46084c2948078838f00b40dd82cb06020ce4076864902ea144432a91190c3e0b5484b844d076a0dfc13241bb805a09840d9c0ed144506b66ef8bf105a637a20ccc2550d59016e15e805a832b034c191418b867608bc178416382c6002a092c28d088a121c35081a50249061e1f4833482db0bdc2274051890e185c311822b0b4d0116022807b061a00b40b6807f0b12157c023818717ce2f0c00f8051244a01d20c3c0451f660034016807b02da01fc2c481870abe02e409f8109056211bc239818d066e05bc1f48af708321714018859f0316004444b418b808e128482081f30ccd061e05c81718082157c584889704fa1f740a48de682db02e4022807b005a0ac42378469096e0cc201dc5891efe0eb401d82c50116113c2f68294827f01ec27f821681d700c47d9404580f602e4186802d06120a8404880450e4a03ac6468caf0d2e14ec1738caa81d700b40488725021201045f78c3d1a9e0b9c028801f027e3782020c26f0326010203ecb871686025c59d4045805a0a84048810900fa011413b80eb00221544105842504c903ae084807b008a0634193802d0542024403e827f079e03ac0b88691071608b433040eb80961132022c07b005a03ec0ba8337060a0114070c04b002d011603d802d0542024403e8175066e13941188303060a429c78780fb05560f3c00b802d02e2024416180590a460a8c0988147008a2f345f98bf717d6157c44b8201038e03aa022c091005a04241bc80d50902011463f80e1050632b2022c55f012a011461884b918ad01f615583cf00f600b403e80fb02ea0cdc78790a709ca0c0c11f85c3009606b40b8844e80fb0aac1e7807b005a04240c6832702da0514097804b089a03f4505807d041905b60b883d102d7002c606854d0f8504b6076805e81b30de41b680d501af0e3402a8053183503566428095186d02fe2b7825e80b7313c7258c011b2e10e46dc40418112194a01ecfdf0bca06d41c486bc806f00f40f480b6805b00b400c837501720da417182e5006e106c04887e500822eec16d8bb50fc614dc1468bbc8083010401682e305ba0b94170810900b609943c8818a80b70064084802d06de0da401b80410fca1f642514041805a00641b480370122106c1ba836f05c60b94084804108de016c15987f5068a02fc1db85b11f062a9a05fc46b01a617d202dc2b305b5010602083af07d618a2020c1cf0456024405c8041051a035400580bf194a016c10d809904f10356069870a817f08241db85a70922082c0a94063890a3272020c1991d2248dc1db40378fca00dc016801906d20dd41718109008202fc14680630fc6063205fc0b904f20352020c041017100de016801906de488c016801906ea02e41b482e3021200dc020c4e9031e0a343f14037805a0b8400c842106ea0da41b782e305ca00dc1d783eb07da037c3f18ea9203e10ec146835500810266122839680830a3c05c80910132010406a812d0436225c27781ba806f00b400c837505c2108405c836906de0b8c16e8109053a026405f80d50abe00dc20480d70182004453f40d781ae073c10d40d792ba0bf412284ef0802002c18b870f00220e6c7b3816b112d0356048837a817f1084147881d088a16ac30f80630c36185c0c683b907ea02fc0b680b48133024405c805b06f631b430f806318de0754633405b92b6022452640379a1e117c026401981321f9484080ed006e035c3f1807b01321f9401682e305ca0b84084805b0bae035469b8d3d198a228434e86a708b61cac00c8d410aa643fc30d87c718f2168c2da85d31f4e05cc09681ed1b11035601682e105ca0b8c3f2809901ae1f8c076803700b6036405c836b0ad2024406a85f907fe33aa06cc02d05c21f9404c80d70fc603b406c803680b703b402d836b0aa6024422e40d98a6a016e3e385a506a900de06b87e308a210d403b80990fca00b416e82e1021200dc69f8cc716b6351468b81030bf21a8c36c824d043a05bc66e82211a3e079c132403781ae1f8c2288099005a0b8c084805b006e35f206bc0d7032a04243f2843503ca063206bcf09005a1f9404c80d905c60b94170836309f2024421380050642086c0768c7a813311cc3f18099030e06ca04cc1090fca11cc3f1818d02c6026427184e1064a00b41728ea906c6141c04880d70f8906ce08487e508e6) (ReplayFast.packedGroup 6 0x186c30f86170f763eac2a88074824b014418c80b30ff60f3c03d8005024a011481682f10586154400b408f84ca01d6574854e80a3002c00281091af60c3403d813f18b6007c12e86a50ce6023c03a8dc5009e0312017c051024e00bc002827f00f602343e8402f824e0144002807b073a1f440178288824f0144002807b18b6379c002849680a301ec08a807b073a0c7c23280b3001600140bc813b066a049c02281a100a20b02093c14d063e02cc00583190ff6171c03d800506a61c940028126829b001403d813b22ca0cd209dc1eb001502e620c85c90ff502ce00580b9000a02cc084807b031a07ac19b40b980f602e2005c00b01b3001416a40a1890e001403d813f00b60494180827d0441002e03d81d1001605d4084814d0476016c002813b0462028403c8067026205b419a830101b105b623284ff064e05b421f821e82db13fc302413b847613fc0028807027618142b080ed0b8e142c13f400b83a204240a6839d09fe1194257800a829b08ec02d81d1000a0c8419a8807060205340ba8131014201e403380d9800a052409280d9007d05360028321100e08c419a8301030e08ec0e884ff08ca0c94175843f091212340a680eb075605b420c80e31bcd0c96191819301460c6438e8005205a1b4c00b91bb0586012c35982f108321f42191c005061a353c3288ddc8643074427f846506320c9c158855100b60f4c10f41d18632001419d8503021206340a4868903a2024402283210f16316c21e8c0e864311a415884c4863314440e780050a220c8418c851a85df0f3c17743218a220c7e03d8502800b01ec0024317898a0c2616182f483a314d40e840b98a5a02e2181c53509a1049629a8124808b14d402242ff8a6a43fa127c53507b9087610e824e818f031c05c42a58a6a0a9202bc53500ad0b3e16780b8833b08740ce42f78a6a0df2095c53502550bae29a914c8017110c00542e78fbe002a166c2cd01710b9629a87ca838314d40e042e1843a37c216fc5350f550b7629a87c685ab149c05c4247848e002a090c12100150b4e29a862a859708741d842c98a6a0b22162c21d06490b0610e8322857b19b4005428d8a6a0a32159c53510390aae3e1800a810f002c29a8086834b14d40d242a38b8a002a143c6fd00150a16362800a85071ca4005427d884a002a104c21d041109de1c4800a84df220c05c4197843a065a00ac0150171099629a889280d308740344261901a002a12fc7d90015096610e83b68493087435e4243843a1e4211bc2370015090676e800a847f14d43be423b8da2002a11aca59001508c67c2800a845f3a34005422d9526002a110c94b0015087e326800a842f3034005421181721bfc00541f78b7e002a0f9c53513b107b629a8dc883d7087427241e98a6a49420f2c5352461077e7b0800a83ab446400541cb9e76002a0e3c9f3001506ee81180b8836708d400541a9843a3c120b7c5351ff904ee2f9800a826b17ac005411f8be2002a08bc639017104362b180b881ff157405c40f98aa602e2069c4c10171031610e816e8167156c05c40a18482002a03cc2430015016e069800a804306a4005400f843a0992004c1430292063a002c02d000a0dbc004800f004201e427f830309510086002836f06ca0024046804300b60dcc05c802d061a1144287810d051a288c0c78145083605240978fb308f20e04012858106ee02842af821b004239bc6c18da31cb639ac2fd89e703961dec32f4021804214dc6bf8c5f01663682010c2111afa31746cf80211f31028665b8cb50a6e32e2007c00f1f6501e6002836f00120dcc05c80a1023e04ec0a480c5082e03e41868078818b00141b78009023e052409d80a100b600b418680ff02ea16cc08b80eb071600042ce8b65167a0bfc06240ff801200141b7802d09520fa407f411f814200141b78009011a026c07f8009000a0dbc7d9800d082e4464084819681ff16cc07540e3832609bc356878d0ca502860048005083610542d987630dd502360178fb28013002402dc005005a038c288841b1445002608480a1000a0d94046809106de0c34195832f1d0e1a9433980090abe011c5e2801f2099002601680a1000a0d94084808d0122016c0c790bd1f52063425483e90d820874195832f1d0e1a8c36c824d064206e40df836f183a1f4c00f813100110286002836502120234048836f005a0c34195834500b6066c0ba80a10016018c60e8ca9023e322a050c08d000a0d9404882db0f0902360028365005a106c20a86eb14460a3c1f6850f09fe0284046914902690286002841b2232002c0168a2309ce04241b980b906ca0dbc3248287032205d4031830d04b209241e580470e022f2c5e4805d177d018e2af821b008e091412c84830ca500260028365012204241b7830d06560cbc7a6869d0d4a3c0435f86730012157c023904d1789002664b8c1d190e324c004807480b7018c2c84005821203b407f818d09fe143c002805b0dd6028417585b30ec5028602d8363014202445e88c65012a307a07fc0ed01f300b40dd40a1805a03b45119119051e37c407f8285014203b488c800b005a288c27f850f02aa1bac0d9800500b60d8c1b8830d0ca203e43cb85b3077e0aa4268876305810286076828f2232016c1b1809104ca028416181c38096148a0d9c02d0a2206ca0ddca232232)) (q (ReplayFast.packedGroup 6 0x10dc03480610cad01a601d80ed00be10dc08680ff01f200ec076809100c231d463c8c6d18e631dc2fc866480c309e4022c1690089017668187eb1a0101160308079008a01740348aac80bb001403d804500c2031c02083c70d1e103c39b8093007603b44db805f01563b7c02e407b80f20114030803b1556031c5964079808a01e401d8a6e80f301e402080ad03f60ae415481aa80f301140308a74808b0184034807d008a1c8c0204045808a01a60d582a90432034c0344045808a018450c4045808a01e4030807b00fb00ec536407b80f20104030891d0e723a8c533824701ea259203cc03b01da045c68b406180f2010403e806100f6011c14080c90f510186002804104020f3401d80ed0cde1a3c030840f0bba011c39b89a31f72170402f839f086e26a410d900c80fb0104100807d000a010401d866f0d1e3da42ee897a80fb001402082010b6a00ec7c780ed03a6041c391897280f300140208043040201e42da803b0c0201ee0208201000a16d4020803b00f23e3c0e94079800a0104347806080eb0eb459b8ba5035e2ed200cc2a900960b0c18b801900b101a606481090025018e0028a5680bb00ec0b481f680a300141fd83f90e5d010635688ad000a0144020811f04fa05a447088ed1ee623ac13782cd11c5014601d88e6808305a401d88e70d5a00fc476803b01da017c3a4802d0e723b942ef82450d922d3468588ad061e100a01fc00511c100ee01d803f083e0a2c048855f196100fe01f8041011200ec167841f008e303c0468cb08083001401d81bb00821dd44d08169059e107c4d180471c62293c12287a7042225ba020c00500760b3c20f82ad1362257a01fc00500760a2c01f899b059e107c4d282ad136100fe01d81bb0516297c002828b081215c201dc28b081200fc020803b11720304008892c807700fc01d83e10516011c0288169083e00444d489a700ba06cc1d089a480bb0a2c01f80510022269c0b489a907c2011c4b887a713490146008803f08120104060828b14bd0106002803f0516293201fc00500760f8401f8041116e011c0b4841f0022268c4d08a4f07421e9c0d9896e808300fc1f08011008223040b488c304e622ea020c011007e00ec1f0828b008e010410085cc808301041f08047007e0a2c2ea805102d226bc10d834080a3010401d8045848a072a020c3e1002200fc0b4804112f225ec139897280830f84023803b007e07ec05682d7053e257a01fc3e1056e00ec2048089007e1c54060826d0e361a6c0728eb10022084447d403f800a2384002801107c2101452a403b800a0f84145803b0eea1e0438f840500221db201dc28b081200ec3a780c100221d9201dc3e100761254329403b800a0f84204803b0f1a00441ef403b8e2e3f541f082b70c8e0e8c33a403583720b9a009c157029e00cc7d9400b8d2a00143b580c10af5001606c803500f6002c002801301220144022833b00ba05d401d8caf191a14ec655403b800a01ec01a8051008a0cec02e817502120cd457b8013012200fc2878187027e010401d8323083209ac7d9405d80f6018c02e811480c701ec002803500a2011419a8af70026024401f833b0a1e40b40c38807027e08c400b802f083209aa02ec03500260244002807b02120144022803f025e051419a8af70676143c8168187100e04fc00582c500ba018c1218249083209ac07581110231018e002820c80bb0014007820c807701ec0058005061a02fc1b38c5b1cc204240ba8d7b07063712009c005027e00d403d85891efe1a24163850f0116004c01d403580a2018c01a805d007f01ec00580050676201c19a87db04660fc404b8095043a0bcc01f817500f100d6002800b00d200d403d833b034a123c17782b3051a13fc2d9833507e2061c03186eb00ea05c46584075883203aa034c035051a0acc00283590562107430b80e100c601ec0028305066e0a541f6885302ea01f2031c0350121017601a828d00f60424181800b000a0d640bb403580ba018c00280351f6609ea031c00500f60c0419a805d106a143c1ac8035083a022c00980d10c2e18dc1c58f1280bb14c403d883500c605d4034805d039101a6002861f084610740338a7680bb01ec41a806302ea01a4002805d01d2011c0cc88ac80d3002c00283cf04e10176002807b0212002c3f9805d06ae0f3c02c405d80f6002c002830d1c86312c6da805d1acd018e03d8109106a143c1ce86910b4e0e2c0ca8faa80a30014096400b80a2002c03d81470a050146031800b0632069c02885cb028e052c3fd8465000a01ec09f8045073a16cc8168335030e0c0457b8017037e06c405c8ae91e0e1c940c580e317dd018e00581a700a205040a3861700f60e740c281a11d8a065c0504051834e11940058051090e01ec0a3839d0342169c0a0818500d20282028c1a708ca002c18c80510892093c0a3839c80a3069c2328319000a01441f783f30bde1bac1278335008a03b2028c46509fe06d2017c11f00b609f4297400b805e052403d800500161f34048806307a61314028400b80ea002c031c00500f61a24232830105620cd2005c00b005e064403a8319000a018c048824b179901d6262807480a3014418c80b30ff60f3c03d8005054209ec344861b0c2e15440d0808e80eb014418c80b30ff60f3c002800b024a0a8413d82bf033a) (ReplayFast.packedGroup 6 0x146618810518a101167d7814e807f093c02f402f80421cfc0f88674804301e40178021007e03b2020c18f044205dc2329254807f0044020803f008a0264028806103960362030c03f079a01e408a80630e31014603c8115008a072c3438068808b011401f8079022a0f0a010c045013601e401f8051020e073449581f903aa0a3c010806100821904090409b80f200fc028872300d10146028801100f2026c12280d3007e04541e180c90402162c67e81bf1a29026e008803f01a601e40e5809b1f1e010204dc20103f602ca04cc58b01a5021e04385f7011a02640768d068133026c04c8a6c8137026404d820103c5026e00580998132069c05180990bbe026c04385f7011a100407c91330e6e1ce477285bd0bfa1ffc20080f90bee017c69f8b591f6a00b40bb906b0196349c1888247185a49bc0038cc68133026c04385f7011a026405f80f90bee1ffc8dd8d071a7e1d340b681ff05461d1205fc0a301331d2439d8f67017e026453383bb1e6a23aa04cc099017e286204cc5f7013102fe7b9809b88022594899873b0e1a1ce477283c50bee023407c8653022a043c28f809b0bfa2b542ec90c112a5026e4b283c50bee0234043865301f204540f6849901da3ed2043c5f7010e002c05191bb0da5021e20081f90136069c08a84110e861cf43768faf04ea053c128851f010d026e0768961020e0864536409781f21102041c2bf06d20bba035ccb11af637142148d9c80cb093c041405788da03a201cc457054e1cac204829308fa129c01585850e96030408b89a8802705d424c80bf005a377c0bc8d5308b237b423e817b187e007c6ed8b8f002600e46c681b70d3a1a8c35286a71e021b6437b872b2312323c0e9806506a60fdc1188def049a00ac46b81ac80570a9c2c584a6802705d46ed81791aa6126405f8b8f02f6004c032806b191e0d1402b8361074e0ecc07582be802705d46ed81791aa6126405f8b8f02f603ec170809703262bdc0e98347191e03b431e84170056038400981e103b6098204bc17902ea05ec1708b8f07ee08c41514039893205d405f8b8f012e074c01c835302460fdc0bb4097893205d405f817b191e0d1404b80570b7625da02bc0570056092a04bc17502f630fc00f834512ee05dc2fb8132805705ec0ba80971b1a00ac61f801f08fd025e04b807f02f605e40ba809b068a30fc6f6801f08fa049411886070bee3b14099c45922820502092c459093248340d186a70e5604cc3ea84a6812f00b404b819b036605d40bd807f038a0d146c680330f4a04920e2c0ed1f0106ce00f82b4833700b404b817b02ea30fa04bc07f02f605d408a809703363e0462981050d3a1a8c78086cf22f630e4248897700f204cc0e28c430ca61ffc102414185c20932088c2bf05dd038e7248067065d02c61e78369016103861f4830b03e5031e31a823f04a202e611582968107092c01682bf010502c615f81dc81170afc12540899f420a6c27380478a3e028201dc02f022a00ec128825304ae25940fe85a10cb6160410b85e5050618440b184e70a1a0cf428f81408077045411c821b11d500be01d802f008e018c10d804080c7095c02240479fda018a017c051002200bc01d8115018e011c05c808901920a5c1e681ee805f00ec08a8011005e022c34380e2805f004406381cf0c6a14340588115215e00ba063c1fb03fa031a017c4e7022a00bc28f80a10ee61bb442a8040807700ec01f4099811a06ca01dc03b01323fb408880e1039603d40234099802200ea00ac0990029001600282ff002909764648014849f0014152801480af005400280568497005400282f682570054002812a8493001415641dd800a0772123c2eb002908f6002823c847f1e1c00a423b800a47ea118c015000a0b920e0c015000a0702110c015000a0b7a10ec2dd0029086e3f7801484230b4c00a41f7802a001416441f3800a44520f6cfc90029021e0438014834b069400a410f821e00520f4c0050c0107962d7801483c7001446941d3800a0aba0e8c0050f2a00520ddc1e3002906be002825e8357482c00a41a78d0a00520d0c3a50029067615d801483332abc00a4197800a488a0cac005047e00520c9c0050e69062e00285aa830f005400281f282ef005400281ec82e30cfc00a416f9dfa00520b6c00503d20052003c015000a001a0b4c00503ca00520abc8cf0029053e8098014829b202400a414b802a00148bf4141a29e005209fd11b002904ee7a48014824f0014754412582de005208bc521002904560c980148223001454d410d89da005207fc4eb002903e6277801481d3001428a801481c7001458f40e1800a2c6a06cc00512dd034e0028a4e819300144d040c7800a249205cc0050fd102ce0028a98815b150400a40a18a860052047c4a1002902363fd8014811700144934089800a22da03ec545002901ee2a3801480f300143824061800a209a023c005134500ee0208015000a01840c98069008e00ec4d14047802a0f341008193008d01a60028a0e80c301041e6805108261cec7b3804504021a0a028c00514a1011e76b82510f0d0116002895a8083001452a403b8dba072a00ac015008a1b4a00ac015008216043a04015808a00ec00a4041808a00ec02080158f0600540054041808a01840b48051008a010402385b70ca5018601d80ed00be))) (q (q (ReplayFast.packedGroup 6 0x11c421d9207048a011434e845b00a646ac01e817b0026106c61e8de11a9e0bcc039806102c2005a030c025006611fc6c54013802637a2029c0031bda106c6f140458006011420d8ddd020a353a022cddf020a354a01ec8750005001e0058003000211bc23885f7022a001c0b4817b241233946678ced197a0914017c0bd0209001e0aa804103a90006005802f0bee03a426c84db09ae132408a804100b63bdc000815b0d6a3b4c003819717462e1c0bf810508a9001e00580030bee03a402d8ef7022a136426b802d007a24fc5c7841b020a07540038b60807b000c2fb80e900b63bdc1d781770892136c1f2818102fe075401e81b90836051415e862c808300840058115048a05341628fac807b00b400184d909ae3bdc08580df083601d2017c021001617dc07484db099205dc07c8499005e042401e811500f6016c0b587691dee00040ad86b51da601140c280df0292019c020404580421b8407c85f700de05a418d810516c1010600180df08360b6a01ec00b004204540d0402f8212008400580f9093217dc07484db005e00dc03d87690dc209142248177007a06140a4805b01be05ac0988ef700ce1d8201ec02109b6132407c85f700de05a418d8da5095a353a017c00b1c5e045400580210bee03a426d8daf0932132420080f91bae068403d817f0262056c3b48d5f1b1e1adc77280970c060a4c23185db20bd000e005802101f217dc001804d005e00dc01e8499032a132426d8dd7034201ec6d7817f02b61da46af86b50252025a01ec00b004200dc01780f9000601346eb8e2b02ea06040bf8daf188a357c02981b70d3a116c0ac815d029a134c0228798806f0454005402f8016008407c8003009a17dc01780e909b2052c031824b06c201fc043824f0552045401b8065008608642178581013e42dc0d540378042093c2628086805f008407c8003009a11942368087049e0aa483b4019805e3992001c021010e0864010800b010e03b401e8003049e0454122801900822d2c2d28061023e002c08a82450bee01a403b800702f60d6c65e82e7199e31a401b8429199101a615484c5038101060c081d4803300840058087048a00f408f80ed0082008404385a501f2000c68e8b55049e098c03084c5003202da020c0210016091407c825104d20aac02082191a05010600585f7030e08646f9403d81da00840058245010e169411a851f0482094407c85f7022a053c3b986ed008200f469f40418016045454e403d9c26052a017c00b004204546f380f91cc6060462d807300e205fc6bd81751b8a38c412284d30312057a005c00b002204b401e871d0042002c020824f098a01a40a282a9085e160435983f9005e03e42ef85fd10461e6a045c021188a0c54712404180163fb4005801100821aca034c24f098a0192020c00b002207dc076805f049e131400c806500861d6401083f9008216dc35640418042002c32786470432247439c8ea3021219d402082311402059201ac749004100be017800b00221aca017c40901da00bc01e8069032a002c01a811f081207540bd82e700be06c412782a9085d01a608f816305ce06c4017811f00b6136401e800b0b4a00d4204810b0ba601a406e805f049e1312034c40901da075201ac11f00ae058c01a403d9fda002a017c03d03aa008408f806f007a00bc1fc87490e721b8438e80f904ba2d5417d80da807f12642258398807b1024076402f850e002e01080a3001600f41e2912b0e723a8c017808b045e160456786d2805f008401e8409010e1c7401084e7014600f41e2912b0e721b842048087005e096c1fc800b03aa01bc0c1831d05f60fdc5a78b4716b60b445ab84611e3500f601080a3018200ba005c08b007a00fc0e7800a807f0264051803f005d00f604c80a3005e00fc010808b007a01bc273809900162a942c090190da500f604c80a3005e00f401fc25b081200fa01ec4e701460264047808b00d2002c01e8e7d0522147c298800f013602b40c8839d0405026e01087690a121b4a01ec08b005e179404c850d001618d455284fd09ce028c047806901360644104803d0a3e02b43b38093234a1ab204dc40b0536165431b40998d5a008404580990812026c05183c522561cdc049802f04b60a3c03482bf019a1b2c435825100fe02cc10e80b5018a138475040b5837202d2059c08b005e028c04c825b00d21b2c12885e5051e143427e82e1016a03f419e85310406096204dc08b013200bc2f282090d961ab204cc069001618d4389408b8042028c017886f0042021c38e402f8d560084017864700160fe489987391d46021c32785e500d219d456790a10b0218440458f690d01022e28682bf0f12179c101863707a6419a017c08b005e072c340402f80d2026c1b483cf01161aac04c864f0c8e07fc059816d005e0f5c5d681d68167191c35581ff00d2026c1b483cf011602640e8864f1752075c33a409b81161aac32381cb027e1a0204cc6470f12073c55286350536139c2c084dd0e26147c0ff808f02dd022e01086ab0c8e022c1e7802f033205c4319864e8117008403486ab0c8e022c55288410b020da40b8802e81171aac323864f03a2177c83f802e80f3008417e80ab247d01a6329802100d2102406080a280d3008409586530ffe028a031c24f01150186127878f0495016602c802d05e9) (ReplayFast.packedGroup 6 0x2a406782250149003601080010016045409c8a6e8013000c1718369001a0022009c74913650036000800b0042126408a84c5011a07a41fc84110e7a3ebc03d831501da349a004c00306d20bb4004800b0002008424c8115098a02340f4842d187e2f141fc8e1d03ca07b4098813d021a30e40de8c328013002c010800100de000c24c811506d20afc00484c506861e5c0f483f90822387409c873d1f5e01f409d851f07de0c1c0008839036900260fb8009000612641b482bf001a0d8475083ef098a0d0c04681b4801b00840058001000604541b4851f00fa1dc47a8874914dd00260058021000201bc001811506d201fc002809d1c3a19dc4d980931d6203940ec8aaa80070034001812d01ba0852001c00d025a0f3c15f8003047a003402540038016003409683cf057e045400180b100120bc40a483d30686050c5c3839d030a17a476280168013000c096800d047602c2001c00d00be03b41e782bf047a0084005800100be003407683cf0006230c021801301e20a744d783fd07820e3c393866b0176080400440138292050c1a18220801b000c096800d2042004c02f80150fee210455281cf09be19a200ac00b0796045410080c68027008445d88c10c6605c2006c003000d002600889b6800f00044b340038212000c0cb805f0946000c003811307de09240cf400780be000c09386110042000414e8a69202a03b4060801114e9000e005805f022a000c6ee8007001203740c240098016000408a8d4f1bae1efc0058021000204540bd8c3d06220c4c26d8d4f004603bc2318293170a375c20380cd026e0414646869d0d460f643bc80af1dbe1a4c04986630e6e089c2f085e30822373c21880c108f6163c6f2846d0779001e001805f01ba063a001c009001a06040ba8013000604bc00c4003801200340ba801b0026060490084e7002a0514001820d0486003c035861f06be0ed41638118800700040ba8003049a001c36a8dbb0856366200dc00b04a209540e4401982621f6c1948233012a300c5f98223000d005600a8bcd17da2f9c2148bea802b002c0108115080e0db406a80d7002a329c5a08c1b099a000c1898311015a03341148bb6802b0254215869d00a1004e004800d02ea06047128d5f19321f346d7812f0c16363a006c021001a38946af8c99009a020407f808b02e636bc3fe815c801b0084804805f001a35bc653808501ba314403980951cea133c34e8149025e3c0472691791b31003600680078002093436b86d51da6116c0828006801b00840058255001a004c0d481eb06ba187c36140138946017a006c021193e359c7228081020a0c5434e8c4b08b605cc8d18db48013002c010805f00ce01fc08a84070012095406680e51c7e2e7c70f888d0d260c4c18883150cc6391411481751b690026005805f00ce00247128d5f1c3e095c00682d917f204c46c78029234e0412006c00b0042017c0338e1f04ae357c712807f022a010c0a2809f1c0619e47b387ff0292041435186cf040e02ac0768f4701050026000800b00be019c12686d70daa3b4c22d8007020a38fc0048269028a3822004c105088e300a003cd6f000e30c436f81730dde3522003c02100e20c540ac8d7502ea3522001c00b000204546468c7f1932000c12681490dae231c65540038002326463f8bcd049a006c91d400180060374010800b000603e40008015022a33ac695817d02e600b46618cdb1a4a008c499869d08b646ac40d84d51a75000e0058021000200540ea8021001603e4000804d002a000c0068109031e0634003801301f6058400f8bbb1cc600b420b8e59002e009400c920304d23924071823700ce0024019818b066605446d04019804203e40a381450f7a0c22009c00b0042000c20d8419002603e45d3800d009a00540c7818d01f6058400c8df704d239140d780670666025426780170062189414c4019804203e40a38145007e3972009c00b00420054084818d01f6058400b82490476012c1618058801b008400180f918ae106c62f40078042000c07c8d7f083635d2000c021001617dc0bb80030002147c0a581a508de1194008800d000e0da408a814f03321dc44b288eb0202083c0dd81cb1431001e0018011001a001c088400d8042000c204895f0182299a003c0210016000c008829f033238947298965048a187c0e58a8d1c7d0006000846d000611bc232847108a210ec003801302ea0604006841b003200ac6c18d711a963614269847d052603cc01c86b502ce1d1c2c1858714cd00ae0108451005e1a7435286a708b61bdc39580391b9637346de847d004600ac0b3808f01cd00e60058021007209146248e3b00e2463a01cc021235605640388c60805f06dc0828c528033002c010811518ba35f40d08dc700e213cc8b8400d801600840018115003210640068e5f1c9a35cc6df81a1005d0036010800b022a03e40068d5f1ade35dc6a486df1af2091414984d308fa03cc8d580730d6a0a8c3a886f50e8e00ac2c388e512be284c12b80c2801b008400185f701de011401e800d009e03447d980f10206024434e86a50d4e01b422d86f707de01040ac8dc11b8636ec0118038808b002c16c8399065208cc6058245017a45c201ec12f0016040c00b869d004a3c0422d91791b36363c1f38d868027002c0108003000e0454000846508de)) (q (ReplayFast.packedGroup 5 0x24000800d01da04b4031824f1fda002a006c1cb0001002e003828f005a16c473c873d1f5e1ce475183c7003a00dc01f800b008207e400d87f7021226b400b88790e42012c08d852302a6055c03f82e90f66079c0128b508017001c14785b104a22594165801b0416334a000c007000a002473c87430dda03b47f68001003600f41288259050a0012000c00500022862004c00500121e4c536802b12c100260028fed14da001c0028009025a018c1288037003600f401586e90fe23ebc044861f0016139c03d849920ce080a005c005000e00dc004802b0fe2006c128803d0dd23ebc044861f025a1b9c386824f01da17943088581072a1264105804280130014128800900163fb4554400b84a2002401589748013001c01b8019002a1b9c374870d1ece3ebc0058e8314da20c4004400b800e00142c08feb0d1a00ca001c0050006016c13b822d0536143427e83490a62087a003c0071159002600280370015001e00380ed0011002e318808880130014004800b000200340e588d8801b0014004800b0002017c003824f00c60a3c01a8737012600c403f87ad11b2070c00b400b9fda0012004c005000e3fb40f14007881200ac00888ea800b001c00284090056004400640058012001412780030026001400e840d0e6e3ee40178006800b00142048011001a00ac0034005800a092c0964001800200ec005404380020172020cf8d001500fe07a800a807b067400540399e96002a019cf35001500c6072800a804307c4010402f892a0082015c0c1004100a68e1800a804f3e6c0054025862a0082011c31d0041007e1fe8020803b0fe4010401b8402002a00cc1fb0015005613a800a80270004530400d800229d2004c00114dd001600a800306d203b43ad800300120da400c8065002a0afc15491e323e2084c3b7800501ee03ec22480570319001600580210002002400c85a500060da40328015057e03b415491e323e2084c3b780a702aa2bdc0068005022a1d8c0e384f50b321f2403f809f0cee19ec049873d1dbe004a00cc00b0042000400182bf06d2002400a800d000a00b408a808d03d21d243a1873d0cfe3ebc04f807f01da008457b8d2706c20c540234005808602540328059011a0ea4076815518f60014313400d800600540048369001a010c032808d01da30b2006c00306d2003200ac00900060da4037801500320234032804300190066005811501da33c200ac00300de00241b4817d02e6002c0008021005a0454076800d00860194108808d03d21bc46938d3916ba2d646638cdd07f21d2470e810d0526007418788a10e6e1d0c01380550d3a012422d856d1f3e) (ReplayFast.packedGroup 3 0x28001000e0024001800d03f2006c00c800b03be25e2006c005001209dc0088251006e00543748faf0002004c0024003800200140038021001209dc09a801104a20be4006822d09ce143427e800f0032077c00185b300f22a7a007c007015600dc00a80270dc61b9476683db07c6024c370891f012a008a004c005000218d4008800f000200140038017002200dc7f08243039e082c37985e50c4e139c27e85810a3e047405081f50ece1da43b880a701263a8c0808029007200244d64017800200140dc8aa4802718d40444011800a000405c800d800218d4002400b800a099c0004009800e007c1c84001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28987 : (runProg 6 (evenMask 217) (s28987,get4 s28987 0) p28987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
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
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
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
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h40 h64 h74 h78 h79 h84 h87 h90 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u78 (R u74 Z491 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4316 u22 22) u23 23) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1432,(R Z5500 u22 22),Z1432,Z1432⟩,⟨(R u45 Z2337 45),(R Z6862 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3181 u64 64),(R Z7733 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4628 u106 106),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1661,Z5660,Z1661,Z1661⟩,⟨(R u49 Z2588 49),(R Z7081 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3410⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z5004 u76 76),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u109 Z1918 109),Z5783,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2771,(R Z7357 u16 16),Z2771,Z2771⟩,Z3654⟩,⟨⟨Z1137,(R Z5263 u79 79),Z1137,Z1137⟩,⟨(R Z2101 u72 72),Z6462,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2946,Z7486,Z2946,Z2946⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4380 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1468,(R (R Z5534 u23 23) u87 87),Z1468,Z1468⟩,⟨(R (R Z2484 u110 110) u111 111),(R Z6918 u16 16),(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,⟨(R u127 Z3250 127),(R Z7772 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4704,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1744,Z5691,Z1744,Z1744⟩,⟨Z2645,Z7147,Z2645,Z2645⟩,Z3491⟩,⟨⟨Z982,(R Z5031 u76 76),Z982,Z982⟩,⟨Z1970,(R Z5841 u106 106),Z1970,Z1970⟩,⟨Z2790,(R (R Z7377 u16 16) u40 40),Z2790,Z2790⟩,Z3710⟩,⟨⟨(R Z1275 u26 26),(R Z5289 u79 79),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2224 43),(R Z6606 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),(R Z7563 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z3962⟩⟩,⟨⟨⟨Z139,Z4474,Z139,Z139⟩,⟨(R Z1516 u94 94),(R (R Z5552 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2513 113),(R Z6991 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u127 Z3299 127),(R Z7802 u64 64),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z589 u10 10),(R (R Z4934 u76 76) u79 79),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R u107 Z1818 107),Z5723,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u84 Z2672 84),(R (R Z7301 u16 16) u40 40),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3555⟩,⟨⟨(R u84 Z1030 84),(R (R (R (R Z5208 u22 22) u23 23) u79 79) u87 87),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z2018 u40 40),(R Z6145 u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R Z2863 u40 40),(R Z7395 u16 16),(R Z2863 u40 40),(R Z2863 u40 40)⟩,Z3763⟩,⟨⟨(R u90 (R u74 Z1353 74) 90),(R (R (R Z5423 u22 22) u23 23) u87 87),(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,⟨(R u43 Z2246 43),(R Z6715 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3076,(R Z7620 u40 40),Z3076,Z3076⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4542,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u127 Z1605 127),(R (R Z5570 u23 23) u87 87),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2531 49),(R Z7035 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,(R (R Z7836 u40 40) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4971 u23 23) u76 76) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1874,Z5745,Z1874,Z1874⟩,⟨(R u113 Z2720 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3613⟩,⟨⟨Z1076,(R (R (R Z5230 u23 23) u79 79) u87 87),Z1076,Z1076⟩,⟨(R Z2048 u111 111),Z6302,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2882,(R Z7457 u94 94),Z2882,Z2882⟩,Z3818⟩,⟨⟨Z1393,(R Z5459 u22 22),Z1393,Z1393⟩,⟨(R u45 Z2309 45),(R Z6777 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3124 45),(R Z7673 u40 40),(R u45 Z3124 45),(R u45 Z3124 45)⟩,(R Z4210 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4338 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1440 90),(R (R Z5521 u23 23) u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2435,(R Z6870 u40 40),Z2435,Z2435⟩,⟨Z3195,(R Z7748 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R u8 Z309 8),Z4642,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1672 u94 94),(R Z5666 u106 106),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2603 113),(R Z7101 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3434⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5008 u76 76),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u109 Z1931 109),(R Z5805 u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2775,(R (R Z7362 u16 16) u94 94),Z2775,Z2775⟩,Z3670⟩,⟨⟨Z1144,(R Z5270 u79 79),Z1144,Z1144⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6474,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2957,Z7499,Z2957,Z2957⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4392 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1475,(R (R Z5538 u23 23) u87 87),Z1475,Z1475⟩,⟨(R u49 Z2491 49),(R (R Z6926 u16 16) u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R (R Z7781 u64 64) u94 94),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R u43 Z516 43),Z4724,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1756,Z5699,Z1756,Z1756⟩,⟨Z2659,(R Z7157 u64 64),Z2659,Z2659⟩,Z3498⟩,⟨⟨(R u84 Z1018 84),(R (R Z5036 u76 76) u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1979,(R Z5860 u106 106),Z1979,Z1979⟩,⟨(R u127 Z2815 127),(R (R Z7383 u16 16) u40 40),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3716⟩,⟨⟨(R u90 Z1281 90),(R Z5296 u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2229 107),(R Z6659 u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),Z7584,(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R (R Z4063 u22 22) u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4496,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5556 u23 23) u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u113 Z2517 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3304,(R Z7814 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4955 u22 22) u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1833,Z5728,Z1833,Z1833⟩,⟨Z2681,(R Z7308 u16 16),Z2681,Z2681⟩,Z3575⟩,⟨⟨(R u84 Z1034 84),(R (R (R Z5216 u22 22) u79 79) u106 106),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2025,(R Z6242 u16 16),Z2025,Z2025⟩,⟨Z2868,(R Z7417 u40 40),Z2868,Z2868⟩,Z3773⟩,⟨⟨Z1365,(R (R (R Z5427 u22 22) u23 23) u87 87),Z1365,Z1365⟩,⟨(R u43 Z2250 43),Z6733,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3095,(R Z7629 u64 64),Z3095,Z3095⟩,(R (R Z4100 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4562,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1626,(R (R (R Z5575 u23 23) u87 87) u106 106),Z1626,Z1626⟩,⟨(R u113 Z2551 113),(R Z7056 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,(R Z7845 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z750,(R (R (R Z4975 u23 23) u76 76) u87 87),Z750,Z750⟩,⟨Z1880,Z5757,Z1880,Z1880⟩,⟨Z2736,(R Z7338 u16 16),Z2736,Z2736⟩,Z3617⟩,⟨⟨(R Z1090 u87 87),(R Z5247 u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2080,Z6402,Z2080,Z2080⟩,⟨Z2886,Z7464,Z2886,Z2886⟩,Z3827⟩,⟨⟨Z1400,(R Z5474 u22 22),Z1400,Z1400⟩,⟨(R u109 Z2322 109),(R Z6792 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3139 109),(R Z7681 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩,(R Z4222 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4356 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1446,(R (R Z5525 u23 23) u87 87),Z1446,Z1446⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6876,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7757 u40 40),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4666,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1678,Z5677,Z1678,Z1678⟩,⟨(R u113 Z2614 113),(R Z7122 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3460⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R (R Z5015 u76 76) u106 106),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1950,Z5819,Z1950,Z1950⟩,⟨Z2780,(R (R Z7366 u16 16) u94 94),Z2780,Z2780⟩,Z3675⟩,⟨⟨Z1201,(R Z5274 u79 79),Z1201,Z1201⟩,⟨(R Z2178 u10 10),Z6554,(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2973,(R Z7535 u94 94),Z2973,Z2973⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4402 u23 23) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1503,(R (R Z5543 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u49 Z2505 49),(R Z6940 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4926 u76 76) u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1781 u66 66) u106 106),Z5710,(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,⟨(R u84 Z2664 84),(R (R Z7162 u40 40) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3517⟩,⟨⟨(R u84 Z1022 84),(R (R Z5042 u76 76) u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1988,Z5903,Z1988,Z1988⟩,⟨(R u127 Z2830 127),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u127 Z2830 127),(R u127 Z2830 127)⟩,Z3737⟩,⟨⟨(R u90 (R u74 Z1336 74) 90),(R Z5303 u79 79),(R u90 (R u74 Z1336 74) 90),(R u90 (R u74 Z1336 74) 90)⟩,⟨(R u107 Z2234 107),Z6674,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7601 u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4518,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1572,(R (R Z5561 u23 23) u87 87),Z1572,Z1572⟩,⟨Z2522,(R Z7016 u40 40),Z2522,Z2522⟩,⟨Z3309,(R Z7820 u40 40),Z3309,Z3309⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4961 u22 22) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1847,Z5734,Z1847,Z1847⟩,⟨(R u49 Z2688 49),(R Z7321 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3587⟩,⟨⟨(R u84 Z1038 84),(R (R Z5220 u22 22) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2032,(R Z6266 u16 16),Z2032,Z2032⟩,⟨Z2873,Z7432,Z2873,Z2873⟩,Z3795⟩,⟨⟨Z1377,(R (R Z5448 u22 22) u106 106),Z1377,Z1377⟩,⟨(R u107 Z2274 107),(R Z6764 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3101,(R Z7646 u40 40),Z3101,Z3101⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u8 Z251 8),Z4576,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5581 u23 23) u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7062 u16 16) u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R Z7851 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4994 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,Z5764,Z1885,Z1885⟩,⟨(R Z2756 u22 22),(R (R Z7342 u16 16) u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3632⟩,⟨⟨Z1122,(R Z5251 u79 79),Z1122,Z1122⟩,⟨Z2087,Z6418,Z2087,Z2087⟩,⟨Z2892,(R Z7473 u64 64),Z2892,Z2892⟩,Z3831⟩,⟨⟨Z1408,(R Z5481 u22 22),Z1408,Z1408⟩,⟨(R u109 Z2326 109),(R Z6828 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7696 u64 64),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩,(R Z4234 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4360 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z5529 u23 23) u87 87),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨Z2480,(R Z6885 u16 16),Z2480,Z2480⟩,⟨(R u127 Z3241 127),Z7766,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4684 u106 106),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5684,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R (R Z7139 u40 40) u94 94),Z2628,Z2628⟩,Z3465⟩,⟨⟨(R Z962 u23 23),(R Z5026 u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1965 u40 40),Z5829,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2784,(R Z7370 u16 16),Z2784,Z2784⟩,Z3684⟩,⟨⟨(R u84 Z1240 84),(R Z5283 u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u43 Z2216 43),(R (R Z6597 u64 64) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u90 Z2987 90),(R Z7546 u40 40),(R u90 Z2987 90),(R u90 Z2987 90)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4414 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1507,(R (R Z5547 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u113 Z2509 113),(R Z6958 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 Z3295 127),(R (R Z7793 u64 64) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z573,(R (R Z4930 u76 76) u79 79),Z573,Z573⟩,⟨(R u43 Z1801 43),Z5717,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2668,(R Z7171 u64 64),Z2668,Z2668⟩,Z3545⟩,⟨⟨(R u84 Z1026 84),(R Z5047 u76 76),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1994 u110 110),Z6050,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2844,(R (R Z7391 u16 16) u64 64),Z2844,Z2844⟩,Z3759⟩,⟨⟨(R u90 (R u74 Z1343 74) 90),(R (R (R Z5419 u22 22) u23 23) u87 87),(R u90 (R u74 Z1343 74) 90),(R u90 (R u74 Z1343 74) 90)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6694,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3067,(R Z7611 u64 64),Z3067,Z3067⟩,(R Z4079 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4529 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1584,(R (R (R Z5566 u23 23) u87 87) u106 106),Z1584,Z1584⟩,⟨(R u49 Z2526 49),(R Z7024 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,(R Z7829 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4967 u23 23) u76 76) u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1862 u40 40),(R Z5740 u106 106),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7326 u16 16) u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3602⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z5226 u23 23) u79 79) u87 87),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R Z2043 u111 111),(R (R Z6289 u16 16) u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2877,(R Z7443 u64 64),Z2877,Z2877⟩,Z3811⟩,⟨⟨Z1385,(R Z5452 u22 22),Z1385,Z1385⟩,⟨(R u45 Z2300 45),(R Z6771 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,(R Z7656 u94 94),Z3105,Z3105⟩,(R (R Z4196 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4612,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1657,Z5655,Z1657,Z1657⟩,⟨Z2574,(R Z7066 u16 16),Z2574,Z2574⟩,Z3394⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4998 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,Z5771,Z1889,Z1889⟩,⟨Z2762,(R (R Z7352 u16 16) u64 64),Z2762,Z2762⟩,Z3641⟩,⟨⟨Z1128,(R Z5255 u79 79),Z1128,Z1128⟩,⟨(R Z2097 u72 72),Z6434,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u113 Z2924 113),(R Z7477 u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3847⟩,⟨⟨Z1413,(R (R Z5495 u22 22) u106 106),Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R (R Z6850 u40 40) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3176,(R Z7711 u64 64),Z3176,Z3176⟩,(R Z4244 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4324 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5501 u22 22),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6863 u40 40),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3182 u64 64),(R (R Z7735 u40 40) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u8 Z304 8),Z4632,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1668,Z5661,Z1668,Z1668⟩,⟨(R u49 Z2590 49),Z7087,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3427⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5005 u76 76),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u109 Z1924 109),Z5793,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2772,(R Z7358 u16 16),Z2772,Z2772⟩,Z3656⟩,⟨⟨Z1140,(R Z5265 u79 79),Z1140,Z1140⟩,⟨Z2102,Z6466,Z2102,Z2102⟩,⟨Z2947,(R Z7487 u64 64),Z2947,Z2947⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4384 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1471,(R (R Z5535 u23 23) u87 87),Z1471,Z1471⟩,⟨(R (R Z2485 u110 110) u111 111),(R Z6920 u16 16),(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,⟨(R u127 Z3252 127),(R (R Z7775 u64 64) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4710,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1746,(R Z5693 u106 106),Z1746,Z1746⟩,⟨(R Z2650 u20 20),Z7148,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3493⟩,⟨⟨(R Z988 u87 87),(R Z5032 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1972,Z5847,Z1972,Z1972⟩,⟨(R Z2808 u63 63),(R Z7378 u16 16),(R Z2808 u63 63),(R Z2808 u63 63)⟩,Z3712⟩,⟨⟨(R Z1276 u26 26),(R Z5290 u79 79),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2225 43),(R Z6630 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3028 107),(R Z7565 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R (R Z4054 u76 76) u79 79)⟩⟩,⟨⟨⟨Z141,Z4476,Z141,Z141⟩,⟨(R Z1517 u94 94),(R (R (R Z5553 u23 23) u87 87) u106 106),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2514 113),(R Z7000 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u127 Z3300 127),(R Z7803 u40 40),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4935 u76 76) u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1819 107),Z5725,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2673 84),(R Z7303 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3557⟩,⟨⟨(R u84 Z1031 84),(R (R Z5210 u22 22) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z2020 u40 40),(R Z6146 u40 40),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7396 u16 16) u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z3764⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z5424 u22 22) u23 23) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2247 43),(R Z6725 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3077 u64 64),(R Z7621 u40 40),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4546,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u127 Z1611 127),(R (R (R Z5572 u23 23) u87 87) u106 106),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2532 49),(R Z7036 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3327,(R (R Z7839 u40 40) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4972 u23 23) u76 76) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1875,Z5747,Z1875,Z1875⟩,⟨(R u113 Z2725 113),(R Z7335 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3614⟩,⟨⟨Z1077,(R (R (R Z5231 u23 23) u79 79) u87 87),Z1077,Z1077⟩,⟨Z2076,(R Z6326 u40 40),Z2076,Z2076⟩,⟨Z2883,(R Z7458 u94 94),Z2883,Z2883⟩,Z3823⟩,⟨⟨Z1397,(R Z5460 u22 22),Z1397,Z1397⟩,⟨(R u45 Z2310 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3125 45),(R Z7675 u40 40),(R u45 Z3125 45),(R u45 Z3125 45)⟩,(R Z4214 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4350 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (R Z5522 u23 23) u87 87),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6871 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3205 u110 110),Z7752,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4644,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R Z1673 u94 94),Z5668,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2604 113),(R Z7106 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3436⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5009 u76 76),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1939,Z5809,Z1939,Z1939⟩,⟨Z2776,(R (R Z7363 u16 16) u94 94),Z2776,Z2776⟩,Z3671⟩,⟨⟨(R Z1145 u94 94),(R (R Z5271 u79 79) u106 106),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6478,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2958,(R Z7506 u40 40),Z2958,Z2958⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4396 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1477,(R (R Z5539 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u49 Z2495 49),(R Z6929 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R (R Z7782 u40 40) u94 94),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4922 u22 22) u76 76) u79 79),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1769,Z5700,Z1769,Z1769⟩,⟨(R u84 Z2661 84),(R Z7158 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3500⟩,⟨⟨(R u84 Z1019 84),(R Z5038 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1981,Z5863,Z1981,Z1981⟩,⟨(R u127 Z2818 127),(R (R Z7384 u16 16) u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3719⟩,⟨⟨(R u90 Z1284 90),(R (R Z5298 u79 79) u106 106),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2230 107),(R Z6666 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7587 u64 64),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩,(R (R Z4064 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4508,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1543 u14 14) u22 22),(R (R Z5557 u23 23) u87 87),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u113 Z2518 113),(R Z7010 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3306,(R Z7816 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4957 u22 22) u76 76),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1837,Z5729,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z7312 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3578⟩,⟨⟨(R u84 Z1035 84),(R (R Z5217 u22 22) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2026,(R Z6246 u16 16),Z2026,Z2026⟩,⟨Z2869,(R Z7422 u64 64),Z2869,Z2869⟩,Z3774⟩,⟨⟨Z1368,(R (R (R Z5428 u22 22) u23 23) u87 87),Z1368,Z1368⟩,⟨(R u43 Z2251 43),Z6735,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3096,(R Z7631 u64 64),Z3096,Z3096⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4564,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1627,(R (R Z5577 u23 23) u87 87),Z1627,Z1627⟩,⟨(R u113 Z2552 113),(R Z7058 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,(R Z7847 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4976 u23 23) u76 76) u87 87),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1881,Z5758,Z1881,Z1881⟩,⟨Z2737,(R Z7339 u16 16),Z2737,Z2737⟩,Z3618⟩,⟨⟨(R Z1091 u87 87),(R Z5248 u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2081,Z6406,Z2081,Z2081⟩,⟨Z2888,Z7465,Z2888,Z2888⟩,Z3828⟩,⟨⟨Z1403,(R (R Z5475 u22 22) u106 106),Z1403,Z1403⟩,⟨(R u109 Z2323 109),(R Z6800 u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3141 109),(R Z7684 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩,(R Z4224 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4357 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1448 84),(R (R (R Z5526 u23 23) u87 87) u106 106),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6877 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R (R Z3210 u94 94) u110 110),(R (R Z7758 u40 40) u64 64),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4676 u106 106),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5681 u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7127 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3462⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z5018 u76 76),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1961,Z5821,Z1961,Z1961⟩,⟨Z2781,(R (R Z7367 u16 16) u94 94),Z2781,Z2781⟩,Z3680⟩,⟨⟨(R u8 Z1221 8),(R Z5275 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2212 43),Z6562,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2976 90),(R (R Z7538 u64 64) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4404 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1504,(R (R Z5544 u23 23) u87 87),Z1504,Z1504⟩,⟨(R u113 Z2506 113),(R Z6945 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u127 Z3292 127),(R Z7787 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z533,(R (R Z4927 u76 76) u79 79),Z533,Z533⟩,⟨(R (R Z1782 u66 66) u106 106),(R Z5711 u106 106),(R (R Z1782 u66 66) u106 106),(R (R Z1782 u66 66) u106 106)⟩,⟨Z2665,Z7165,Z2665,Z2665⟩,Z3519⟩,⟨⟨(R u84 Z1023 84),(R (R Z5043 u76 76) u106 106),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1990 u110 110),Z5978,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2836 u87 87),(R Z7388 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3739⟩,⟨⟨(R u90 Z1337 90),(R Z5305 u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2238 107),Z6678,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),(R (R Z7604 u64 64) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4522,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1573,(R (R Z5562 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u49 Z2523 49),(R Z7021 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3310,(R (R Z7822 u40 40) u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4962 u22 22) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1853,Z5735,Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z7322 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3589⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z5223 u23 23) u79 79) u87 87),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2035,(R (R Z6270 u16 16) u40 40),Z2035,Z2035⟩,⟨Z2874,(R Z7433 u64 64),Z2874,Z2874⟩,Z3799⟩,⟨⟨Z1381,(R Z5449 u22 22),Z1381,Z1381⟩,⟨(R u107 Z2276 107),(R Z6765 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3102,Z7650,Z3102,Z3102⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u8 Z260 8),Z4592,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5582 u23 23) u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7063 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3378,(R Z7852 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4995 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,Z5765,Z1886,Z1886⟩,⟨(R Z2757 u22 22),(R (R Z7344 u16 16) u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3633⟩,⟨⟨Z1124,(R (R Z5252 u79 79) u106 106),Z1124,Z1124⟩,⟨Z2089,Z6422,Z2089,Z2089⟩,⟨Z2893,(R Z7474 u40 40),Z2893,Z2893⟩,Z3832⟩,⟨⟨Z1409,(R Z5485 u22 22),Z1409,Z1409⟩,⟨(R u109 Z2327 109),(R Z6833 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3150 109),(R Z7701 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩,(R Z4236 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4374 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1457 84),(R (R Z5530 u23 23) u87 87),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2481,(R Z6895 u40 40),Z2481,Z2481⟩,⟨(R u127 Z3242 127),(R Z7767 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4688 u106 106),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5685,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2633,(R Z7141 u94 94),Z2633,Z2633⟩,Z3467⟩,⟨⟨(R u84 Z970 84),(R Z5027 u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1966 u40 40),Z5830,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2785,(R (R Z7371 u16 16) u40 40),Z2785,Z2785⟩,Z3688⟩,⟨⟨Z1242,(R Z5285 u79 79),Z1242,Z1242⟩,⟨(R u43 Z2218 43),(R (R Z6598 u64 64) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2990 90),(R Z7554 u40 40),(R u90 Z2990 90),(R u90 Z2990 90)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4416 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1513 u94 94),(R (R Z5548 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2510 113),(R Z6965 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u127 Z3296 127),(R (R Z7795 u64 64) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R (R Z4931 u76 76) u79 79) u106 106),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u43 Z1802 43),(R Z5719 u106 106),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u84 Z2669 84),(R Z7172 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3546⟩,⟨⟨(R u84 Z1027 84),(R Z5048 u76 76),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1995 u110 110),(R Z6078 u40 40),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2847,(R Z7392 u16 16),Z2847,Z2847⟩,Z3760⟩,⟨⟨(R u90 (R u74 Z1347 74) 90),(R (R (R Z5420 u22 22) u23 23) u87 87),(R u90 (R u74 Z1347 74) 90),(R u90 (R u74 Z1347 74) 90)⟩,⟨(R u43 Z2243 43),(R Z6698 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3073 u64 64),(R Z7612 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4530 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1594 u23 23) u63 63),(R (R Z5567 u23 23) u87 87),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨(R u49 Z2527 49),(R (R Z7026 u40 40) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3320,(R Z7831 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u78 (R u74 Z702 74) 78),(R (R (R Z4968 u23 23) u76 76) u87 87),(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨(R Z1863 u40 40),(R Z5741 u106 106),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2714 113),(R Z7328 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3604⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5227 u23 23) u79 79) u87 87),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R Z2044 u111 111),(R (R Z6290 u16 16) u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2879,Z7451,Z2879,Z2879⟩,Z3813⟩,⟨⟨Z1389,(R Z5455 u22 22),Z1389,Z1389⟩,⟨(R u45 Z2301 45),(R (R Z6773 u16 16) u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3111 45),(R (R Z7659 u64 64) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩,(R (R (R Z4200 u23 23) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4614,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1658,(R Z5657 u106 106),Z1658,Z1658⟩,⟨Z2575,(R (R Z7067 u16 16) u64 64),Z2575,Z2575⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4999 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,(R Z5775 u106 106),Z1890,Z1890⟩,⟨Z2764,(R (R Z7353 u16 16) u94 94),Z2764,Z2764⟩,Z3649⟩,⟨⟨Z1131,(R Z5256 u79 79),Z1131,Z1131⟩,⟨(R Z2098 u72 72),Z6438,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u113 Z2928 113),(R (R Z7478 u40 40) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3849⟩,⟨⟨Z1419,(R (R Z5496 u22 22) u106 106),Z1419,Z1419⟩,⟨(R u45 Z2332 45),(R Z6852 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3178,(R Z7717 u64 64),Z3178,Z3178⟩,(R Z4246 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4326 u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5503 u22 22),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6864,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3184 u64 64),(R Z7737 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u8 Z305 8),Z4636,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1670,Z5663,Z1670,Z1670⟩,⟨(R u49 Z2591 49),(R Z7089 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3432⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5006 u76 76) u106 106),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u109 Z1925 109),Z5794,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2773,(R Z7359 u16 16),Z2773,Z2773⟩,Z3658⟩,⟨⟨(R Z1142 u94 94),(R Z5266 u79 79),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6469 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2949,(R Z7488 u64 64),Z2949,Z2949⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4388 u23 23) u87 87),Z88,Z88⟩,⟨Z1472,(R (R (R Z5536 u23 23) u87 87) u106 106),Z1472,Z1472⟩,⟨(R Z2486 u111 111),(R (R Z6923 u16 16) u94 94),(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨(R u127 Z3255 127),(R (R Z7776 u40 40) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z429 u10 10),Z4712,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1754,(R Z5694 u106 106),Z1754,Z1754⟩,⟨(R Z2651 u20 20),(R Z7151 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3495⟩,⟨⟨(R u84 Z1016 84),(R Z5033 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1973,(R Z5854 u106 106),Z1973,Z1973⟩,⟨(R (R Z2809 u23 23) u63 63),(R Z7379 u16 16),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩,Z3713⟩,⟨⟨(R Z1278 u26 26),(R (R Z5292 u79 79) u106 106),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2226 107),(R Z6650 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7572 u40 40),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩,(R (R Z4056 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4484,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1523,(R (R Z5554 u23 23) u87 87),Z1523,Z1523⟩,⟨(R u113 Z2515 113),(R (R Z7003 u40 40) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3301,(R Z7804 u40 40),Z3301,Z3301⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R (R (R Z4952 u22 22) u23 23) u76 76) u87 87),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u107 Z1827 107),(R Z5726 u106 106),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2674 84),(R Z7305 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3560⟩,⟨⟨(R u84 Z1032 84),(R (R Z5213 u22 22) u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z2021 u40 40),(R Z6166 u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7397 u16 16) u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z3765⟩,⟨⟨Z1360,(R (R (R (R Z5425 u22 22) u23 23) u87 87) u106 106),Z1360,Z1360⟩,⟨(R u43 Z2248 43),(R Z6730 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3078 u64 64),(R (R Z7622 u40 40) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4554,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R (R Z5573 u23 23) u87 87) u106 106),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u113 Z2549 113),(R Z7053 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,(R (R Z7841 u40 40) u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z4973 u23 23) u76 76) u87 87) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1876,Z5754,Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R Z7336 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3615⟩,⟨⟨Z1078,(R (R (R Z5232 u23 23) u79 79) u87 87),Z1078,Z1078⟩,⟨Z2077,(R Z6346 u64 64),Z2077,Z2077⟩,⟨Z2884,(R (R Z7460 u64 64) u94 94),Z2884,Z2884⟩,Z3825⟩,⟨⟨Z1398,(R Z5461 u22 22),Z1398,Z1398⟩,⟨(R u45 Z2311 45),Z6785,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7676 u40 40),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩,(R Z4218 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4352 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1443 90),(R (R Z5523 u23 23) u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6872 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7753 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4658,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R Z1674 u94 94),Z5670,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2605 113),(R Z7112 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3437⟩,⟨⟨(R u90 Z927 90),(R Z5010 u76 76),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1943,Z5812,Z1943,Z1943⟩,⟨Z2778,(R (R (R Z7364 u16 16) u40 40) u94 94),Z2778,Z2778⟩,Z3672⟩,⟨⟨(R Z1146 u94 94),(R Z5272 u79 79),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2176,Z6482,Z2176,Z2176⟩,⟨Z2963,(R Z7511 u64 64),Z2963,Z2963⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4398 u23 23) u87 87) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1489,(R (R Z5540 u23 23) u87 87),Z1489,Z1489⟩,⟨(R u49 Z2496 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7783 u40 40) u94 94),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R (R Z4923 u23 23) u76 76) u79 79) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1779 u66 66) u106 106),Z5705,(R (R Z1779 u66 66) u106 106),(R (R Z1779 u66 66) u106 106)⟩,⟨Z2662,(R Z7159 u40 40),Z2662,Z2662⟩,Z3501⟩,⟨⟨(R u84 Z1020 84),(R Z5039 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1982,Z5866,Z1982,Z1982⟩,⟨(R u127 Z2821 127),(R (R Z7385 u16 16) u40 40),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3733⟩,⟨⟨(R u90 Z1287 90),(R (R Z5300 u79 79) u106 106),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2232 107),(R Z6667 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),(R Z7596 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R (R (R Z4066 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4514,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z5559 u23 23) u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2519 113),Z7011,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3307,(R Z7818 u40 40),Z3307,Z3307⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4959 u22 22) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1840,Z5730,Z1840,Z1840⟩,⟨(R u49 Z2686 49),(R (R Z7314 u16 16) u40 40),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3581⟩,⟨⟨(R u84 Z1036 84),(R (R Z5218 u22 22) u79 79),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z2028,(R (R Z6257 u16 16) u94 94),Z2028,Z2028⟩,⟨Z2870,Z7426,Z2870,Z2870⟩,Z3793⟩,⟨⟨Z1369,(R (R (R Z5429 u22 22) u23 23) u87 87),Z1369,Z1369⟩,⟨(R u43 Z2252 43),(R Z6742 u40 40),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3099,(R Z7632 u64 64),Z3099,Z3099⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨Z244,Z4570,Z244,Z244⟩,⟨Z1630,(R (R Z5578 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u113 Z2553 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,(R Z7848 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z4977 u23 23) u76 76) u87 87),(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z828 u72 72) u76 76) u79 79)⟩,⟨Z1882,Z5761,Z1882,Z1882⟩,⟨Z2746,(R Z7340 u16 16),Z2746,Z2746⟩,Z3619⟩,⟨⟨Z1093,(R Z5249 u79 79),Z1093,Z1093⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨Z2889,(R Z7467 u64 64),Z2889,Z2889⟩,Z3829⟩,⟨⟨Z1404,(R Z5476 u22 22),Z1404,Z1404⟩,⟨(R u109 Z2324 109),(R Z6812 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7686 u64 64),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩,(R Z4226 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4358 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z5527 u23 23) u87 87),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2478,(R Z6880 u64 64),Z2478,Z2478⟩,⟨(R u127 Z3238 127),(R Z7762 u64 64),(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4678 u106 106),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5682,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7131 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3463⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5021 u76 76),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1962,(R Z5824 u106 106),Z1962,Z1962⟩,⟨Z2782,(R (R Z7368 u16 16) u94 94),Z2782,Z2782⟩,Z3682⟩,⟨⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z5280 u79 79),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R u43 Z2213 43),(R (R Z6578 u40 40) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2979 90),(R Z7540 u40 40),(R u90 Z2979 90),(R u90 Z2979 90)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4408 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1505,(R (R (R Z5545 u23 23) u87 87) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2507 113),Z6951,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u127 Z3293 127),(R (R Z7790 u64 64) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4928 u76 76) u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1784,Z5713,Z1784,Z1784⟩,⟨Z2666,(R Z7166 u64 64),Z2666,Z2666⟩,Z3521⟩,⟨⟨(R u84 Z1024 84),(R (R Z5044 u76 76) u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1991 u110 110),(R Z6006 u40 40),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2840,(R Z7389 u16 16),Z2840,Z2840⟩,Z3756⟩,⟨⟨(R u90 (R u74 Z1341 74) 90),(R Z5307 u79 79),(R u90 (R u74 Z1341 74) 90),(R u90 (R u74 Z1341 74) 90)⟩,⟨(R u107 Z2239 107),(R Z6686 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3052,(R Z7606 u40 40),Z3052,Z3052⟩,(R Z4077 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4524,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1575,(R (R Z5563 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u49 Z2524 49),(R Z7022 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3316,Z7825,Z3316,Z3316⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4963 u22 22) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1858 u40 40),(R Z5738 u106 106),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2708 113),(R (R Z7323 u16 16) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3598⟩,⟨⟨(R u84 Z1040 84),(R (R (R Z5224 u23 23) u79 79) u87 87),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z2038,(R Z6278 u16 16),Z2038,Z2038⟩,⟨Z2875,Z7436,Z2875,Z2875⟩,Z3800⟩,⟨⟨Z1382,(R Z5450 u22 22),Z1382,Z1382⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6767 u16 16),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3103,(R Z7651 u64 64),Z3103,Z3103⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z4604,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5584 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7064 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4996 u76 76) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,Z5766,Z1887,Z1887⟩,⟨(R Z2759 u22 22),(R Z7345 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3635⟩,⟨⟨Z1125,(R Z5253 u79 79),Z1125,Z1125⟩,⟨Z2092,(R Z6426 u40 40),Z2092,Z2092⟩,⟨(R u49 Z2902 49),(R Z7475 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3842⟩,⟨⟨Z1410,(R Z5491 u22 22),Z1410,Z1410⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z6838 u64 64),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨(R u109 Z3151 109),(R (R Z7704 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩,(R Z4240 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4376 u23 23) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1466,(R (R Z5532 u23 23) u87 87),Z1466,Z1466⟩,⟨(R (R Z2482 u110 110) u111 111),(R Z6900 u64 64),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨(R u127 Z3244 127),(R Z7768 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4696,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1731,(R Z5687 u106 106),Z1731,Z1731⟩,⟨Z2634,(R (R Z7144 u64 64) u94 94),Z2634,Z2634⟩,Z3488⟩,⟨⟨(R u84 Z971 84),(R Z5029 u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1967 u40 40),Z5832,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2786,(R Z7373 u16 16),Z2786,Z2786⟩,Z3707⟩,⟨⟨(R u84 Z1245 84),(R Z5287 u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u43 Z2222 43),(R (R Z6599 u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2993 u106 106),(R (R Z7556 u40 40) u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4470,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1514 u94 94),(R (R Z5549 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2511 113),(R Z6976 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u127 Z3297 127),(R (R Z7796 u64 64) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z4932 u76 76) u79 79),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1807,Z5721,Z1807,Z1807⟩,⟨(R u84 Z2670 84),(R Z7295 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3547⟩,⟨⟨(R u84 Z1028 84),(R Z5049 u76 76),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1996,(R Z6098 u64 64),Z1996,Z1996⟩,⟨Z2853,(R Z7393 u16 16),Z2853,Z2853⟩,Z3761⟩,⟨⟨(R u90 Z1348 90),(R (R (R Z5421 u22 22) u23 23) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2244 43),(R Z6706 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3074 u64 64),(R Z7617 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4082 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4538,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1599,(R (R Z5568 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u49 Z2528 49),(R Z7030 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3322,(R Z7833 u40 40),Z3322,Z3322⟩⟩,⟨⟨(R u78 (R u74 Z708 74) 78),(R (R (R Z4969 u23 23) u76 76) u87 87),(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨Z1864,Z5743,Z1864,Z1864⟩,⟨(R u113 Z2718 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3606⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5228 u23 23) u79 79) u87 87),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2046 u111 111),(R (R Z6291 u16 16) u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2880,(R Z7453 u94 94),Z2880,Z2880⟩,Z3816⟩,⟨⟨Z1390,(R Z5457 u22 22),Z1390,Z1390⟩,⟨(R u45 Z2306 45),(R Z6775 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3113 45),(R Z7667 u40 40),(R u45 Z3113 45),(R u45 Z3113 45)⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4616,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1659,Z5658,Z1659,Z1659⟩,⟨(R u49 Z2576 49),Z7074,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5000 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5776 u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2769,(R Z7354 u16 16),Z2769,Z2769⟩,Z3652⟩,⟨⟨Z1133,(R Z5258 u79 79),Z1133,Z1133⟩,⟨(R Z2099 u72 72),Z6442,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u113 Z2937 113),(R Z7482 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3854⟩,⟨⟨Z1420,(R (R Z5497 u22 22) u106 106),Z1420,Z1420⟩,⟨(R u45 Z2334 45),(R (R Z6855 u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3179 u64 64),(R (R Z7722 u40 40) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4248 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4328 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z5504 u22 22),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6869 u40 40),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3189,(R (R Z7740 u64 64) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u8 Z307 8),Z4640,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1671,Z5665,Z1671,Z1671⟩,⟨(R u113 Z2602 113),(R Z7094 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3433⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5007 u76 76),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u109 Z1930 109),(R Z5802 u106 106),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2774,(R (R Z7361 u16 16) u64 64),Z2774,Z2774⟩,Z3660⟩,⟨⟨(R Z1143 u94 94),(R Z5269 u79 79),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6470 u40 40),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2952,(R Z7495 u40 40),Z2952,Z2952⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4390 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1473,(R (R Z5537 u23 23) u87 87),Z1473,Z1473⟩,⟨(R u49 Z2490 49),(R Z6924 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7778 u94 94),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨Z512,Z4716,Z512,Z512⟩,⟨Z1755,Z5698,Z1755,Z1755⟩,⟨(R Z2652 u20 20),(R Z7152 u40 40),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3496⟩,⟨⟨(R u84 Z1017 84),(R Z5034 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1975,(R Z5858 u106 106),Z1975,Z1975⟩,⟨(R Z2810 u23 23),(R (R Z7382 u16 16) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3715⟩,⟨⟨(R Z1279 u26 26),(R Z5295 u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2228 107),(R Z6658 u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),(R Z7577 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4062 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4492 u106 106),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5555 u23 23) u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2516 113),(R Z7005 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3302,(R Z7811 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z618,(R (R Z4954 u22 22) u76 76),Z618,Z618⟩,⟨(R u107 Z1828 107),Z5727,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2675,(R (R Z7306 u16 16) u64 64),Z2675,Z2675⟩,Z3572⟩,⟨⟨(R u84 Z1033 84),(R (R Z5215 u22 22) u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z2023,(R Z6234 u16 16),Z2023,Z2023⟩,⟨(R (R Z2866 u40 40) u64 64),Z7415,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z3769⟩,⟨⟨Z1362,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1362,Z1362⟩,⟨(R u43 Z2249 43),(R Z6732 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3089,(R Z7626 u64 64),Z3089,Z3089⟩,(R (R Z4098 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4556,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1625,(R (R (R Z5574 u23 23) u87 87) u106 106),Z1625,Z1625⟩,⟨(R u113 Z2550 113),(R Z7055 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,Z7843,Z3335,Z3335⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4974 u23 23) u76 76) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1879,(R Z5755 u106 106),Z1879,Z1879⟩,⟨Z2734,(R (R Z7337 u16 16) u40 40),Z2734,Z2734⟩,Z3616⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z5233 u23 23) u79 79) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2078,Z6350,Z2078,Z2078⟩,⟨Z2885,(R Z7462 u40 40),Z2885,Z2885⟩,Z3826⟩,⟨⟨Z1399,(R Z5462 u22 22),Z1399,Z1399⟩,⟨(R u45 Z2312 45),(R Z6787 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3137 109),(R (R Z7677 u40 40) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩,(R Z4220 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4354 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1444 84),(R (R Z5524 u23 23) u87 87),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6873 u40 40) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7755 u40 40),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4660,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1677 u94 94),(R Z5674 u106 106),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2613 113),(R Z7117 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3439⟩,⟨⟨Z936,(R Z5013 u76 76),Z936,Z936⟩,⟨Z1949,Z5814,Z1949,Z1949⟩,⟨Z2779,(R (R Z7365 u16 16) u94 94),Z2779,Z2779⟩,Z3674⟩,⟨⟨(R Z1147 u94 94),(R Z5273 u79 79),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2177 u10 10),(R Z6490 u64 64),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R Z2968 u26 26),(R (R Z7533 u40 40) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4400 u23 23) u87 87) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1490,(R (R Z5542 u23 23) u87 87),Z1490,Z1490⟩,⟨(R u49 Z2499 49),Z6938,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7784 u40 40) u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4925 u76 76) u79 79),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1780 u66 66),Z5708,(R Z1780 u66 66),(R Z1780 u66 66)⟩,⟨(R u84 Z2663 84),(R Z7160 u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3506⟩,⟨⟨(R u84 Z1021 84),(R Z5040 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1985,Z5869,Z1985,Z1985⟩,⟨(R u127 Z2827 127),(R (R Z7386 u16 16) u40 40),(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3735⟩,⟨⟨(R Z1306 u73 73),(R (R Z5301 u79 79) u106 106),(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u107 Z2233 107),(R (R Z6669 u40 40) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7599 u40 40) u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩,(R (R (R Z4068 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨Z194,Z4516,Z194,Z194⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z5560 u23 23) u87 87) u106 106),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2521 113),(R Z7015 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3308,(R Z7819 u40 40),Z3308,Z3308⟩⟩,⟨⟨(R u45 Z637 45),(R (R (R Z4960 u22 22) u76 76) u106 106),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1841,(R Z5732 u106 106),Z1841,Z1841⟩,⟨(R u49 Z2687 49),(R Z7320 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3585⟩,⟨⟨(R u84 Z1037 84),(R (R Z5219 u22 22) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z2029,(R (R Z6258 u16 16) u94 94),Z2029,Z2029⟩,⟨Z2872,(R Z7428 u40 40),Z2872,Z2872⟩,Z3794⟩,⟨⟨Z1374,(R Z5443 u22 22),Z1374,Z1374⟩,⟨(R u107 Z2273 107),(R Z6747 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3100,(R Z7637 u40 40),Z3100,Z3100⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨Z247,Z4574,Z247,Z247⟩,⟨Z1636,(R (R Z5579 u23 23) u87 87),Z1636,Z1636⟩,⟨(R u113 Z2554 113),(R Z7060 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3372,(R Z7850 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4991 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,Z5763,Z1884,Z1884⟩,⟨Z2748,(R Z7341 u16 16),Z2748,Z2748⟩,Z3620⟩,⟨⟨(R Z1094 u87 87),(R Z5250 u79 79),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2086,(R Z6414 u94 94),Z2086,Z2086⟩,⟨Z2891,(R Z7468 u40 40),Z2891,Z2891⟩,Z3830⟩,⟨⟨Z1407,(R Z5477 u22 22),Z1407,Z1407⟩,⟨(R u109 Z2325 109),(R Z6823 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7687 u64 64),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩,(R (R Z4232 u79 79) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4359 u22 22),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 Z1452 90),(R (R Z5528 u23 23) u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2479,(R Z6883 u64 64),Z2479,Z2479⟩,⟨(R u127 Z3239 127),(R Z7765 u64 64),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4680 u106 106),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5683,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,(R Z7136 u64 64),Z2626,Z2626⟩,Z3464⟩,⟨⟨(R Z960 u20 20),(R (R Z5023 u76 76) u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1964 u40 40),Z5828,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2783,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2783,Z2783⟩,Z3683⟩,⟨⟨(R u84 Z1238 84),(R Z5282 u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u43 Z2214 43),(R Z6586 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2985 90),(R Z7545 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4412 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1506,(R (R Z5546 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u113 Z2508 113),(R Z6953 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 Z3294 127),(R Z7791 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R (R Z559 u73 73) u76 76) u79 79),(R (R Z4929 u76 76) u79 79),(R (R (R Z559 u73 73) u76 76) u79 79),(R (R (R Z559 u73 73) u76 76) u79 79)⟩,⟨(R u43 Z1789 43),Z5714,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u84 Z2667 84),(R Z7169 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3525⟩,⟨⟨(R u84 Z1025 84),(R (R Z5045 u76 76) u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1993 u110 110),(R Z6026 u64 64),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2841,(R Z7390 u16 16),Z2841,Z2841⟩,Z3758⟩,⟨⟨(R u90 Z1342 90),(R Z5310 u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2240 107),Z6690,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3061,Z7608,Z3061,Z3061⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4526,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1578,(R (R Z5564 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u49 Z2525 49),(R Z7023 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,(R Z7826 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 (R u74 Z698 74) 78),(R (R Z4964 u22 22) u76 76),(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨(R Z1859 u40 40),(R Z5739 u106 106),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2712 113),(R Z7324 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3601⟩,⟨⟨(R u84 Z1041 84),(R (R (R Z5225 u23 23) u79 79) u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z2041,(R Z6286 u16 16),Z2041,Z2041⟩,⟨Z2876,Z7441,Z2876,Z2876⟩,Z3810⟩,⟨⟨Z1383,(R Z5451 u22 22),Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R (R Z6770 u16 16) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3104,(R (R Z7654 u40 40) u94 94),Z3104,Z3104⟩,(R (R Z4194 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4608,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5653,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7065 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4997 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,Z5770,Z1888,Z1888⟩,⟨(R Z2760 u22 22),(R (R Z7347 u16 16) u40 40),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3639⟩,⟨⟨Z1127,(R Z5254 u79 79),Z1127,Z1127⟩,⟨Z2096,Z6430,Z2096,Z2096⟩,⟨(R u113 Z2921 113),(R Z7476 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3845⟩,⟨⟨Z1411,(R (R Z5494 u22 22) u106 106),Z1411,Z1411⟩,⟨(R u45 Z2330 45),(R Z6842 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,Z7708,Z3158,Z3158⟩,(R Z4242 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4378 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1467,(R (R Z5533 u23 23) u87 87),Z1467,Z1467⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z6917 u16 16),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨(R u127 Z3246 127),(R (R Z7770 u40 40) u94 94),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4700,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1742,Z5690,Z1742,Z1742⟩,⟨Z2640,(R Z7146 u40 40),Z2640,Z2640⟩,Z3489⟩,⟨⟨(R u84 Z972 84),(R (R Z5030 u76 76) u106 106),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1969 u40 40),Z5835,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2787,(R (R Z7376 u16 16) u64 64),Z2787,Z2787⟩,Z3708⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R Z5288 u79 79),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u43 Z2223 43),(R Z6605 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,(R Z7560 u64 64),Z2999,Z2999⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1515 u94 94),(R (R Z5551 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2512 113),(R Z6981 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u127 Z3298 127),(R Z7797 u40 40),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z4933 u76 76) u79 79),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u107 Z1815 107),Z5722,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2671,(R Z7299 u16 16),Z2671,Z2671⟩,Z3553⟩,⟨⟨(R u84 Z1029 84),(R Z5054 u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z2017 u40 40),Z6118,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7394 u16 16) u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z3762⟩,⟨⟨(R u90 (R u74 Z1349 74) 90),(R (R (R Z5422 u22 22) u23 23) u87 87),(R u90 (R u74 Z1349 74) 90),(R u90 (R u74 Z1349 74) 90)⟩,⟨(R u43 Z2245 43),Z6713,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3075 u64 64),(R Z7618 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4086 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4540,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u127 Z1602 127),(R (R Z5569 u23 23) u87 87),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2529 49),(R Z7033 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3323,(R Z7834 u40 40),Z3323,Z3323⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R Z4970 u23 23) u76 76) u87 87),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1870,Z5744,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R Z7333 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3609⟩,⟨⟨(R Z1067 u22 22),(R (R (R (R Z5229 u23 23) u79 79) u87 87) u106 106),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2047 u111 111),Z6298,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2881,(R (R Z7455 u40 40) u94 94),Z2881,Z2881⟩,Z3817⟩,⟨⟨Z1392,(R (R Z5458 u22 22) u106 106),Z1392,Z1392⟩,⟨(R u45 Z2308 45),(R Z6776 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3115 45),(R Z7672 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨Z300,Z4624,Z300,Z300⟩,⟨Z1660,Z5659,Z1660,Z1660⟩,⟨(R u49 Z2579 49),(R Z7076 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3399⟩,⟨⟨Z883,(R Z5003 u76 76),Z883,Z883⟩,⟨Z1913,Z5780,Z1913,Z1913⟩,⟨Z2770,(R (R Z7356 u16 16) u40 40),Z2770,Z2770⟩,Z3653⟩,⟨⟨Z1134,(R (R Z5262 u79 79) u106 106),Z1134,Z1134⟩,⟨(R Z2100 u72 72),(R Z6446 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2942,(R Z7485 u64 64),Z2942,Z2942⟩,Z3858⟩,⟨⟨Z1423,(R Z5499 u22 22),Z1423,Z1423⟩,⟨(R u45 Z2335 45),(R Z6857 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3180 u64 64),(R Z7729 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R (R Z4314 u22 22) u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28987 ok28987)
