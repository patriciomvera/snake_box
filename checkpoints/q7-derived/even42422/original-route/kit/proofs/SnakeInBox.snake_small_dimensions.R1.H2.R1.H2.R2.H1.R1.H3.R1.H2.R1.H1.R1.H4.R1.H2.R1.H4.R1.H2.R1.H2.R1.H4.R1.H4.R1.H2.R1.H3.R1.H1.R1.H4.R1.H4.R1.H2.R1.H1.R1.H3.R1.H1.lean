import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s29541 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 209269) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 50155151) (lf 17072526508072) (lf 50155151) (lf 50155151)) (node (lf 6020121941324106766) (lf 22047377416) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32274502884) (lf 12666411184164) (lf 32274502884) (lf 32274502884))) (node (node (lf 44898955) (lf 14044987168798) (lf 44898955) (lf 44898955)) (node (lf 8668436978558102) (lf 8952249476235328) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 42567) (lf 16239308101644) (lf 42567) (lf 42567)) (node (lf 65923827) (lf 7331016616210474) (lf 65923827) (lf 65923827))) (node (node (lf 8140299) (lf 54041640) (lf 8140299) (lf 8140299)) (node (lf 50165407) (lf 16246155302932) (lf 50165407) (lf 50165407)) (node (lf 47701) (lf 32785885196) (lf 47701) (lf 47701)) (node (lf 26129804081212) (lf 13493731358776) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 15829951136902) (lf 14039999598622) (lf 15829951136902) (lf 15829951136902)) (node (lf 10890807817) (lf 28374507580) (lf 10890807817) (lf 10890807817)) (node (lf 60132005) (lf 12117486886954) (lf 60132005) (lf 60132005)) (lf 222127))) (node (node (node (lf 3412485) (lf 210303) (lf 3412485) (lf 3412485)) (node (lf 29647401) (lf 7473267544726582) (lf 29647401) (lf 29647401)) (node (lf 21274185) (lf 6486037360566280) (lf 21274185) (lf 21274185)) (node (lf 63299307) (lf 8317827504185380) (lf 63299307) (lf 63299307))) (node (node (lf 9505144613639174) (lf 14044994508858) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 8471737907) (lf 8459670142369870) (lf 8471737907) (lf 8471737907)) (node (lf 114327) (lf 8314938064915468) (lf 114327) (lf 114327)) (node (lf 17075377129684) (lf 8177090820087850) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 58016397) (lf 25818595386) (lf 58016397) (lf 58016397)) (node (lf 21998972989488) (lf 15347303339044) (lf 21998972989488) (lf 21998972989488)) (node (lf 115297) (lf 7330463102296078) (lf 115297) (lf 115297)) (node (lf 203659) (lf 15968447265852) (lf 203659) (lf 203659))) (node (node (lf 14103628297) (lf 7471889933956126) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701663940) (lf 16795926849616) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 119401) (lf 16241729263666) (lf 119401) (lf 119401)) (lf 213327))) (node (node (node (lf 51718789) (lf 48842298) (lf 51718789) (lf 51718789)) (node (lf 48588453) (lf 8950599403475002) (lf 48588453) (lf 48588453)) (node (lf 32401366733) (lf 16236078462984) (lf 32401366733) (lf 32401366733)) (node (lf 15195757161) (lf 7330466323521574) (lf 15195757161) (lf 15195757161))) (node (node (lf 21258765) (lf 17069324955720) (lf 21258765) (lf 21258765)) (node (lf 17205419660442) (lf 58527752) (lf 17205419660442) (lf 17205419660442)) (node (lf 65389273) (lf 8597100238495756) (lf 65389273) (lf 65389273)) (node (lf 16271069753) (lf 8597654826151984) (lf 16271069753) (lf 16271069753))) (node (node (lf 21650812559) (lf 34141699136) (lf 21650812559) (lf 21650812559)) (node (lf 100933) (lf 55397414) (lf 100933) (lf 100933)) (node (lf 124645) (lf 8600948797657102) (lf 124645) (lf 124645)) (node (lf 218399) (lf 62446652) (lf 218399) (lf 218399))) (node (node (lf 11291149) (lf 8742238190362654) (lf 11291149) (lf 11291149)) (node (lf 8247326714725514) (lf 5779876012365832) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32407669449) (lf 51462212) (lf 32407669449) (lf 32407669449)) (lf 211297))) (node (node (node (lf 70153) (lf 58820192) (lf 70153) (lf 70153)) (node (lf 93751) (lf 7191381591232576) (lf 93751) (lf 93751)) (node (lf 108227) (lf 5991120222297100) (lf 108227) (lf 108227)) (node (lf 32409244369) (lf 27960844326) (lf 32409244369) (lf 32409244369))) (node (node (lf 76435) (lf 24469072926) (lf 76435) (lf 76435)) (node (lf 17062196767) (lf 58529804) (lf 17062196767) (lf 17062196767)) (node (lf 128733) (lf 16786373244940) (lf 128733) (lf 128733)) (node (lf 128635) (lf 8388197859500080) (lf 128635) (lf 128635))) (node (node (lf 26147) (lf 32266313806) (lf 26147) (lf 26147)) (node (lf 101959) (lf 14527773057072) (lf 101959) (lf 101959)) (node (lf 30724709) (lf 26345506836) (lf 30724709) (lf 30724709)) (node (lf 202035) (lf 32004693096) (lf 202035) (lf 202035))) (node (node (lf 46487207) (lf 17068231524392) (lf 46487207) (lf 46487207)) (node (lf 31864494789) (lf 10188751906824) (lf 31864494789) (lf 31864494789)) (node (lf 62248651) (lf 8314941286140964) (lf 62248651) (lf 62248651)) (lf 197999)))) (node (node (node (node (lf 83589) (lf 214393) (lf 83589) (lf 83589)) (node (lf 16380783056038) (lf 6768205708162102) (lf 16380783056038) (lf 16380783056038)) (node (lf 32132931215) (lf 11425702497288) (lf 32132931215) (lf 32132931215)) (node (lf 32274499788) (lf 24739082276) (lf 32274499788) (lf 32274499788))) (node (node (lf 53302923) (lf 17068644167710) (lf 53302923) (lf 53302923)) (node (lf 94777) (lf 8739769926326344) (lf 94777) (lf 94777)) (node (lf 60951) (lf 6203738284902412) (lf 60951) (lf 60951)) (node (lf 125557) (lf 13079533877290) (lf 125557) (lf 125557))) (node (node (lf 79499) (lf 65073192) (lf 79499) (lf 79499)) (node (lf 66944695) (lf 29975199786) (lf 66944695) (lf 66944695)) (node (lf 115421) (lf 42015758) (lf 115421) (lf 115421)) (node (lf 13449173917023294) (lf 16379960391736) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 14103629349) (lf 17063668109342) (lf 14103629349) (lf 14103629349)) (node (lf 5911824443228325896) (lf 31733897276) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577927) (lf 16240655521834) (lf 27577927) (lf 27577927)) (lf 204101))) (node (node (node (lf 18094597) (lf 217471) (lf 18094597) (lf 18094597)) (node (lf 91699) (lf 7895892329801782) (lf 91699) (lf 91699)) (node (lf 13040392777) (lf 8174887233413128) (lf 13040392777) (lf 13040392777)) (node (lf 34288819919) (lf 8390120394250276) (lf 34288819919) (lf 34288819919))) (node (node (lf 41754247) (lf 13770118172736) (lf 41754247) (lf 41754247)) (node (lf 5660817894048293914) (lf 8742247048732768) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8670640303869078) (lf 11701117277196) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33353271) (lf 31183130666) (lf 33353271) (lf 33353271))) (node (node (lf 29569922196) (lf 28502960186) (lf 29569922196) (lf 29569922196)) (node (lf 25954181793) (lf 29973575716) (lf 25954181793) (lf 25954181793)) (node (lf 24202299619408) (lf 8316175283941390) (lf 24202299619408) (lf 24202299619408)) (node (lf 208131) (lf 14319978842172) (lf 208131) (lf 208131))) (node (node (lf 14107824649) (lf 8950045889560606) (lf 14107824649) (lf 14107824649)) (node (lf 8177645701663880) (lf 16798746208360) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16270021193) (lf 15967656661048) (lf 16270021193) (lf 16270021193)) (lf 211285))) (node (node (node (lf 10228231) (lf 51216448) (lf 10228231) (lf 10228231)) (node (lf 64317093) (lf 7895480549809210) (lf 64317093) (lf 64317093)) (node (lf 30253882057) (lf 7331424369671176) (lf 30253882057) (lf 30253882057)) (node (lf 15195755057) (lf 23665860646) (lf 15195755057) (lf 15195755057))) (node (node (lf 18702447680524) (lf 17069861826636) (lf 18702447680524) (lf 18702447680524)) (node (lf 17070651) (lf 15346491738124) (lf 17070651) (lf 17070651)) (node (lf 63069) (lf 12663189958668) (lf 63069) (lf 63069)) (node (lf 13237654827085880) (lf 15966568216624) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 7824008820896918) (lf 30117249096) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5840189336398889988) (lf 29975148586) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124647) (lf 16239310198804) (lf 124647) (lf 124647)) (node (lf 208165) (lf 27968708676) (lf 208165) (lf 208165))) (node (node (lf 28595725) (lf 17479207775272) (lf 28595725) (lf 28595725)) (node (lf 14651005509) (lf 6694669693491208) (lf 14651005509) (lf 14651005509)) (node (lf 17074703682788) (lf 60899432) (lf 17074703682788) (lf 17074703682788)) (lf 218465))) (node (node (node (lf 35982468) (lf 63014512) (lf 35982468) (lf 35982468)) (node (lf 8470160935) (lf 8458018995867712) (lf 8470160935) (lf 8470160935)) (node (lf 15725791765) (lf 6694807669316620) (lf 15725791765) (lf 15725791765)) (node (lf 32408720049) (lf 32792700966) (lf 32408720049) (lf 32408720049))) (node (node (lf 77335) (lf 27421874206) (lf 77335) (lf 77335)) (node (lf 50691771) (lf 15347297571854) (lf 50691771) (lf 50691771)) (node (lf 108235) (lf 25538100236) (lf 108235) (lf 108235)) (node (lf 63035) (lf 8600953361059888) (lf 63035) (lf 63035))) (node (node (lf 91811) (lf 32267886676) (lf 91811) (lf 91811)) (node (lf 5876288089845695494) (lf 16246162642992) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 28625445) (lf 12116681580580) (lf 28625445) (lf 28625445)) (node (lf 210231) (lf 32811575406) (lf 210231) (lf 210231))) (node (node (lf 50160295) (lf 15420031537192) (lf 50160295) (lf 50160295)) (node (lf 29715958413) (lf 12116138418184) (lf 29715958413) (lf 29715958413)) (node (lf 62772907) (lf 11704338502692) (lf 62772907) (lf 62772907)) (lf 207215)))) (node (node (node (node (lf 83591) (lf 201607) (lf 83591) (lf 83591)) (node (lf 90673) (lf 8949636793922614) (lf 90673) (lf 90673)) (node (lf 8389164252630158) (lf 6204150064894984) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17075330639) (lf 15964957603876) (lf 17075330639) (lf 17075330639))) (node (node (lf 20191749) (lf 32263430184) (lf 20191749) (lf 20191749)) (node (lf 16257413673) (lf 8459669337063496) (lf 16257413673) (lf 16257413673)) (node (lf 111303) (lf 7329638200133644) (lf 111303) (lf 111303)) (node (lf 31779413) (lf 16240641865770) (lf 31779413) (lf 31779413))) (node (node (lf 49102491) (lf 26891292726) (lf 49102491) (lf 49102491)) (node (lf 98881) (lf 55394364) (lf 98881) (lf 98881)) (node (lf 49759) (lf 22048950286) (lf 49759) (lf 49759)) (node (lf 34291441343) (lf 27965562936) (lf 34291441343) (lf 34291441343))) (node (node (lf 7661178377) (lf 7049402587835422) (lf 7661178377) (lf 7661178377)) (node (lf 28104298121) (lf 48700) (lf 28104298121) (lf 28104298121)) (node (lf 64869095) (lf 12668048011312) (lf 64869095) (lf 64869095)) (lf 214345))) (node (node (node (lf 37032581) (lf 51199006) (lf 37032581) (lf 37032581)) (node (lf 49114803) (lf 8741141899952182) (lf 49114803) (lf 49114803)) (node (lf 25469517) (lf 12662653087752) (lf 25469517) (lf 25469517)) (node (lf 66969323) (lf 6204154091426854) (lf 66969323) (lf 66969323))) (node (node (lf 3938825) (lf 16518897262656) (lf 3938825) (lf 3938825)) (node (lf 33738815155) (lf 15346759126024) (lf 33738815155) (lf 33738815155)) (node (lf 31765077) (lf 8315212942824460) (lf 31765077) (lf 31765077)) (node (lf 65400503) (lf 32793749546) (lf 65400503) (lf 65400503))) (node (node (lf 81439) (lf 34140126266) (lf 81439) (lf 81439)) (node (lf 25953923232) (lf 16247770109988) (lf 25953923232) (lf 25953923232)) (node (lf 7931769028452512) (lf 15962004813838) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 213265) (lf 16245742149692) (lf 213265) (lf 213265))) (node (node (lf 49108619) (lf 8458014432464926) (lf 49108619) (lf 49108619)) (node (lf 28089931) (lf 16799283079276) (lf 28089931) (lf 28089931)) (node (lf 6489413298765219912) (lf 27959271484) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 218453))) (node (node (node (lf 43848327) (lf 53560908) (lf 43848327) (lf 43848327)) (node (lf 64320149) (lf 8458842824288314) (lf 64320149) (lf 64320149)) (node (lf 15421268400328) (lf 27952979976) (lf 15421268400328) (lf 15421268400328)) (node (lf 15195218481) (lf 8316178505166886) (lf 15195218481) (lf 15195218481))) (node (node (lf 39660179) (lf 17070935568468) (lf 39660179) (lf 39660179)) (node (lf 8740697655) (lf 15348102357004) (lf 8740697655) (lf 8740697655)) (node (lf 42523) (lf 8316175015505932) (lf 42523) (lf 42523)) (node (lf 33484559033) (lf 46168112) (lf 33484559033) (lf 33484559033))) (node (node (lf 50676383) (lf 27702369356) (lf 50676383) (lf 50676383)) (node (lf 28641168005) (lf 16247771682858) (lf 28641168005) (lf 28641168005)) (node (lf 120515) (lf 11702191019028) (lf 120515) (lf 120515)) (node (lf 204071) (lf 8389851421921360) (lf 204071) (lf 204071))) (node (node (lf 16015885) (lf 14593515615272) (lf 16015885) (lf 16015885)) (node (lf 5984586550283113540) (lf 18826139656) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17074703681736) (lf 62472302) (lf 17074703681736) (lf 17074703681736)) (lf 200035))) (node (node (node (lf 52499078) (lf 65111672) (lf 52499078) (lf 52499078)) (node (lf 5588619561848556566) (lf 7895343916161088) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 8600134121530564) (lf 10189288777740) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16593399697584) (lf 7330466860392490) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 41758355) (lf 32253730846) (lf 41758355) (lf 41758355)) (node (lf 25954184863) (lf 16246153730062) (lf 25954184863) (lf 25954184863)) (node (lf 104091) (lf 8177086793555980) (lf 104091) (lf 104091)) (node (lf 66975419) (lf 31721576496) (lf 66975419) (lf 66975419))) (node (node (lf 60115589) (lf 33344778336) (lf 60115589) (lf 60115589)) (node (lf 60661447) (lf 55402544) (lf 60661447) (lf 60661447)) (node (lf 64344805) (lf 14315704852516) (lf 64344805) (lf 64344805)) (lf 210235)) (node (node (lf 62750385) (lf 17069842143272) (lf 62750385) (lf 62750385)) (node (lf 7754883078391948) (lf 42012680) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 121453) (lf 8315216164049956) (lf 121453) (lf 121453)) (lf 215409)))) (node (node (node (node (lf 99979) (lf 215421) (lf 99979) (lf 99979)) (node (lf 33329) (lf 7191380249055286) (lf 33329) (lf 33329)) (node (lf 13040393805) (lf 7330049980126216) (lf 13040393805) (lf 13040393805)) (node (lf 12885191691914318) (lf 8316590553594916) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 27417449604) (lf 15419383005238) (lf 27417449604) (lf 27417449604)) (node (lf 33470902967) (lf 8458432923343948) (lf 33470902967) (lf 33470902967)) (node (lf 126675) (lf 22048425996) (lf 126675) (lf 126675)) (node (lf 64349909) (lf 25545964586) (lf 64349909) (lf 64349909))) (node (node (lf 42284685) (lf 30112530486) (lf 42284685) (lf 42284685)) (node (lf 8740172337) (lf 82003) (lf 8740172337) (lf 8740172337)) (node (lf 115423) (lf 7330050785432590) (lf 115423) (lf 115423)) (node (lf 17556546632894) (lf 31992110136) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 6587435529) (lf 8456777481874462) (lf 6587435529) (lf 6587435529)) (node (lf 31325522569) (lf 58555454) (lf 31325522569) (lf 31325522569)) (node (lf 62770855) (lf 15966582919216) (lf 62770855) (lf 62770855)) (lf 216397))) (node (node (node (lf 39131781) (lf 47793718) (lf 39131781) (lf 39131781)) (node (lf 63796915) (lf 7261199774810170) (lf 63796915) (lf 63796915)) (node (lf 29663817) (lf 13074970474504) (lf 29663817) (lf 29663817)) (node (lf 62770895) (lf 22860551206) (lf 62770895) (lf 62770895))) (node (node (lf 21241353) (lf 14045667956808) (lf 21241353) (lf 21241353)) (node (lf 33737762475) (lf 15972884860936) (lf 33737762475) (lf 33737762475)) (node (lf 59093717) (lf 7330462833860620) (lf 59093717) (lf 59093717)) (node (lf 66973367) (lf 12668021796912) (lf 66973367) (lf 66973367))) (node (node (lf 10069198377858070) (lf 28504533056) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 36419) (lf 28363487270) (lf 36419) (lf 36419)) (node (lf 54885) (lf 25538624526) (lf 54885) (lf 54885)) (node (lf 210207) (lf 60870716) (lf 210207) (lf 210207))) (node (node (lf 16015915) (lf 8951007962242078) (lf 16015915) (lf 16015915)) (node (lf 53843595) (lf 64071284) (lf 53843595) (lf 53843595)) (node (lf 33483510503) (lf 81980) (lf 33483510503) (lf 33483510503)) (lf 210267))) (node (node (node (lf 52240007) (lf 54041667) (lf 52240007) (lf 52240007)) (node (lf 32797451412) (lf 8952248670928954) (lf 32797451412) (lf 32797451412)) (node (lf 16522794080456) (lf 31979527176) (lf 16522794080456) (lf 16522794080456)) (node (lf 12955628752379952) (lf 16789862905894) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 76309) (lf 17484863044704) (lf 76309) (lf 76309)) (node (lf 17062723127) (lf 29967284236) (lf 17062723127) (lf 17062723127)) (node (lf 6237280849675981850) (lf 14312462645260) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17144231342264) (lf 8176266991667248) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 30115185310) (lf 33339535436) (lf 30115185310) (lf 30115185310)) (node (lf 7473132551373956) (lf 28366108720) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 100003) (lf 13076581087252) (lf 100003) (lf 100003)) (node (lf 203051) (lf 31998401616) (lf 203051) (lf 203051))) (node (node (lf 28604965) (lf 14182002491432) (lf 28604965) (lf 28604965)) (node (lf 5984586550283110412) (lf 9776435043336) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 29152843) (lf 6485353923890212) (lf 29152843) (lf 29152843)) (lf 199017))) (node (node (node (lf 11278859) (lf 66684542) (lf 11278859) (lf 11278859)) (node (lf 33201943223) (lf 8458431312731200) (lf 33201943223) (lf 33201943223)) (node (lf 8600133718083732) (lf 12665895284748) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16593130201264) (lf 23666909226) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 48049799) (lf 48788520) (lf 48049799) (lf 48049799)) (node (lf 34276212383) (lf 58530830) (lf 34276212383) (lf 34276212383)) (node (lf 25475669) (lf 31175266316) (lf 25475669) (lf 25475669)) (node (lf 30726717) (lf 46692402) (lf 30726717) (lf 30726717))) (node (node (lf 10351222038742022) (lf 34156379256) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 102985) (lf 28368205880) (lf 102985) (lf 102985)) (node (lf 62245573) (lf 12116950016038) (lf 62245573) (lf 62245573)) (lf 213313)) (node (node (lf 62740135) (lf 17070110579752) (lf 62740135) (lf 62740135)) (node (lf 8318658068973708) (lf 6485212726839304) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 55885) (lf 7330466055086116) (lf 55885) (lf 55885)) (lf 212339))))) (node (node (node (node (node (lf 69253) (lf 203659) (lf 69253) (lf 69253)) (node (lf 62750375) (lf 17484844941352) (lf 62750375) (lf 62750375)) (node (lf 6020685853485732878) (lf 5992768952880136) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16524545476812) (lf 7331015810904100) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 53287563) (lf 14594742986782) (lf 53287563) (lf 53287563)) (node (lf 8668024526163094) (lf 7262026287585352) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 42519) (lf 42014732) (lf 42519) (lf 42519)) (node (lf 64349875) (lf 8175441552633898) (lf 64349875) (lf 64349875))) (node (node (lf 15482395) (lf 55617576) (lf 15482395) (lf 15482395)) (node (lf 66944699) (lf 28363014180) (lf 66944699) (lf 66944699)) (node (lf 47693) (lf 12116139991054) (lf 47693) (lf 47693)) (node (lf 26128998774844) (lf 14318368225336) (lf 26128998774844) (lf 26128998774844))) (node (node (lf 6587436581) (lf 14177439076382) (lf 6587436581) (lf 6587436581)) (node (lf 14112033289) (lf 31193878588) (lf 14112033289) (lf 14112033289)) (node (lf 8601235784829092) (lf 22858987562) (lf 8601235784829092) (lf 8601235784829092)) (lf 198981))) (node (node (node (lf 9703941) (lf 211867) (lf 9703941) (lf 9703941)) (node (lf 29655601) (lf 7895480012938294) (lf 29655601) (lf 29655601)) (node (lf 15192072783) (lf 12112897269768) (lf 15192072783) (lf 15192072783)) (node (lf 34288819943) (lf 27960320036) (lf 34288819943) (lf 34288819943))) (node (node (lf 41754251) (lf 16518895689786) (lf 41754251) (lf 41754251)) (node (lf 8471737899) (lf 8952251355283534) (lf 8471737899) (lf 8471737899)) (node (lf 126663) (lf 22316862476) (lf 126663) (lf 126663)) (node (lf 126583) (lf 8317828309491754) (lf 126583) (lf 126583))) (node (node (lf 58010253) (lf 26892341306) (lf 58010253) (lf 58010253)) (node (lf 21998972465200) (lf 14523474927652) (lf 21998972465200) (lf 21998972465200)) (node (lf 12391577405141072) (lf 23659569166) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 205711) (lf 16243326221372) (lf 205711) (lf 205711))) (node (node (lf 7663276553) (lf 7894102402167838) (lf 7663276553) (lf 7663276553)) (node (lf 7614145052117128) (lf 58564688) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16270021223) (lf 46743602) (lf 16270021223) (lf 16270021223)) (lf 215375))) (node (node (node (lf 51726981) (lf 48793146) (lf 51726981) (lf 51726981)) (node (lf 48588437) (lf 7895343110854714) (lf 48588437) (lf 48588437)) (node (lf 30253883081) (lf 16373517940744) (lf 30253883081) (lf 30253883081)) (node (lf 15195757137) (lf 8174891259944998) (lf 15195757137) (lf 15195757137))) (node (node (lf 21258761) (lf 14595960645708) (lf 21258761) (lf 21258761)) (node (lf 17205014647962) (lf 15343538936844) (lf 17205014647962) (lf 17205014647962)) (node (lf 65385161) (lf 23659044876) (lf 65385161) (lf 65385161)) (node (lf 13237654830239832) (lf 13080339183664) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 25677872791) (lf 27432884296) (lf 25677872791) (lf 25677872791)) (node (lf 11428729413) (lf 58543142) (lf 11428729413) (lf 11428729413)) (node (lf 117443) (lf 31712663566) (lf 117443) (lf 117443)) (node (lf 220447) (lf 64022588) (lf 220447) (lf 220447))) (node (node (lf 28595749) (lf 14180660309032) (lf 28595749) (lf 28595749)) (node (lf 105037) (lf 6202088480577544) (lf 105037) (lf 105037)) (node (lf 33481411273) (lf 16245755795536) (lf 33481411273) (lf 33481411273)) (lf 213345))) (node (node (node (lf 19141127) (lf 62971939) (lf 19141127) (lf 19141127)) (node (lf 8470687283) (lf 7261750335934528) (lf 8470687283) (lf 8470687283)) (node (lf 124627) (lf 6202226456402956) (lf 124627) (lf 124627)) (node (lf 32409244337) (lf 8319477040074790) (lf 32409244337) (lf 32409244337))) (node (node (lf 76421) (lf 25005945886) (lf 76421) (lf 76421)) (node (lf 17062194719) (lf 29972569102) (lf 17062194719) (lf 17062194719)) (node (lf 113307) (lf 36730892) (lf 113307) (lf 113307)) (node (lf 65147) (lf 27963465776) (lf 65147) (lf 65147))) (node (node (lf 84643) (lf 33340059726) (lf 84643) (lf 84643)) (node (lf 20746823) (lf 15352406777904) (lf 20746823) (lf 20746823)) (node (lf 27576901) (lf 31714236436) (lf 27576901) (lf 27576901)) (node (lf 205107) (lf 32810002536) (lf 205107) (lf 205107))) (node (node (lf 50160299) (lf 17480549957672) (lf 50160299) (lf 50160299)) (node (lf 28105345677) (lf 19899885576) (lf 28105345677) (lf 28105345677)) (node (lf 62248619) (lf 22323153956) (lf 62248619) (lf 62248619)) (lf 201071)))) (node (node (node (node (lf 99973) (lf 215971) (lf 99973) (lf 99973)) (node (lf 16378902432910) (lf 7260786921075766) (lf 16378902432910) (lf 16378902432910)) (node (lf 8389164252632262) (lf 8174200038640648) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 122479) (lf 13078728570916) (lf 122479) (lf 122479))) (node (node (lf 7118946179815563) (lf 17480961031198) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8739122729) (lf 8458432386473032) (lf 8739122729) (lf 8739122729)) (node (lf 6165082517612825622) (lf 6485213263710220) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31779443) (lf 13491852310570) (lf 31779443) (lf 31779443))) (node (node (lf 95899) (lf 66649128) (lf 95899) (lf 95899)) (node (lf 34275683999) (lf 28366159920) (lf 34275683999) (lf 34275683999)) (node (lf 58043085) (lf 5992632319232014) (lf 58043085) (lf 58043085)) (node (lf 13449173914926142) (lf 48265272) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 7663276583) (lf 17475986542622) (lf 7663276583) (lf 7663276583)) (node (lf 5912387943877872648) (lf 32804497468) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27577895) (lf 16790411339818) (lf 27577895) (lf 27577895)) (lf 206149))) (node (node (node (lf 9710085) (lf 219519) (lf 9710085) (lf 9710085)) (node (lf 10770410849977362) (lf 8740317266225206) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 15187876425) (lf 8315624722817032) (lf 15187876425) (lf 15187876425)) (node (lf 66970351) (lf 31718430756) (lf 66970351) (lf 66970351))) (node (node (lf 54337159) (lf 14044996081728) (lf 54337159) (lf 54337159)) (node (lf 5660817756472759322) (lf 8953903038656608) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 111193) (lf 6696731814679564) (lf 111193) (lf 111193)) (node (lf 65400563) (lf 8601227433662506) (lf 65400563) (lf 65400563))) (node (node (lf 29569922188) (lf 30113579066) (lf 29569922188) (lf 29569922188)) (node (lf 25952608929) (lf 15971281588260) (lf 25952608929) (lf 25952608929)) (node (lf 24202299617360) (lf 24733315086) (lf 24202299617360) (lf 24202299617360)) (node (lf 209815) (lf 15969252575292) (lf 209815) (lf 209815))) (node (node (lf 87595) (lf 7191377027829790) (lf 87595) (lf 87595)) (node (lf 8177645701662856) (lf 60925544) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16270021161) (lf 16242534570040) (lf 16270021161) (lf 16270021161)) (lf 212309))) (node (node (node (lf 10231303) (lf 52465699) (lf 10231303) (lf 10231303)) (node (lf 64317077) (lf 8458430507424826) (lf 64317077) (lf 64317077)) (node (lf 32401365705) (lf 8316586795498504) (lf 32401365705) (lf 32401365705)) (node (lf 15195742769) (lf 12666679619622) (lf 15195742769) (lf 15195742769))) (node (node (lf 18702447680520) (lf 17482178690124) (lf 18702447680520) (lf 18702447680520)) (node (lf 31291) (lf 14522126453772) (lf 31291) (lf 31291)) (node (lf 47643) (lf 6908800121466892) (lf 47643) (lf 47643)) (node (lf 13237654558650424) (lf 16241447172144) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 7824008820896910) (lf 32264740936) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 5840189336935760900) (lf 15352405205034) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 118467) (lf 42018836) (lf 118467) (lf 118467)) (node (lf 197927) (lf 8390124689217604) (lf 197927) (lf 197927))) (node (node (lf 16015909) (lf 13219120837672) (lf 16015909) (lf 16015909)) (node (lf 10891856397) (lf 7327988395808776) (lf 10891856397) (lf 10891856397)) (node (lf 16524007557320) (lf 16386952846444) (lf 16524007557320) (lf 16524007557320)) (lf 220075))) (node (node (node (lf 26879528068) (lf 65073187) (lf 26879528068) (lf 26879528068)) (node (lf 8470154775) (lf 8739493974675520) (lf 8470154775) (lf 8470154775)) (node (lf 6128983214411523140) (lf 7328126371634188) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32408707761) (lf 6486041923969066) (lf 32408707761) (lf 32408707761))) (node (node (lf 8138259) (lf 27690310686) (lf 8138259) (lf 8138259)) (node (lf 25954186911) (lf 15349176627214) (lf 25954186911) (lf 25954186911)) (node (lf 128723) (lf 7331837223405580) (lf 128723) (lf 128723)) (node (lf 33355323) (lf 31184703536) (lf 33355323) (lf 33355323))) (node (node (lf 84517) (lf 33341632596) (lf 84517) (lf 84517)) (node (lf 54366919) (lf 16247773255728) (lf 54366919) (lf 54366919)) (node (lf 30722629) (lf 12666437398564) (lf 30722629) (lf 30722629)) (lf 214327)) (node (node (lf 46485135) (lf 17481623703592) (lf 46485135) (lf 46485135)) (node (lf 31863442061) (lf 12665894236168) (lf 31863442061) (lf 31863442061)) (node (lf 65918635) (lf 6696735035905060) (lf 65918635) (lf 65918635)) (lf 209263)))) (node (node (node (node (lf 99975) (lf 211325) (lf 99975) (lf 99975)) (node (lf 17064489) (lf 7261199237939254) (lf 17064489) (lf 17064489)) (node (lf 8389164117101710) (lf 6485625043702792) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17074802255) (lf 16239836559396) (lf 17074802255) (lf 17074802255))) (node (node (lf 39437) (lf 33337176104) (lf 39437) (lf 39437)) (node (lf 21449081646120) (lf 8741144315871304) (lf 21449081646120) (lf 21449081646120)) (node (lf 126681) (lf 8174063136557068) (lf 126681) (lf 126681)) (node (lf 30722645) (lf 16790399776810) (lf 30722645) (lf 30722645))) (node (node (lf 49100435) (lf 27428165686) (lf 49100435) (lf 49100435)) (node (lf 8740698681) (lf 58540092) (lf 8740698681) (lf 8740698681)) (node (lf 48719) (lf 11426507803662) (lf 48719) (lf 48719)) (node (lf 17557085609182) (lf 31186800696) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 14107824679) (lf 7260508821941278) (lf 14107824679) (lf 14107824679)) (node (lf 31325523593) (lf 114236) (lf 31325523593) (lf 31325523593)) (node (lf 61198023) (lf 23664293936) (lf 61198023) (lf 61198023)) (lf 218441))) (node (node (node (lf 39129733) (lf 83496) (lf 39129733) (lf 39129733)) (node (lf 48064147) (lf 8952248134058038) (lf 48064147) (lf 48064147)) (node (lf 29663821) (lf 8175436989231112) (lf 29663821) (lf 29663821)) (node (lf 62772943) (lf 11704606938150) (lf 62772943) (lf 62772943))) (node (node (lf 12852749) (lf 17068653080640) (lf 12852749) (lf 12852749)) (node (lf 25684694683) (lf 15347295998984) (lf 25684694683) (lf 25684694683)) (node (lf 25473609) (lf 22853735436) (lf 25473609) (lf 25473609)) (node (lf 66973427) (lf 12255704933424) (lf 66973427) (lf 66973427))) (node (node (lf 8463857175) (lf 26893914176) (lf 8463857175) (lf 8463857175)) (node (lf 25953919136) (lf 55396388) (lf 25953919136) (lf 25953919136)) (node (lf 15491736383648) (lf 16236883769358) (lf 15491736383648) (lf 15491736383648)) (node (lf 220433) (lf 16795500060732) (lf 220433) (lf 220433))) (node (node (lf 61699755) (lf 8739489411272734) (lf 61699755) (lf 61699755)) (node (lf 20747787) (lf 61974124) (lf 20747787) (lf 20747787)) (node (lf 6489413298765219880) (lf 31180509244) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 210263))) (node (node (node (lf 52236935) (lf 53577292) (lf 52236935) (lf 52236935)) (node (lf 64309909) (lf 8740317803096122) (lf 64309909) (lf 64309909)) (node (lf 16520780028104) (lf 8319473013542920) (lf 16520780028104) (lf 16520780028104)) (node (lf 15194169905) (lf 24739606566) (lf 15194169905) (lf 15194169905))) (node (node (lf 47000211) (lf 17483252431956) (lf 47000211) (lf 47000211)) (node (lf 8740697631) (lf 14523737072652) (lf 8740697631) (lf 8740697631)) (node (lf 63051) (lf 24732790796) (lf 63051) (lf 63051)) (node (lf 33481405113) (lf 8316592164207664) (lf 33481405113) (lf 33481405113))) (node (node (lf 59064991) (lf 28507678796) (lf 59064991) (lf 59064991)) (node (lf 30791801541) (lf 16385210637354) (lf 30791801541) (lf 30791801541)) (node (lf 120483) (lf 12114507882516) (lf 120483) (lf 120483)) (node (lf 207143) (lf 31193092176) (lf 207143) (lf 207143))) (node (node (lf 28604977) (lf 17479744648232) (lf 28604977) (lf 28604977)) (node (lf 5984022775292528652) (lf 11014210853896) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 120427) (lf 64045172) (lf 120427) (lf 120427)) (lf 202083))) (node (node (node (lf 52499076) (lf 66649123) (lf 52499076) (lf 52499076)) (node (lf 24878343847) (lf 8739768852584512) (lf 24878343847) (lf 24878343847)) (node (lf 7755433910044820) (lf 11291505739788) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 8495820645179568) (lf 8174891796815914) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 48049811) (lf 33327476766) (lf 48049811) (lf 48049811)) (node (lf 34276212407) (lf 16247764342798) (lf 34276212407) (lf 34276212407)) (node (lf 128667) (lf 8317824282959884) (lf 128667) (lf 128667)) (node (lf 65922747) (lf 31990012976) (lf 65922747) (lf 65922747))) (node (node (lf 30644978820) (lf 34150087776) (lf 30644978820) (lf 30644978820)) (node (lf 54365831) (lf 58548272) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 15964972306468) (lf 61196997) (lf 61196997)) (lf 203071)) (node (node (lf 62743183) (lf 17482160576552) (lf 62743183) (lf 62743183)) (node (lf 8317833031813260) (lf 5851894024521736) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29678157) (lf 22860026916) (lf 29678157) (lf 29678157)) (lf 216433)))) (node (node (node (node (lf 83603) (lf 217469) (lf 83603) (lf 83603)) (node (lf 29655601) (lf 8458017653690422) (lf 29655601) (lf 29655601)) (node (lf 21274189) (lf 8174474916549640) (lf 21274189) (lf 21274189)) (node (lf 12886153764588622) (lf 25544391716) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 73231) (lf 16518894641206) (lf 73231) (lf 73231)) (node (lf 65372857) (lf 8459669873934412) (lf 65372857) (lf 65372857)) (node (lf 108183) (lf 5992769489751052) (lf 108183) (lf 108183)) (node (lf 65399525) (lf 7331841249937450) (lf 65399525) (lf 65399525))) (node (node (lf 40708749) (lf 32260022326) (lf 40708749) (lf 40708749)) (node (lf 11263474171670576) (lf 114336) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 114383) (lf 8174475721856014) (lf 114383) (lf 114383)) (node (lf 8989227831901374) (lf 32797419576) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 14105727525) (lf 8949358694788126) (lf 14105727525) (lf 14105727525)) (node (lf 29180138121) (lf 16246167885892) (lf 29180138121) (lf 29180138121)) (node (lf 64868007) (lf 16241460828208) (lf 64868007) (lf 64868007)) (lf 218445))) (node (node (node (lf 43326085) (lf 47744566) (lf 43326085) (lf 43326085)) (node (lf 25146779283) (lf 7894518477127738) (lf 25146779283) (lf 25146779283)) (node (lf 29672017) (lf 13487288907784) (lf 29672017) (lf 29672017)) (node (lf 66969295) (lf 6274935152992294) (lf 66969295) (lf 66969295))) (node (node (lf 21258767) (lf 14595423774792) (lf 21258767) (lf 21258767)) (node (lf 13081846043802) (lf 16246152157192) (lf 13081846043802) (lf 13081846043802)) (node (lf 56994505) (lf 8174887770284044) (lf 56994505) (lf 56994505)) (node (lf 64868023) (lf 7331017421516848) (lf 64868023) (lf 64868023))) (node (node (lf 10069198377858062) (lf 30115151936) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 101059) (lf 29974100006) (lf 101059) (lf 101059)) (node (lf 6381115388755739682) (lf 8317824551395342) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 213279) (lf 16386939738172) (lf 213279) (lf 213279))) (node (node (lf 12867085) (lf 8951420279105566) (lf 12867085) (lf 12867085)) (node (lf 61710027) (lf 64077428) (lf 61710027) (lf 61710027)) (node (lf 32407670473) (lf 15968461967422) (lf 32407670473) (lf 32407670473)) (lf 212315))) (node (node (node (lf 43855495) (lf 54101582) (lf 43855495) (lf 43855495)) (node (lf 16792295131284) (lf 8742241948459066) (lf 16792295131284) (lf 16792295131284)) (node (lf 43603) (lf 32784836616) (lf 43603) (lf 43603)) (node (lf 32409246441) (lf 43546662) (lf 32409246441) (lf 32409246441))) (node (node (lf 37049607172) (lf 17074693664880) (lf 37049607172) (lf 37049607172)) (node (lf 17062723103) (lf 16246153205772) (lf 17062723103) (lf 17062723103)) (node (lf 114397) (lf 15961736378380) (lf 114397) (lf 114397)) (node (lf 8777846451450040) (lf 26352846896) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 18979) (lf 34144844876) (lf 18979) (lf 18979)) (node (lf 8036082504795268) (lf 29976721456) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8530729332999330) (lf 13488899520532) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 204075) (lf 8390129521055848) (lf 204075) (lf 204075))) (node (node (lf 28592653) (lf 14594320924712) (lf 28592653) (lf 28592653)) (node (lf 28105348749) (lf 6694807132445704) (lf 28105348749) (lf 28105348749)) (node (lf 29152811) (lf 11429460593700) (lf 29152811) (lf 29152811)) (lf 201065))) (node (node (node (lf 11279883) (lf 13425303909406) (lf 11279883) (lf 11279883)) (node (lf 33200369319) (lf 8739906291539008) (lf 33200369319) (lf 33200369319)) (node (lf 45639) (lf 21511567372) (lf 45639) (lf 45639)) (node (lf 124531) (lf 8315766725174314) (lf 124531) (lf 124531))) (node (node (lf 12528190825606) (lf 50364456) (lf 12528190825606) (lf 12528190825606)) (node (lf 50165431) (lf 14523470733332) (lf 50165431) (lf 50165431)) (node (lf 25475661) (lf 8390117173024780) (lf 25475661) (lf 25475661)) (node (lf 26129806186588) (lf 8316592432643122) (lf 26129806186588) (lf 26129806186588))) (node (node (lf 48057991) (lf 12803044298782) (lf 48057991) (lf 48057991)) (node (lf 10890808901) (lf 16246164740152) (lf 10890808901) (lf 10890808901)) (node (lf 62245541) (lf 12666705834022) (lf 62245541) (lf 62245541)) (lf 215361)) (node (node (lf 50157199) (lf 17482429013032) (lf 50157199) (lf 50157199)) (node (lf 106063) (lf 11288263542792) (lf 106063) (lf 106063)) (node (lf 32408721101) (lf 8174890991509540) (lf 32408721101) (lf 32408721101)) (lf 214387))))) (node (node (node (node (node (lf 71301) (lf 211321) (lf 71301) (lf 71301)) (node (lf 62750351) (lf 17074673999912) (lf 62750351) (lf 62750351)) (node (lf 6020685853485730830) (lf 6203875186985992) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32274502860) (lf 8175440747327524) (lf 32274502860) (lf 32274502860))) (node (node (lf 44899979) (lf 15419376713758) (lf 44899979) (lf 44899979)) (node (lf 8668436978551958) (lf 7895344989902920) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 60999) (lf 5851894561392652) (lf 60999) (lf 60999)) (node (lf 65922739) (lf 8316179042037802) (lf 65922739) (lf 65922739))) (node (node (lf 81563) (lf 58769448) (lf 81563) (lf 81563)) (node (lf 34275686047) (lf 29973626916) (lf 34275686047) (lf 34275686047)) (node (lf 59095765) (lf 14315163262990) (lf 59095765) (lf 59095765)) (node (lf 130687) (lf 15967641958456) (lf 130687) (lf 130687))) (node (node (lf 7661178405) (lf 15414394376222) (lf 7661178405) (lf 7661178405)) (node (lf 14114132489) (lf 31197024316) (lf 14114132489) (lf 14114132489)) (node (lf 118375) (lf 14316510158890) (lf 118375) (lf 118375)) (lf 200005))) (node (node (node (lf 18092549) (lf 213375) (lf 18092549) (lf 18092549)) (node (lf 63275697) (lf 8458429970553910) (lf 63275697) (lf 63275697)) (node (lf 25469519) (lf 6908249828777992) (lf 25469519) (lf 25469519)) (node (lf 32409243343) (lf 8319476771639332) (lf 32409243343) (lf 32409243343))) (node (node (lf 27824823947) (lf 17068651507770) (lf 27824823947) (lf 27824823947)) (node (lf 8202774059) (lf 8953900622737486) (lf 8202774059) (lf 8202774059)) (node (lf 102039) (lf 6204150601765900) (lf 102039) (lf 102039)) (node (lf 33354359) (lf 27961892906) (lf 33354359) (lf 33354359))) (node (node (lf 21515282572) (lf 27429214266) (lf 21515282572) (lf 21515282572)) (node (lf 25954185905) (lf 15348108648484) (lf 25954185905) (lf 25954185905)) (node (lf 12391577405141072) (lf 23928005646) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 206083) (lf 16793084132412) (lf 206083) (lf 206083))) (node (node (lf 14107828777) (lf 8949633572697118) (lf 14107828777) (lf 14107828777)) (node (lf 8177095005538440) (lf 16248990390376) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16270021221) (lf 24738035768) (lf 16270021221) (lf 16270021221)) (lf 216399))) (node (node (node (lf 69127) (lf 51213370) (lf 69127) (lf 69127)) (node (lf 64320179) (lf 8458293068470330) (lf 64320179) (lf 64320179)) (node (lf 32401366729) (lf 16785836374024) (lf 32401366729) (lf 32401366729)) (node (lf 15195757105) (lf 8315628749348902) (lf 15195757105) (lf 15195757105))) (node (node (lf 18702438766600) (lf 15420594372684) (lf 18702438766600) (lf 18702438766600)) (node (lf 8809174868251802) (lf 29972568076) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 17072551995592) (lf 12250873095180) (lf 17072551995592) (lf 17072551995592)) (node (lf 13237654830239800) (lf 13492657616944) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 25677872783) (lf 27701320776) (lf 25677872783) (lf 25677872783)) (node (lf 13578312261) (lf 15348110221354) (lf 13578312261) (lf 13578312261)) (node (lf 117411) (lf 32786409486) (lf 117411) (lf 117411)) (node (lf 198949) (lf 27967135806) (lf 198949) (lf 198949))) (node (node (lf 16012813) (lf 15417615608872) (lf 16012813) (lf 16012813)) (node (lf 14651005515) (lf 6483563459385352) (lf 14651005515) (lf 14651005515)) (node (lf 33483510473) (lf 54607952) (lf 33483510473) (lf 33483510473)) (lf 215393))) (node (node (node (lf 19141125) (lf 62998128) (lf 19141125) (lf 19141125)) (node (lf 7664854567) (lf 7472856570040384) (lf 7664854567) (lf 7664854567)) (node (lf 108179) (lf 6483701435210764) (lf 108179) (lf 108179)) (node (lf 32409232049) (lf 8601226896791590) (lf 32409232049) (lf 32409232049))) (node (node (lf 55913093) (lf 25811255326) (lf 55913093) (lf 55913093)) (node (lf 11197297584796726) (lf 15346492262414) (lf 11197297584796726) (lf 11197297584796726)) (node (lf 128735) (lf 7331424906542092) (lf 128735) (lf 128735)) (node (lf 63091) (lf 8319478382252080) (lf 63091) (lf 63091))) (node (node (lf 85667) (lf 34145369166) (lf 85667) (lf 85667)) (node (lf 27041351) (lf 15971284734000) (lf 27041351) (lf 27041351)) (node (lf 27576869) (lf 11429486808100) (lf 27576869) (lf 27576869)) (node (lf 207155) (lf 32005741676) (lf 207155) (lf 207155))) (node (node (lf 46487183) (lf 14045636759592) (lf 46487183) (lf 46487183)) (node (lf 29717011085) (lf 11291504691208) (lf 29717011085) (lf 29717011085)) (node (lf 65920747) (lf 6204153822991396) (lf 65920747) (lf 65920747)) (lf 203119)))) (node (node (node (node (lf 71303) (lf 219513) (lf 71303) (lf 71303)) (node (lf 16380783053966) (lf 7894105623393334) (lf 16380783053966) (lf 16380783053966)) (node (lf 7825252091006094) (lf 8314937528044552) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195756111) (lf 13491047004196) (lf 15195756111) (lf 15195756111))) (node (node (lf 72205) (lf 26220194856) (lf 72205) (lf 72205)) (node (lf 16257413687) (lf 8951013599386696) (lf 16257413687) (lf 16257413687)) (node (lf 111315) (lf 11288800413708) (lf 111315) (lf 111315)) (node (lf 30729813) (lf 14316489177130) (lf 30729813) (lf 30729813))) (node (node (lf 41760403) (lf 25012237366) (lf 41760403) (lf 41760403)) (node (lf 66944671) (lf 29976772656) (lf 66944671) (lf 66944671)) (node (lf 113365) (lf 11289068849166) (lf 113365) (lf 113365)) (node (lf 13449173378055230) (lf 26354944056) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 6587436553) (lf 6556821374921758) (lf 6587436553) (lf 6587436553)) (node (lf 31325523653) (lf 42556) (lf 31325523653) (lf 31325523653)) (node (lf 29150759) (lf 44646442) (lf 29150759) (lf 29150759)) (lf 209221))) (node (node (node (lf 18098693) (lf 221567) (lf 18098693) (lf 18098693)) (node (lf 10774259678340642) (lf 8951423500331062) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 21273161) (lf 8385993467518984) (lf 21273161) (lf 21273161)) (node (lf 63299279) (lf 31986867236) (lf 63299279) (lf 63299279))) (node (node (lf 54345359) (lf 14594751899712) (lf 54345359) (lf 54345359)) (node (lf 25684698795) (lf 8953905186140272) (lf 25684698795) (lf 25684698795)) (node (lf 25473621) (lf 7330050516997132) (lf 25473621) (lf 25473621)) (node (lf 66974455) (lf 31720003626) (lf 66974455) (lf 66974455))) (node (node (lf 29568346252) (lf 32261070906) (lf 29568346252) (lf 29568346252)) (node (lf 13288408703136) (lf 15972892200996) (lf 13288408703136) (lf 13288408703136)) (node (lf 30255981217) (lf 13488094214158) (lf 30255981217) (lf 30255981217)) (node (lf 206095) (lf 51415100) (lf 206095) (lf 206095))) (node (node (lf 15488523) (lf 7261745772531742) (lf 15488523) (lf 15488523)) (node (lf 104011) (lf 60931688) (lf 104011) (lf 104011)) (node (lf 15194165801) (lf 48316472) (lf 15194165801) (lf 15194165801)) (lf 214357))) (node (node (node (lf 37556871) (lf 52465731) (lf 37556871) (lf 37556871)) (node (lf 48581269) (lf 8739905486232634) (lf 48581269) (lf 48581269)) (node (lf 32405562061) (lf 26342361096) (lf 32405562061) (lf 32405562061)) (node (lf 15195230801) (lf 7331016079339558) (lf 15195230801) (lf 15195230801))) (node (node (lf 75283) (lf 15421668114516) (lf 75283) (lf 75283)) (node (lf 33341) (lf 15347297047564) (lf 33341) (lf 33341)) (node (lf 42571) (lf 7331012589678604) (lf 42571) (lf 42571)) (node (lf 33485083321) (lf 16378886649904) (lf 33485083321) (lf 33485083321))) (node (node (lf 7824008820894862) (lf 33338486856) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 28642218693) (lf 15972893773866) (lf 28642218693) (lf 28642218693)) (node (lf 118435) (lf 11289874155540) (lf 118435) (lf 118435)) (node (lf 200999) (lf 31726819396) (lf 200999) (lf 200999))) (node (node (lf 12864013) (lf 13768878748712) (lf 12864013) (lf 12864013)) (node (lf 14651005453) (lf 8313150821636104) (lf 14651005453) (lf 14651005453)) (node (lf 17073763371208) (lf 16799269709932) (lf 17073763371208) (lf 17073763371208)) (lf 221537))) (node (node (node (lf 26879528068) (lf 65095288) (lf 26879528068) (lf 26879528068)) (node (lf 15988452903) (lf 8950600208781376) (lf 15988452903) (lf 15988452903)) (node (lf 6128983214411523092) (lf 8313288797461516) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32407659185) (lf 12117460672554) (lf 32407659185) (lf 32407659185))) (node (node (lf 8138247) (lf 28495620126) (lf 8138247) (lf 8138247)) (node (lf 34276212411) (lf 28357195790) (lf 34276212411) (lf 34276212411)) (node (lf 108187) (lf 8316999649232908) (lf 108187) (lf 108187)) (node (lf 66975475) (lf 8390122004863024) (lf 66975475) (lf 66975475))) (node (node (lf 10766853) (lf 34146942036) (lf 10766853) (lf 10766853)) (node (lf 60658375) (lf 16795918460976) (lf 60658375) (lf 60658375)) (node (lf 26511909) (lf 22053681188) (lf 26511909) (lf 26511909)) (lf 219447)) (node (node (lf 62743207) (lf 15420568410152) (lf 62743207) (lf 62743207)) (node (lf 31867640461) (lf 13078211099656) (lf 31867640461) (lf 31867640461)) (node (lf 61707947) (lf 7330053738222628) (lf 61707947) (lf 61707947)) (lf 211313)))) (node (node (node (node (lf 75403) (lf 212349) (lf 75403) (lf 75403)) (node (lf 25129) (lf 7894517940256822) (lf 25129) (lf 25129)) (node (lf 107089) (lf 11700580406280) (lf 107089) (lf 107089)) (node (lf 6597710796861000782) (lf 16377276037156) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 53811851) (lf 14044993460278) (lf 53811851) (lf 53811851)) (node (lf 50688695) (lf 8953899817431112) (lf 50688695) (lf 50688695)) (node (lf 111255) (lf 8314800625960972) (lf 111255) (lf 111255)) (node (lf 13096848487663700) (lf 44595242) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 49100427) (lf 27696602166) (lf 49100427) (lf 49100427)) (node (lf 8740698673) (lf 31730778220) (lf 8740698673) (lf 8740698673)) (node (lf 65119) (lf 8314938333350926) (lf 65119) (lf 65119)) (node (lf 17557085600958) (lf 8601229312710712) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 14103629321) (lf 7471615056047134) (lf 14103629321) (lf 14103629321)) (node (lf 31327621829) (lf 16246166313022) (lf 31327621829) (lf 31327621829)) (node (lf 61197991) (lf 13080364874800) (lf 61197991) (lf 61197991)) (lf 211277))) (node (node (node (lf 43324037) (lf 99880) (lf 43324037) (lf 43324037)) (node (lf 63794867) (lf 8953347645694006) (lf 63794867) (lf 63794867)) (node (lf 15192072777) (lf 8316174478635016) (lf 15192072777) (lf 15192072777)) (node (lf 34288291535) (lf 8174478943081510) (lf 34288291535) (lf 34288291535))) (node (node (lf 21241357) (lf 17480969944128) (lf 21241357) (lf 21241357)) (node (lf 33738815147) (lf 28355622920) (lf 33738815147) (lf 33738815147)) (node (lf 31769177) (lf 6486037897437196) (lf 31769177) (lf 31769177)) (node (lf 64874167) (lf 8315767530480688) (lf 64874167) (lf 64874167))) (node (node (lf 8463855119) (lf 27430787136) (lf 8463855119) (lf 8463855119)) (node (lf 25952346272) (lf 58542116) (lf 25952346272) (lf 25952346272)) (node (lf 15491736379552) (lf 37255182) (lf 15491736379552) (lf 15491736379552)) (node (lf 198933) (lf 54566972) (lf 198933) (lf 198933))) (node (node (lf 16105366963338) (lf 8950595645378590) (lf 16105366963338) (lf 16105366963338)) (node (lf 54368971) (lf 61980268) (lf 54368971) (lf 54368971)) (node (lf 6489131342348980264) (lf 31717382204) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 213335))) (node (node (node (lf 39657095) (lf 54041635) (lf 39657095) (lf 39657095)) (node (lf 24742807700) (lf 8459667458015290) (lf 24742807700) (lf 24742807700)) (node (lf 16522794081484) (lf 31174217736) (lf 16522794081484) (lf 16522794081484)) (node (lf 12955629021863984) (lf 13078997006374) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 47001235) (lf 16522790363232) (lf 47001235) (lf 47001235)) (node (lf 17062723131) (lf 14524542382092) (lf 17062723131) (lf 17062723131)) (node (lf 38427) (lf 13075507345420) (lf 38427) (lf 38427)) (node (lf 17144231350488) (lf 25547537456) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 30249665183) (lf 30118297676) (lf 30249665183) (lf 30249665183)) (node (lf 28642216581) (lf 55399466) (lf 28642216581) (lf 28642216581)) (node (lf 124611) (lf 8174888844025876) (lf 124611) (lf 124611)) (node (lf 208167) (lf 8390126299830352) (lf 208167) (lf 208167))) (node (node (lf 28598797) (lf 13769684058152) (lf 28598797) (lf 28598797)) (node (lf 5984585725245949964) (lf 5991119685426184) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 29153899) (lf 5992772710976548) (lf 29153899) (lf 29153899)) (lf 207203))) (node (node (node (lf 71179) (lf 66668158) (lf 71179) (lf 71179)) (node (lf 25684176551) (lf 8950875086690368) (lf 25684176551) (lf 25684176551)) (node (lf 8600134121530516) (lf 11703822603276) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 16593399685296) (lf 8315629286219818) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 41758343) (lf 34132786206) (lf 41758343) (lf 41758343)) (node (lf 50691743) (lf 16385203297294) (lf 50691743) (lf 50691743)) (node (lf 8811378329097370) (lf 27954028556) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 65918651) (lf 32795322416) (lf 65918651) (lf 65918651))) (node (node (lf 85543) (lf 33348972656) (lf 85543) (lf 85543)) (node (lf 60657287) (lf 28366633010) (lf 60657287) (lf 60657287)) (node (lf 61196965) (lf 16239850215460) (lf 61196965) (lf 61196965)) (lf 209815)) (node (node (lf 50157223) (lf 15420836846632) (lf 50157223) (lf 50157223)) (node (lf 8318658068976780) (lf 5992631513925640) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 57965) (lf 12116655366180) (lf 57965) (lf 57965)) (lf 218023)))) (node (node (node (node (lf 99987) (lf 219517) (lf 99987) (lf 99987)) (node (lf 57905) (lf 8739492632498230) (lf 57905) (lf 57905)) (node (lf 13040393801) (lf 8315212405953544) (lf 13040393801) (lf 13040393801)) (node (lf 34288819947) (lf 26349701156) (lf 34288819947) (lf 34288819947))) (node (node (lf 8134151) (lf 17068650459190) (lf 8134151) (lf 8134151)) (node (lf 33336423094) (lf 8952251086848076) (lf 33336423094) (lf 33336423094)) (node (lf 114375) (lf 6485350702664716) (lf 114375) (lf 114375)) (node (lf 65399509) (lf 8176266186360874) (lf 65399509) (lf 65399509))) (node (node (lf 42281613) (lf 33333768246) (lf 42281613) (lf 42281613)) (node (lf 21998972991544) (lf 15346766466084) (lf 21998972991544) (lf 21998972991544)) (node (lf 130783) (lf 8315213211259918) (lf 130783) (lf 130783)) (node (lf 197891) (lf 13494536666172) (lf 197891) (lf 197891))) (node (node (lf 7661177353) (lf 6768202486936606) (lf 7661177353) (lf 7661177353)) (node (lf 31327621769) (lf 55412804) (lf 31327621769) (lf 31327621769)) (node (lf 60657319) (lf 16791216646192) (lf 60657319) (lf 60657319)) (lf 221517))) (node (node (node (lf 51714693) (lf 51211318) (lf 51714693) (lf 51714693)) (node (lf 32664022707) (lf 8950049647657018) (lf 32664022707) (lf 32664022707)) (node (lf 28105874121) (lf 14311925774344) (lf 28105874121) (lf 28105874121)) (node (lf 8953355324476622) (lf 6486041387098150) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 12851721) (lf 15420057501768) (lf 12851721) (lf 12851721)) (node (lf 17205419664554) (lf 35694088) (lf 17205419664554) (lf 17205419664554)) (node (lf 65385173) (lf 8315625259687948) (lf 65385173) (lf 65385173)) (node (lf 8953906156129462) (lf 8175442357940272) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 10069198377856014) (lf 32262643776) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 102083) (lf 15972892725286) (lf 102083) (lf 102083)) (node (lf 118501) (lf 27954552846) (lf 118501) (lf 118501)) (node (lf 215327) (lf 16799258171452) (lf 215327) (lf 215327))) (node (node (lf 28598827) (lf 8459663699918878) (lf 28598827) (lf 28598827)) (node (lf 54367883) (lf 5005819820644360) (lf 54367883) (lf 54367883)) (node (lf 33481412297) (lf 16243339876414) (lf 33481412297) (lf 33481412297)) (lf 215387))) (node (node (node (lf 52252295) (lf 55674452) (lf 52252295) (lf 52252295)) (node (lf 32795871380) (lf 8953348182564922) (lf 32795871380) (lf 32795871380)) (node (lf 58963) (lf 11014211902476) (lf 58963) (lf 58963)) (node (lf 32409246417) (lf 8177090283216934) (lf 32409246417) (lf 32409246417))) (node (node (lf 37066123794) (lf 17487010528368) (lf 37066123794) (lf 37066123794)) (node (lf 8471211551) (lf 16795909023756) (lf 8471211551) (lf 8471211551)) (node (lf 113363) (lf 16236615333900) (lf 113363) (lf 113363)) (node (lf 17144228196536) (lf 8177091625394224) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 20003) (lf 28508203086) (lf 20003) (lf 20003)) (node (lf 8036632260609156) (lf 14526162438192) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 117349) (lf 14313536387092) (lf 117349) (lf 117349)) (node (lf 212269) (lf 8601235755161704) (lf 212269) (lf 212269))) (node (node (lf 28604941) (lf 15418957791272) (lf 28604941) (lf 28604941)) (node (lf 27567950477) (lf 8313288260590600) (lf 27567950477) (lf 27567950477)) (node (lf 62773995) (lf 7329778860313636) (lf 62773995) (lf 62773995)) (lf 207209))) (node (node (node (lf 37558923) (lf 13426109218846) (lf 37558923) (lf 37558923)) (node (lf 6697699689188502) (lf 8951012525644864) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 61017) (lf 13078212148236) (lf 61017) (lf 61017)) (node (lf 30729779) (lf 23935345706) (lf 30729779) (lf 30729779))) (node (node (lf 79387) (lf 52465704) (lf 79387) (lf 79387)) (node (lf 25684700831) (lf 15348104454164) (lf 25684700831) (lf 25684700831)) (node (lf 49757) (lf 8601223407130636) (lf 49757) (lf 49757)) (node (lf 26129806186556) (lf 25548061746) (lf 26129806186556) (lf 26129806186556))) (node (node (lf 60649127) (lf 13215362732062) (lf 60649127) (lf 60649127)) (node (lf 14112034373) (lf 58552376) (lf 14112034373) (lf 14112034373)) (node (lf 64342725) (lf 15965240741926) (lf 64342725) (lf 64342725)) (lf 219457)) (node (node (lf 62750379) (lf 16521157978152) (lf 62750379) (lf 62750379)) (node (lf 14919441935) (lf 8174062599686152) (lf 14919441935) (lf 14919441935)) (node (lf 32408718029) (lf 8315628480913444) (lf 32408718029) (lf 32408718029)) (lf 219507))))) (node (node (node (node (node (lf 75397) (lf 213369) (lf 75397) (lf 75397)) (node (lf 13080367549582) (lf 17488066179112) (lf 13080367549582) (lf 13080367549582)) (node (lf 28105873039) (lf 6485350165793800) (lf 28105873039) (lf 28105873039)) (node (lf 31871060172) (lf 8316178236731428) (lf 31871060172) (lf 31871060172))) (node (node (lf 44906123) (lf 16518888349726) (lf 44906123) (lf 44906123)) (node (lf 8668436843023510) (lf 8458294947518536) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 36375) (lf 5992632050796556) (lf 36375) (lf 36375)) (node (lf 8813030826419378) (lf 24740655146) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 79507) (lf 62971944) (lf 79507) (lf 79507)) (node (lf 50163359) (lf 29974151206) (lf 50163359) (lf 50163359)) (node (lf 59095757) (lf 16239308625934) (lf 59095757) (lf 59095757)) (node (lf 13449173917031518) (lf 16242520913976) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 5513169417) (lf 16513910198302) (lf 5513169417) (lf 5513169417)) (node (lf 5912387943877872708) (lf 31730751548) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29151847) (lf 15965777612842) (lf 29151847) (lf 29151847)) (lf 202053))) (node (node (node (lf 9705989) (lf 215423) (lf 9705989) (lf 9705989)) (node (lf 63013041) (lf 8951011183467574) (lf 63013041) (lf 63013041)) (node (lf 29663823) (lf 7330462296989704) (lf 29663823) (lf 29663823)) (node (lf 63299303) (lf 31181557796) (lf 63299303) (lf 63299303))) (node (node (lf 54337163) (lf 17480968371258) (lf 54337163) (lf 54337163)) (node (lf 8471209515) (lf 8953351672225876) (lf 8471209515) (lf 8471209515)) (node (lf 126615) (lf 6485625580573708) (lf 126615) (lf 126615)) (node (lf 31780407) (lf 8319477576945706) (lf 31780407) (lf 31780407))) (node (node (lf 15139800164492) (lf 27697650746) (lf 15139800164492) (lf 15139800164492)) (node (lf 25954185889) (lf 28362962980) (lf 25954185889) (lf 25954185889)) (node (lf 24202299619416) (lf 12663458394126) (lf 24202299619416) (lf 24202299619416)) (node (lf 207763) (lf 49839164) (lf 207763) (lf 207763))) (node (node (lf 14105727497) (lf 7190827272011806) (lf 14105727497) (lf 14105727497)) (node (lf 8177644761352328) (lf 16248993536104) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16267921993) (lf 13081438616632) (lf 16267921993) (lf 16267921993)) (lf 221519))) (node (node (node (lf 3936775) (lf 50415168) (lf 3936775) (lf 3936775)) (node (lf 47008405) (lf 8950874281383994) (lf 47008405) (lf 47008405)) (node (lf 32405562063) (lf 35682312) (lf 32405562063) (lf 32405562063)) (node (lf 15195755089) (lf 8597103728156710) (lf 15195755089) (lf 15195755089))) (node (node (lf 9575653212428296) (lf 16520106008652) (lf 9575653212428296) (lf 9575653212428296)) (node (lf 17070651) (lf 14521858017292) (lf 17070651) (lf 17070651)) (node (lf 47691) (lf 23927481356) (lf 47691) (lf 47691)) (node (lf 13237654830231608) (lf 14317294483504) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 7821947101064334) (lf 28506630216) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5840188786643076100) (lf 15349183967274) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120551) (lf 12116141563924) (lf 120551) (lf 120551)) (node (lf 199973) (lf 31725246526) (lf 199973) (lf 199973))) (node (node (lf 28604971) (lf 17066889341992) (lf 28604971) (lf 28604971)) (node (lf 14649955909) (lf 9638996088840) (lf 14649955909) (lf 14649955909)) (node (lf 8742248285587656) (lf 16248977021032) (lf 8742248285587656) (lf 8742248285587656)) (lf 217441))) (node (node (node (lf 19157513) (lf 62971971) (lf 19157513) (lf 19157513)) (node (lf 8470687271) (lf 7895069038252096) (lf 8470687271) (lf 8470687271)) (node (lf 109141) (lf 9776971914252) (lf 109141) (lf 109141)) (node (lf 32408720081) (lf 31718955046) (lf 32408720081) (lf 32408720081))) (node (node (lf 109205) (lf 26885001246) (lf 109205) (lf 109205)) (node (lf 25954186935) (lf 15346760698894) (lf 25954186935) (lf 25954186935)) (node (lf 114331) (lf 8316587332369420) (lf 114331) (lf 114331)) (node (lf 63083) (lf 8389847126954032) (lf 63083) (lf 63083))) (node (node (lf 87715) (lf 30120394836) (lf 87715) (lf 87715)) (node (lf 20745735) (lf 15972895346736) (lf 20745735) (lf 20745735)) (node (lf 28625477) (lf 11704364717092) (lf 28625477) (lf 28625477)) (node (lf 208179) (lf 32811051116) (lf 208179) (lf 208179))) (node (node (lf 62743211) (lf 14595394670632) (lf 62743211) (lf 62743211)) (node (lf 31864494733) (lf 11703821554696) (lf 31864494733) (lf 31864494733)) (node (lf 62772939) (lf 6485628801799204) (lf 62772939) (lf 62772939)) (lf 205711)))) (node (node (node (node (lf 75399) (lf 199555) (lf 75399) (lf 75399)) (node (lf 16380781481102) (lf 8457055581008950) (lf 16380781481102) (lf 16380781481102)) (node (lf 8389164252632206) (lf 22315813896) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195754063) (lf 14315683870756) (lf 15195754063) (lf 15195754063))) (node (node (lf 20191755) (lf 26894700584) (lf 20191755) (lf 20191755)) (node (lf 16255315497) (lf 7895894745720904) (lf 16255315497) (lf 16255315497)) (node (lf 114393) (lf 6696319497816076) (lf 114393) (lf 114393)) (node (lf 31779429) (lf 15965762910250) (lf 31779429) (lf 31779429))) (node (node (lf 41760395) (lf 25817546806) (lf 41760395) (lf 41760395)) (node (lf 8950050334534814) (lf 29978869816) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 113357) (lf 8314800894396430) (lf 113357) (lf 113357)) (node (lf 34291445487) (lf 8317830188539960) (lf 34291445487) (lf 34291445487))) (node (node (lf 14105727527) (lf 6767927609027614) (lf 14105727527) (lf 14105727527)) (node (lf 31327621831) (lf 108092) (lf 31327621831) (lf 31327621831)) (node (lf 62771943) (lf 12255731147824) (lf 62771943) (lf 62771943)) (lf 206151))) (node (node (node (lf 18106885) (lf 42810398) (lf 18106885) (lf 18106885)) (node (lf 10774259677545490) (lf 8459666921144374) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 15192072781) (lf 23657996296) (lf 15192072781) (lf 15192072781)) (node (lf 34288293583) (lf 32792176676) (lf 34288293583) (lf 34288293583))) (node (node (lf 14177456166022) (lf 15419385626688) (lf 14177456166022) (lf 14177456166022)) (node (lf 25684698779) (lf 15346490689544) (lf 25684698779) (lf 25684698779)) (node (lf 23374409) (lf 8174475453420556) (lf 23374409) (lf 23374409)) (node (lf 65400551) (lf 31988440106) (lf 65400551) (lf 65400551))) (node (node (lf 29569919116) (lf 33334816826) (lf 29569919116) (lf 29569919116)) (node (lf 25953923248) (lf 16246159497252) (lf 25953923248) (lf 25953923248)) (node (lf 15491736383696) (lf 14312731080718) (lf 15491736383696) (lf 15491736383696)) (node (lf 211217) (lf 15970863194172) (lf 211217) (lf 211217))) (node (node (lf 10492234942923786) (lf 7472852006637598) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 20748875) (lf 16386966215788) (lf 20748875) (lf 20748875)) (node (lf 16267907625) (lf 25543343164) (lf 16267907625) (lf 16267907625)) (lf 217429))) (node (node (node (lf 39654023) (lf 52528712) (lf 39654023) (lf 39654023)) (node (lf 64320165) (lf 8951011720338490) (lf 64320165) (lf 64320165)) (node (lf 32405562057) (lf 8177086256685064) (lf 32405562057) (lf 32405562057)) (node (lf 15195230769) (lf 8175441015762982) (lf 15195230769) (lf 15195230769))) (node (node (lf 13380115) (lf 16521179750484) (lf 13380115) (lf 13380115)) (node (lf 97855) (lf 14523468636172) (lf 97855) (lf 97855)) (node (lf 63059) (lf 8175437526102028) (lf 63059) (lf 63059)) (node (lf 33484559065) (lf 16791205083184) (lf 33484559065) (lf 33484559065))) (node (node (lf 7824008685366414) (lf 34143796296) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 30789702341) (lf 16246161070122) (lf 30789702341) (lf 30789702341)) (node (lf 124651) (lf 22050523156) (lf 124651) (lf 124651)) (node (lf 202023) (lf 8319482677219408) (lf 202023) (lf 202023))) (node (node (lf 28598821) (lf 14181197181992) (lf 28598821) (lf 28598821)) (node (lf 14649952781) (lf 8594625800443912) (lf 14649952781) (lf 14649952781)) (node (lf 17074703682760) (lf 61948012) (lf 17074703682760) (lf 17074703682760)) (lf 197987))) (node (node (node (lf 26879528068) (lf 65073219) (lf 26879528068) (lf 26879528068)) (node (lf 5588619561984091158) (lf 7262025213843520) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32939281045) (lf 19095624716) (lf 32939281045) (lf 32939281045)) (node (lf 16593399697616) (lf 6697148158074922) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 14433815) (lf 30106239006) (lf 14433815) (lf 14433815)) (node (lf 50691767) (lf 29967808526) (lf 50691767) (lf 50691767)) (node (lf 128715) (lf 26343409676) (lf 128715) (lf 128715)) (node (lf 66975467) (lf 8601228238968880) (lf 66975467) (lf 66975467))) (node (node (lf 10280713976038404) (lf 32271032416) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 52792967) (lf 16797529073712) (lf 52792967) (lf 52792967)) (node (lf 62247653) (lf 13078754262052) (lf 62247653) (lf 62247653)) (lf 201017)) (node (node (lf 50160271) (lf 16520084232232) (lf 50160271) (lf 50160271)) (node (lf 8318658068976836) (lf 15964429144072) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8812479994762410) (lf 8174478674646052) (lf 8812479994762410) (lf 8812479994762410)) (lf 213361)))) (node (node (node (node (lf 83595) (lf 213919) (lf 83595) (lf 83595)) (node (lf 29647401) (lf 8950049110786102) (lf 29647401) (lf 29647401)) (node (lf 10892384841) (lf 6907837511914504) (lf 10892384841) (lf 10892384841)) (node (lf 12886153900119142) (lf 43022372) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 53811845) (lf 14594749278262) (lf 53811845) (lf 53811845)) (node (lf 65368759) (lf 7895482965728332) (lf 65368759) (lf 65368759)) (node (lf 108231) (lf 8385169370662924) (lf 108231) (lf 108231)) (node (lf 65399539) (lf 8316591358901290) (lf 65399539) (lf 65399539))) (node (node (lf 42284693) (lf 28501911606) (lf 42284693) (lf 42284693)) (node (lf 8740696625) (lf 31733923948) (lf 8740696625) (lf 8740696625)) (node (lf 48671) (lf 11701385712654) (lf 48671) (lf 48671)) (node (lf 17557083503806) (lf 31723673656) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 7663276581) (lf 7893827524258846) (lf 7663276581) (lf 7663276581)) (node (lf 28104297097) (lf 55409726) (lf 28104297097) (lf 28104297097)) (node (lf 64872167) (lf 13492681738288) (lf 64872167) (lf 64872167)) (lf 212301))) (node (node (node (lf 51712645) (lf 47737891) (lf 51712645) (lf 51712645)) (node (lf 49112723) (lf 7190831030108218) (lf 49112723) (lf 49112723)) (node (lf 25469513) (lf 24731742216) (lf 25469513) (lf 25469513)) (node (lf 66969319) (lf 8315216432485414) (lf 66969319) (lf 66969319))) (node (node (lf 12852745) (lf 14045636759587) (lf 12852745) (lf 12852745)) (node (lf 25145726619) (lf 29966235656) (lf 25145726619) (lf 25145726619)) (node (lf 31765065) (lf 12113434140684) (lf 31765065) (lf 31765065)) (node (lf 66973415) (lf 23936918576) (lf 66973415) (lf 66973415))) (node (node (lf 10069194215795726) (lf 27699223616) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 35395) (lf 15347303863334) (lf 35395) (lf 35395)) (node (lf 15491735330976) (lf 7331425174977550) (lf 15491735330976) (lf 15491735330976)) (node (lf 206101) (lf 16248963387452) (lf 206101) (lf 206101))) (node (node (lf 12867109) (lf 7895476791712798) (lf 12867109) (lf 12867109)) (node (lf 61709003) (lf 62504558) (lf 61709003) (lf 61709003)) (node (lf 6489412817325690920) (lf 32791128124) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 214359))) (node (node (node (lf 43851399) (lf 54085198) (lf 43851399) (lf 43851399)) (node (lf 32797451428) (lf 8741142436823098) (lf 32797451428) (lf 32797451428)) (node (lf 16522794081480) (lf 31711090696) (lf 16522794081480) (lf 16522794081480)) (node (lf 12955629020815408) (lf 15965226039334) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 7400970914441363) (lf 17072546181216) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8740695583) (lf 28356671500) (lf 8740695583) (lf 8740695583)) (node (lf 63003) (lf 13487825778700) (lf 63003) (lf 63003)) (node (lf 17144231350456) (lf 7331842055243824) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 59081377) (lf 32265789516) (lf 59081377) (lf 59081377)) (node (lf 8036632798268098) (lf 58545194) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124579) (lf 24734887956) (lf 124579) (lf 124579)) (node (lf 199979) (lf 31729965136) (lf 199979) (lf 199979))) (node (node (lf 16009741) (lf 14044563013672) (lf 16009741) (lf 16009741)) (node (lf 5984586550283113484) (lf 6202225919532040) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 28628523) (lf 6203878945082404) (lf 28628523) (lf 28628523)) (lf 209251))) (node (node (node (lf 3938827) (lf 66649155) (lf 3938827) (lf 3938827)) (node (lf 25684176535) (lf 7895481355115584) (lf 25684176535) (lf 25684176535)) (node (lf 8599858840176788) (lf 12116139466764) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16593398636720) (lf 8597104265027626) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 48053911) (lf 47737896) (lf 48053911) (lf 48053911)) (node (lf 66945727) (lf 55385102) (lf 66945727) (lf 66945727)) (node (lf 113245) (lf 8319473550413836) (lf 113245) (lf 113245)) (node (lf 17488499299514) (lf 16241715607602) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 10351220159693830) (lf 34154282096) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8106588688450694) (lf 16246163167282) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64346853) (lf 43073572) (lf 64346853) (lf 64346853)) (lf 211265)) (node (node (lf 44912271) (lf 16520352668712) (lf 44912271) (lf 44912271)) (node (lf 8318657665534092) (lf 6203737748031496) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 29678157) (lf 6697147352768548) (lf 29678157) (lf 29678157)) (lf 219505)))) (node (node (node (node (lf 6836920372497540) (lf 221565) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 17064489) (lf 7895342573983798) (lf 17064489) (lf 17064489)) (node (lf 15187877449) (lf 22852686856) (lf 15187877449) (lf 15187877449)) (node (lf 32409245391) (lf 8177090014781476) (lf 32409245391) (lf 32409245391))) (node (node (lf 20725263) (lf 13770116599866) (lf 20725263) (lf 20725263)) (node (lf 95803) (lf 7895895551027278) (lf 95803) (lf 95803)) (node (lf 126687) (lf 11426239368204) (lf 126687) (lf 126687)) (node (lf 64342741) (lf 26351274026) (lf 64342741) (lf 64342741))) (node (node (lf 58016405) (lf 34139077686) (lf 58016405) (lf 58016405)) (node (lf 21998972991536) (lf 14522669618212) (lf 21998972991536) (lf 21998972991536)) (node (lf 114335) (lf 22854259726) (lf 114335) (lf 114335)) (node (lf 199939) (lf 14319173532732) (lf 199939) (lf 199939))) (node (node (lf 14107824677) (lf 7049677465744414) (lf 14107824677) (lf 14107824677)) (node (lf 31329718921) (lf 16246171031632) (lf 31329718921) (lf 31329718921)) (node (lf 8671741968485542) (lf 46219312) (lf 8671741968485542) (lf 8671741968485542)) (lf 210255))) (node (node (node (lf 43330181) (lf 48788515) (lf 43330181) (lf 43330181)) (node (lf 8527424342803602) (lf 8458018190561338) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253883085) (lf 15961199507464) (lf 30253883085) (lf 30253883085)) (node (lf 123505) (lf 12116923801638) (lf 123505) (lf 123505))) (node (node (lf 21240329) (lf 16519569137736) (lf 21240329) (lf 21240329)) (node (lf 17205419664538) (lf 55382024) (lf 17205419664538) (lf 17205419664538)) (node (lf 59093705) (lf 8385994004389900) (lf 59093705) (lf 59093705)) (node (lf 127609) (lf 8316179847344176) (lf 127609) (lf 127609))) (node (node (lf 5155429569463331854) (lf 33336389696) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 104131) (lf 16246160021542) (lf 104131) (lf 104131)) (node (lf 120549) (lf 8319473818849294) (lf 120549) (lf 120549)) (node (lf 217375) (lf 61921340) (lf 217375) (lf 217375))) (node (node (lf 16012837) (lf 8952244912832542) (lf 16012837) (lf 16012837)) (node (lf 61707915) (lf 11013942417416) (lf 61707915) (lf 61707915)) (node (lf 33483510501) (lf 49889342) (lf 33483510501) (lf 33483510501)) (lf 207763))) (node (node (node (lf 6977933276680327) (lf 58803808) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32797444244) (lf 8953897938382906) (lf 32797444244) (lf 32797444244)) (node (lf 109267) (lf 5780013988191244) (lf 109267) (lf 109267)) (node (lf 32409246385) (lf 8317827772620838) (lf 32409246385) (lf 32409246385))) (node (node (lf 18977855382532) (lf 41439262) (lf 18977855382532) (lf 18977855382532)) (node (lf 17062196791) (lf 55384076) (lf 17062196791) (lf 17062196791)) (node (lf 113355) (lf 16374054811660) (lf 113355) (lf 113355)) (node (lf 17143959761080) (lf 8317829114798128) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 22051) (lf 30118821966) (lf 22051) (lf 22051)) (node (lf 8036632797480068) (lf 15350796159024) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28627557) (lf 38828052) (lf 28627557) (lf 28627557)) (node (lf 199987) (lf 31736256616) (lf 199987) (lf 199987))) (node (node (lf 10562739783616524) (lf 16518473613352) (lf 10562739783616524) (lf 10562739783616524)) (node (lf 31863445133) (lf 19094576136) (lf 31863445133) (lf 31863445133)) (node (lf 65919723) (lf 8174203796737060) (lf 65919723) (lf 65919723)) (lf 209257))) (node (node (node (lf 40704651) (lf 13770109259806) (lf 40704651) (lf 40704651)) (node (lf 8668436978558118) (lf 7895893671979072) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 45591) (lf 15964430192652) (lf 45591) (lf 45591)) (node (lf 6669628066400871474) (lf 12667216490538) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 8140307) (lf 53516328) (lf 8140307) (lf 8140307)) (node (lf 34275686071) (lf 28358768660) (lf 34275686071) (lf 34275686071)) (node (lf 24422989) (lf 31712139276) (lf 24422989) (lf 24422989)) (node (lf 26129806178364) (lf 31722100786) (lf 26129806178364) (lf 26129806178364))) (node (node (lf 60640903) (lf 13765120643102) (lf 60640903) (lf 60640903)) (node (lf 14114132549) (lf 28371355708) (lf 14114132549) (lf 14114132549)) (node (lf 64342693) (lf 43597862) (lf 64342693) (lf 64342693)) (lf 220481)) (node (node (lf 62740111) (lf 17483234322472) (lf 62740111) (lf 62740111)) (node (lf 6020685853485732934) (lf 8314800089090056) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16524545476812) (lf 23665336356) (lf 16524545476812) (lf 16524545476812)) (lf 205173))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f9cfea3f9614324a894e36c613f6df862a6dc5eff72183527bf5fdf28b9fdd848cd8e40ae12240a613b8098ef184dc5c27bdca2a7bd61078418d8d80cca2a80c613328f81ee088829d17fca3a17f612f1da89e984ac4be13984b9849c12e09660ef28889fa371a0ed848d02e403611f11884ff15d83c213ec4fa25384fd832e0ca3615ef77bd8271846c9c2271857d845c8b634888d980eca3e80e5fcb164863917fc5fe7f261130858251843cd4a16aa0317f6c2727f686417f5dfd618f610b3208df5841df2e4035ff7288896a27e9ff57dbc8be7db610322d868623560ff01881313b4d0463b460fb17b9b7d83de04e4024f674118f6624560833598d6e2ad4e7316b8e728205f6b22f9f6983cc9ae810602f28c889e25f8a5d39cce72164a02d3bfcf023bf4f4b3fa8f497bcca2e1719ef183bce128148a4d7b9ca3e1829ee583ac96e839cb5236460d328c82a6834603f7cea03d838c11a06460df1738659178c20a1784a47259886a29160db23189e980fc5f615f858211ea03d835cb2a2e560d307b860e7b660cf051803d832c90a1c560c73588db1830cdc681060bf283889a2975ef33719ef27b560bb24f894e1759ee53a1cf023a14ed74058ed582dcbe67b360b33578d562ad60af284a0857bcdef28105fdf7f7827182ad02e40a8e017f5dfd641060a728f86027b960a33148815827ca3a17c82922798e29826ca3a17c9ed9818e06239c60973778dda2ad60932318dda343605b2b78b953a0ce82816863d823ca3a378860a38d608b22f8a1623a608722f88e9238c69a2386083077a02181fcade3005b4f6d386326ca5ff322f88e13e4cf963e440e728e861a3158e31038c0e200180e5395cb7e7fc4c6f2c78ade3954c633188c6e2ad607b34b8d362ad60773158e2581cc46215d606f374859237f606b118857d819cc3a3118ab5802ca2a80260634118f81178ca3e17881ee0a4600b2938f824118e72410a009817c5f615f605b3e58ef9803c9862e28db93d5e00e3d5601f28c898280760573719ede810a0533e0a04f4119041812cd6207b846214b8501811ca2a35485b2384604328a8d521718e1180fc3662ad603b17e81ee7b960370be850d807c2ae8076033384904280bd0463bb863980ac6d61d4602740b9029808ca2e169820609c601f2848a65806cf623e5903a37f4f5b4058f59805ca2a3719fd2384a01340aa00f40b9049802c2722448e11801c60638a60033788d5a7ffca3a1768e297fecb1e3895ff737f8a4e7c9df2640a5ff33568a3a2dc8ab63778c3a3895fef11885017facf963a05fe703081957f8cf923e590197f7c63a7f6ce727f5d0463bb5fd33718dfd304ca323045fcf25d8a1a2394b3b285869a2394b372ce8b362545fcb3788d7238a40bb0b28b3a02e5fc72b78b917f0c2ce7f042df0ad82dd7f0c1020da5fbf04389e97eecbbe7ed4a5b24889262964f173df8f153a2ce963a25fb71ef87da27a5fb31ee89e939bc10239b5faf19b88d21a4500325d8951395ccb62e540bb02e830136fce564004daf36b892636f422b2ee8c01089c22a089803d7eac5d215d4e3b38e80017e9c22615f445b0ae84ca1164e3f38f80017e8caf63005f9f2f589e97e6df923035f972ef8c0d1afc6761f586bd3ffc66e2b588d21a540b302c89513f3c6761af4f1302e89513a7cf123f38ffd3a5d01e3a54e433908e9d3ebca763958fad7e4cbbe2f089e93abd0223ab4ec70678455391ce463b15f8f085857d7e2cafe7e1c2c601d82e57e0c6760218b021ad5f7f2a78c017dec6760218b021ae4e6f2f18369393ce4e39b5f772f18c013afd0223af47f324a85091f9c7f226f87e57dcdf360965f6f25d9f6b28688e93c3d0063c35f670b180862c082e57d8cbda04483693e9ce423e98a75304ca0a25c8a61302cc0a29f8c117b4c2be02582ed545d04639c55077b4950654388365455507219884e5415f5f148851a47b5f5b147921d7d5de6a1899e897b4c872216884254c53834e09ec578cdec23609e31502c0922c582ed4fed40a34893f94e0dece3209ed14d8c2124c4c11227a530f3418ae235052ff40490163bd4a5b28c8a5a38989de2054ba32e892fe4d98b564d84ba32e893122d4930d2e8cb5a2d793812e7cba229e8b9d7d4c31e0c197f97d3ca322608a657d2ca3221f876a2065f47082828d7d0ca367c45f3f1619f3b37a8de62ad47577ba829e087c21e00f474b1d589221d24bcf19d87c62c081ce1af4bcb2f38bca27a5f37083821200f5f333e19f2f40b8f557cac21e0455f2740b8f857c8c75e1e95f1f1de88257c6ca361b5876a21e88197c5ca322219f131b588217c3cde238b5f0b28c88922838a5d7c1c76a1f75f030ff85817bfd80a61083266145efb28b820637582767bdce127bcce823e5905515ecbda27a457715e89e615d5eef2c38bb630c5eeb078821a0a75ee708882917b8c5ae7b55edf288895a27c8a4d7b6c20a0a45ed70778271041c9f621887a503fc0fe04189e9) (ReplayFast.packedGroup 6 0x8c6c29e8c5c146054803d8c4c8821daa2058c3ca1e7cd82518c2c6c689f5f072209f058c1c0ce2d7a0c98c0cd5a36e62ff8188a498becd5a389447b11e8d0d88ac12e88a62f71da88258bccb023f3530f12a930e12f62ef3d28f8d8bac90e20062e716e820687262e324c89e98b7cc228b6c80a201890e8b5c9aa09b62d31b588a98b3e04e3cf8dc63088e0e2428809185cbba301429318582913eac13e3ea62cb84188d98b1ce4a2d18f718b0cc1638362bf01e86b58aecf0237d62b703e81318acc21204c62af28482558aac94e0a462a72278a1225f8a618a8c20a8a7c1ee18382918a6c7ae8a5c9a637d629312882518a3c9de1fb628b04d829d8a1c20686e628302680d589fc13e3f5627b186a2773788e2989ccf4a39f626f1f3813189ac91236362671d3a2632518db9897c06e01887e5896c76e2ad446b35a846a34362570d88581894c0fe04c60f3545a04e7b5e0f27b54ff725c8ff530fc77630f8815893c10215d624b371a2473528e0d890c57227a623f088829d88ec06603562232a48d41876c1e6876620f04aa2213d1ce7a3d18fd5810c5c6883a04188dcbe232a6233375a22f3528a2988ac12a00f62271a1a201888c7721f8621f352a0ed886c6c6200621701b86b1884caee3004ff31db89e907cc1f23fc620f4159fea09e620b2608a5d881cc5a207620327c8d227b79f337cc88d587fe05229361fb7cb8f8629361f73cc8f5d87cc1ce35061ef078803d87acd4a879cdc628a61e32f98ca9877c92a7d161db11981ad875cafa1ad61d31da881586ecdd616e9ef585bc9aa200614727c8d222929f3223660a307881ad7d6c8f27e084bd7d4ce4a3dc50472b986b5408cfa240890461a08d1223c5efb2f48369502dfe228850472d48d9540bd5163e08a21408cf223e88b521c3890a364501f11884f9405cbe21fa501302989513fecaee2bc8daa25187413fdca0a2974ff3079803d3facf3e3ca4fd7289a1b91d5ca3e1d54fc3081a16d3efc51a8514bcf01d8bcd3eac5c27be4f97222a0a13b1c5227d64e130c69f510b0c2c23b14a570ca940909dca2e09d4a232888a55117c2c211744570b084550bbc2ba0bb42f30ae82f10d7c2be0d7468f19b868d1a4c66e1a4469719b8695200ca2620048db22d88d9235c8b62354a532888a5128aca2a384427f28b827d09bca2e09b427b28b8279385ca2a3854e0f28a8e0d202ca2620247ff28987fd201ca262014f273e58f253dbd0223db4e3f4088e3d3c2d0223c24e8f4088e8d3cccfea3cc4cff4058cfd245d0162454fa340590113ddd02e3dd4f1f40b8f1d3cbd02e3cb4ebb40b8eb93dad0463da4ee34118ee13baceea3f54f7f3ba8fbd3c6ceea3c646d33df86d1396cf7e3964a774078a7538ed01e38e4f9f4078fc133fcff633f4f7b3fe8cfd3ddcff233f4a773e78a753dccfaa29d4f6f3e88a7526ccf7a26c4f6b3dc89b13c7cf7626c49173db8915394cf6a24546d33c786d1000ce5200061cf352a137375820684d4a472888a45872c1de09cca2e09c4a4b2888a49238c97628588e1386ca2a3865ee328b9ee17feca3a7fe610f222a10d826c2a28265fcf22f9fcd3ffc05a3ff5f4728f9f457c3ca3a7c35f1f28d9f1d1abc6761ab46bb19d86b9343c8c634341af23281ad0b9c2c60b943030b2830129aca3229a4a6728c8a65298ca322984a5f28c8a5d23cc8be23c48e722f88e523bc8be23b478319f87811acc6761ac46b719d86b5206ca362064a6f28c8a6d1bbc67a1bb436b0b38369207ca36207481728d8815208ca36208482728d882538dca3a38d4e2728e8e2538bca3a38b447f0b4847d0a6ca3e0a65edb28f9ed90a3ca3e0a3429328f82910a5ca3e0a54e2b28e8e2938cca3a38c619725fa19584cc5fa84c45e30a885e1824cd668244e6f0b38e6d7d8c2ce7d85f0b25f9f097baca3e7ba61c73778dda3118e5681e8dad870c1ee183829f28f829d23ac97a28688be07388e986fc85e2f99ead86ec26e26a880123acd3a23a61b71da87e986ccb8a36a61af83d8d8d868c8be86861ab01880d1869cae23508a922e461a32868d1207388e97fecd6e7fe619f28d86d6254619b0ca9bb55b6c8d25b6619728c8a0e2248a61864d03a3cdcf963cd4f033c0903982fca3282f618f2ba8b95862cd5a801ca3a378a005293ca2229361871478d4e3636183283887e1f752ff4bf863585fcb5e364617b3bb863d3c8d0163c8610f3169f1181dca2a375a10d410d04628a9042384500728ea0753b0d0063b061772e28cdd85ccdd628a85be3548e11802e00a23f88fa7bd616f25a8dd6170a00985ac51e3538d91859c1920d181897c4ca3e0569f117f6ca2e7f661630b184ad857cdba2c98951856cd5a36c615312ba15212c4e4b0008f7e3925ed728b85c67b561570d49801854c07e0b960a31b5a0a13d8c87276e4f033e58f61399cf023994f3f4118f3d3b4ced23bb48e322f88e12cec8be2ce614f2d7896e03386c62108715852cefe191614716c8639)) (q (ReplayFast.packedGroup 6 0x40b827595cc6c620e8801312cc4a1b888151a9ca161da88822fe86a61f7414b0529f2995bc6c2305882595ac7322b9806e1ae61f7257a1f5959cade2bb8da9958c96620e8a49957c96628862ef2118c229578e0e23e890a292a2ee1ff655f41490563d28f921ff88f6292655b65b9bea0ed9d95116ccfa116655701b8ae61cc86b5954cb562d493d15fee5527029bbe0c897f9954e5520c2833a6056553619830e72764f33f98f8d602d80a0cd831e0d397e5602e4f20d08312602654f953a55276864f393c97ed954dbfe0eb9985953e54e70b839a671654f0e583a264c654b0df9b71951e5466f999660eb9d29951e50a0e2837e64c650b9429c2d950e542707838266c65430e2837e648653f746995a0eb9bd994ec4be94dc1a611f64ff94da4fe654838664664ff0e4a4fd94dd9ba7098382748653394c838a0eb9be194cd9620df992994bde72754837e713652b32d9fc5655e52a6559d2e0e299cd655c38e0ee995594ade46744839266a652746b8b5245e65231f388a9449cb42009801619d912244980d21d38b524475bef7379bee0df9d85947e51e9489c320e99c15948c3960e79e45947dbee76983b2761651b01aa5172bd82e574cc54a74c65133998f99818c95a818650f21f8a5d942d9c60e09d29941d8ea0df98e5940dc1e66c839a76364ff0ed9bd18bfc166060a2fe09b64fb0b182ce6f964f71539b19909e42636464f30ca9bad93bca0a25c8a65912ce0a908a44993ac86221d92ad7e7c2a27e764e725a8a4d938c92603964df38b8e3235ba095936c92a17a9ed9935c9f629264d327d885e29264cf05b9a11906ca1a7fc63e30778d4e25a85c6906a0e78f88a4d502c2160964e7f25a886a502a0e539eca1a844499b39f8f4a39e8a2e04f86c6245899a20060cf0858255097c9a61ff41cb921825e7b6820a0a581ca07aa0cd932c9c2271858183dcdc6363a0f638364c73158e3238b892635b89c2239a0862bea095930c8ae2ce88a91d5deea930829e1d589e21b98819930c94a07a881a92fc77a00f64bb208881e25289e20a74b3b25d8b3992dc5f219964b301c807a2395f9f08282550a6c36a7d89f9d087e4860a6829607a821d097ca1a7b6a486082892a07a829609388e603e807a00f424b09289c609764af3748dfd92acdf6049a3397ffcde27ff64a70b78b6a928cf7e3a4649f0828a1e094649b3759041925ce768b9649327787dd923c2220a5648b24a894a1d361fb0ff829d828c9f287e421b086a0a1921c1e27b664830828251204c81222a647f2778e2d87bc1ea87b647b258896e4a362ab1748665827e2aa299892624aa09d8aac9c627085f28aa85f238a6477018a281841cd228415a072839a0591ccbe63748e0191bc15a0a5610784188d591ac5ee38c61f727f868687d646717b8665918cbf2380645391494b1915e456919a46273683ae65264670db839a0e59951918c37e0e0996d915e4566fa99120e29bc9915e45664383a26f4645f0db839e0e59d21916c37e0e19d95915c3760dc9919914c5ba4df644325aa441913c0823f3644b3549239911e052292644325892cd2c8cb262c8895190fc9f2236643b90e92d625a896e4a4643b256895e4a464373cb87ad90cc37e0e59cf190bcd52410d04229257775da8df25dd61af371a1ae28a545b3528d4e516642b363a4277f88a49908cd4a353923d8b2cd228b263571a1a355907c88e29a641b26589927bd641704f9a69681c89a29a4faf3eb8e9162ec97e29957a762e97a605e9a05904c2168de640f1a881ca7f3640b118a119410d0423e06063818a3a9901cd2236364032618b8a1d061c73568e2a8718e31831c00a0354f1b14ca0c5000cf1a0004edf3c28edd8ffc10a00f63fb056882529dca763c163f72f19fa13b6cd6214c8eda1188db612c84ae01f8aea0b963f32238c5a33b63ef35ca3d18facc5638b63e726f8a5d8f8e0f23e063df028a1a98f6c67e27a63d72bf8d418f4cc5638c63cf176a3cb3159f0d8f1c0ce06563c314c844a31a63bf14ca3b58eec53619763b7112a3b3174865d8ebcd3636b63ab27c8a498e9cc5220563a33528d858e7e2fe8b9639b17b8c7638c639736e8e2a38c8d368e4cb1e82563870d882f600f63778dd803d7fbc52a8e14edb24a89261739fed3b5ceda3b59fea4139ed58e3c2061708dd6802638b17b8e298e1c5ce13fc46213f865d8e0cf723c5868d8dfc00a8dd637b378857d8ddca1e04a9f718dccdc63528df63618c82383636f04682598b5c13e8b588058dac366160636704f826d8d8ca1e27a5fbb1db8a1e1f887de08c9fb931ac5de1974c5f31a8c5e2ad635f1bb89518a1c1de8a1635b04fa21987dc8d687d87b18d5c9fe7c8a1f623563533cd90558d3cdd23da62eb8ba826d7d2c6e60559f498d2cafa1ab63473788e358d0e2be096633f1b588158cec9a61eb62978a587a18cdcf9229463333558d0d8cbcb068cac07a1ac63272be86b98c8c13e09d61fb87e88d98c7c6ba2bc87e9) (ReplayFast.packedGroup 6 0xb5a4fe0eca531159c56627a5593216a1f5562d3461995587170a321560c67e19ea3a555bc01600980d1559d80a6149bf60c39c85557c67619ea40152ac97a239549f8188271185c6162ff8bbe38948db280a2ba2365493219a1e151cc49215d545f28288e5237c8de1ae541f2608d5a8e5a159381c43a5074dfb37e8992381541f2fa8ca9505c96a851537f1ae87dd4decaee12f536f4db937a5a48396590537b0dca6394dbd6b6592837e5a253471748e6d4cec9425b95333121857d4cbc00600681314c9e6364c983960ec96d54c9d64a0e9966126dc94226d93251afc07a2bc86bd4c9ca3228f82b258e52f73138c422ad4f771fe942526dcf7626d82e53ddcaf62bf977526dc07601fa5a1250c94297789420f1a5ce58496260e289b5250c9425cc49b7584838e0df956d250e60a28e89b628d894253e8a3e4d492f69739339250d2f64cc89b6167a60a27389ca28f8f76250a5d24c7857e4c98a3e28c82b24db5327121a645250c9b6167893e28c894228f850a143848698a4f7726d859e98285c23dda06a4904f77171859e28d89ce272a5d250985820f2813e57c49b74bd859e26d8f764cca5aa4c985c217194164ce865650793794c9c59e4cca5aa1128a3628f96ae0f393253ddc9b64cb92f63dd93330f096ad3ddc59e96a93323dd884a4ce86564df844a28e83ca5a5968e59b84ce4e483220c9956697f96994cee5ea0f296113ddca3628e8f76527533328e8a3e47a49b716789ce2728a3a28fa06a16083c24cc933a4cd934619589b54cec9ce272859e16083c20f2a06a4ce937f4d193794ccc9ce272859e16083c20f283ce81a844a4cc85c64ce937b28d95f25a196fa96483220c28326560533328d8a3e4c9d3324de93254ccca3e4de976e4cc537b4ce93454dbd61e133960d4d1d6fa13396854cec65658d532f11292f61678a3627389ca28c8a3e4cba06a16083ce0f283c24ce93464de976e4db534728d8a32171945e5118c2204f95e94ceca3628e8a3228f937e551946604f95ce13395d619595c54cbc59e28d8a3a28c8a3e4cb937e9149546519813e96a83d60f095d14cbc44a1678a3628c8a3e4ce93464de936e16f8c224cba5aa0f683c25a9533b112859e28d8a3217085c652a94925068c2204fa5aa0f683d657a52f71678a3627389ca28e8a320d585824bd972615194724ce94b252485c604f941a55795854cec9ce272859e0d585824bd844a5c9854628e838e0e2958a4ce94b9562d72627389ca167835616092f6112854651c838a0e3941e5618a3604f94964cec8764ce541f171844a16783e60f5a5aa505976e507556f582958a988962d557c3d696a547328f91c54ceca3628c97465daa52257052f727389ca1678356160893e250a5d24bd933a142850e1209472107955e55b9652960838256c555f0df838e0e29662564a602960955d51cc35698b9676594965a0c4a5ba5c2533b98289ce272859e0d585820f595864ce85465c9533b28d8a3e4ce813e51c5587577837e0e3838a57295e6988958559ec48e15f566b0b482ce16144e335484e1596d65a5a483865c4565b0df83b25a8563b58696260e59609295c2ba295556f55b96520c396753a2ce8a0b749b727389ca26d82521219573983857d558d66a5da83b25c9555f558963a596832a557556359e95620c4957159ec30e0d09679991ca3228fa62b0aca629990c0a203456e75b9966a0e597255d6c2b2094558359a9582985975998fc2ce0da8aa200f663b0db965198dd7125ad839e594663308e84bd98bc37e59a662b27389b609466272bf82e5988c076945661f040836a01d8a7e0b9660b9829635986caea7e1445f33e845d985caea984c06a0b9660f0f18585928cb6692882dd982c62297366072a38c05980ccd211365ff28d8a321ce88ad97ec75e371a2ed0bfca960bf803d97dcb2a0c065f3028809a10565eb04f95c5974ca3a28fa5d297aa5ca97bd47a4d465eb9748a3a28f931e50b94131709411979cb2a978c0a20c065df194963596ac93e250a5a97bbc7fa7bb606b27389ca81a57775dd97258a1cd528a165db3a2944d5dbcc225db65d727ea38d974ca3e974931b16d85b216a9319974ca3a28fa5d250885a64cd65d328e8a3e16885ae4d265cf28c8a3e0ac52f728e8a3e4bd8a3a28fa5ce4be85c24f165cf28e8a3e16985aa4c565cb17185be4ce65c7024a5b551ec5ba51e658328d8a3e96065c3324a5bf2c38b69513c09696d5373028803d3ddca3628e8a3e3dd937216f93253ddca3628e85c216e944d394cf76394541728d8a3a52785c650552f74e592f616d93a596ecb1e28d8a3a2ee8cb631e65b72c682ed96cc0fa05765af0258b160bb65ab14a8509969c49a09665a327389b6096659f8e391f1960c0fa960659b2948a2226388f6200659736e8db22dca0798eac95a8ea659304f9385963c2ee962cb6a961cf7e3aa6583026815d138c1de1718ed6138657f0cd8342610657b26180dd95dcaf6303502f04f884a))) (q (q (ReplayFast.packedGroup 6 0x2928f863cb8f828138a1a1e1821639e825a04687a68afa5fe23c61db89381311e9c78634f9f5a23c86561a08af22b987a633889a68b06087821896a27d88622928f868099442486608728688be1e1821648f8a3a1768de27c3931227a8c3a3148781510cdd299d5377083a1d94d7d3228219f6d4d0c5ee8f4532b0f385814c8d44296893224d7932a25a89f62148a4a3e1a0261e1a66a4d0a3ee99e93754c8d442968a63a4c8a3ee47a532325a89f69949321968e5a299ca68e27da66d9a3c78699a922d99cd22e8fb92d9926c9f6486a49a488544399c94419a2e01299d6687348a68337485967fd64039009d4d88cc5c288c667f179866199ce5a21e1a66a8fb89f625a8a4e3e1a02699c93764d0a67b375a677165a46199cc9f64b6a66f8e3925199ac52a173a6670858462846857612a825a993c10299363ef179a3ed998de6a752838e7ab65df348a5dd98ecd2298e665f1128665964c5ee198544321889f625a8a4e3e18f2e9649442996cbf204987ad510c75a1d79442889c88a889664b176865d041c1069929279995c4be993c07604c664b99292de996a656993546b3529469996e6560a8820a0948a1a4b4665725a89f64a5a6533489f31992e64a4b765df371a5dd992e5a2992a64f07392d1992e5a29728d127db92d1818c20a7b6829603ea0618b4c74e8b48749991c136209663b371896a27d8a4e3e1a02697766373719041041c10649e662f249a27596ae0267cb8a062588d22235a5aa8ae5f3321486867cc8a49041d1e204192dd98acc76983ce36277a60b20788261b588b1981cde208588be28e8a1a27a8bda1e0813292c8c76249a3454c4ca3a378931216065bb2fc9ecd590cbf237e46432fc9641041c10625a8a062938f867cb864206c81ce84592d1190e5ba7fb864196ec78693a8a0625a8a4e3e1852a17f925a96e92d22868c5e97fcd1292a65bb281896a29388b633f8d2296e65df2fc8df5973cc5e821cd129724c5f317a085972ca0625a8a4e949e5263e165bb3e1a0263e08a2e28182063748f6a96ac78e37d6527218a4a9041c86204181b207394164b44107281896a2938f863cb8f82545a5aa43290d29499236041a2e64964c5f25d9f59041ca3a28688be1e1821637885da904825a16089ea11c811a040875a2f68782041868223c88e634f8926317a34596ad2d2968c862964ca0625a8a4e960cf8695fcd2292ae0263cb8a062fca4a9950df8223c653f218a4d594ac2c612a65274b792ee8f89235926c8524d2c5c292646434b792ee49689f63f0443710d86414cdc5ae16994214c6d31a4cd9349948cd12348a06648b650f84e8df992fc5b6371a1ea4129052416a0263f98efe37d8cb23608641598ca06164966290de13a18f602b25f888680a633b1d7813e09ba27220053a33448d2281993a13b4ced21374993264a3397f6c6427f68ef226589aa90d64730648e5e545a04e09d89ae88b645b17d901d59dca1225c9675914c206169858e3a05df740a8df577bdbfa6029ce968eda66687837e68e5cf773d9d2e77d854a7915cf777b9d221509cf577bc54e1519ded900dd0a3609d558e5c67a23089517f1dfc62b7a6058deddd63339de18d3c3c60f085098c8ca7e2a38b9978dc2d20b285056a9dd8a76788d26a95ab36ac9e3a2349e496abde366ab88d2786533716993358bbc20e0b4847e2aa9f358aec8b627f8f1d362cd8a23e8d95889cc5a8cf620f081a34d236c962236620312f84aa341847d878c14e7c7614716a8592851601735285b680561832868216856c1ce094614735289fe348a015848ca061a1a10583dc36204c609f344a067284a06581aca06348868681b8f033c088d5819c972073a085818c1ea068803d811cb562d491f94cdc5a216a9335810c682582600b352a0f57aeca0691c5ea3259a225751c1de8104ffb2b78ff90bfc2ca0bf5c8716ca5c96efc0660345b4f0cfa57d676cbc695d580b0dba4593dee4424b54cff256a20122ec8ba3de46d322e8cfd19cc6721b448df2be88dd5ddcdc6811576f2c7a5291deca0e943414b1de81495ccca1e8835713260a1590a4c1ee0a44f9728e8f95517c972517570b0aaa09d5becdd616aa22d5abc47282456a737185b68024e833a0827535bc82220786e692f4a47291886a3e38fe632c4d6735b8d66825a06638b500322f90015a8d51628b8dd280882062418f695a6cd4a8489fd13facfea1e8569712f84aa3418d415a3c6765a1ca1a59dc1ce239566f375a2ed598c59291c565b6d3862618a9b21594de0e664879e780564b7519dbe0dc9e61590ca0637d89a61eb811a09256372fc8bea463562f08585da8de56272e395667ae561f2f98d227b35613412a02637d560f19d867e860560b25c8a0a7fc55f33489ec557ac6862fc99d9579cdee27a55df257896e46848db34888d9575de9e76e8c8a7a855d30058a860b955cf4388b52427556794991a9384d80a5598e126ef833260555cb950a53d571c5c228a891209c55c3) (ReplayFast.packedGroup 6 0x42fc62209887a628482ae1e194a20858256821858637090bd528ca062fc94ba236954e52885c258450bf42f92d1995c4a251ac62209887a60aba39d340cd0237b532b04f8801190c786190932a51a8be630282ae6e7654302680d1584cdc6584638b2f99b995dad2da1a1929d51ad32a0ab8a12844976a950851209481fa279852a51a8a66249a38951ac6429549469950e5424ca8a120ab8252084824a1e1a655954cd224b465434ca82ae284a1125da86421e18d7e344957a09481fa279a54214aa55299c53933538d4a4e4667729f8a9e35066731448a120ab946a2998926919864a38a546b99a8a2e52e946a363900e96a92d199ac9624b4546b3539469950d32a0ab976a0929f8a95065532f99b9d950ca120ab8d7e094820e844969612a8a8211f85de926c2ae198600b29f83694cad32a18882621e28be65da86421e18c0a8d49ecd4cae67218882621e28be65daa442190878635f8d1255e932a144864e195848a79fa1a67a39de2926a4127af8b56324a00a501532b35f976a1e1864255e8d1299c8622098878a2f98a0695086527a3a552085a66a9a39f0e3789329954cd7e1e1957a9a26543197a3b299d635334892cd8acc062821557b55ea4c55dad76a25c82ae2868786092825292ca2b17c8ca064b092ee7c8a35287a54bb3748dc652e576b286864218882621e1878a2f9976a3029e7e954a1121959de2950a6930e59c55954c622098878a2f98786190976a3029e7e35f9b9e1939e8e9269f6e9548b9e7af649b122a49a77f6543286849e950576b18882621e28be628688be19087863178d3e99c8c0a5daa68a0859fee8ec86527a3a68e97f8de2904a2762f289ea0b4867e820668f4b985c648c668b2f993fe79f667b35c8e3199dc59e99d85e64958dd237d9026545a2e648c667799d902637d8dd237194b199de04e87a92e599cc78618882621e28be61908c0a6e75613584a1e998ec91e27a649b150925586eca3a7d8810227a8dde0da60c348c851e482569b2bb8af223c557b2a08a9e2ff53ff1659255402ca0628b900a34892da4ae928e8308dc61d780ce412957a3c7500b0778d4e91e8a06363900a40395167cb827e04f951d190c6220988c7e1e982ae8a9a4ee8e7969a91e80e219053a391e920684891f9190c2ae28482522798a66249a38a0ab824a1e18a12094821204c8076001a4ee14a851208381fa29a882a844a2a635f864234484ba11f8a822a48b9a0c093a21128e114e8cd220778d4e4e8a1ba4ff46433538d8e4038f2e80986415a6c6220988c7e1e982ae284a11209489e68e786220988c7e1e98a120aba2a693b852a1448a66249a47a281a38a48f921a165a5225a6639f1128669883ca2e883551f4aea1024a249b3258896e54747a71e9878a47781b2218941607391d91e2c7a6041878a8e789b1925c832935639f06ca39e073a3ce8f8a4964b6639f06c896a073a39e925c862505639f27da39d26cc78a1e9810606c8a0626ca3ce4b9a0c24129f2e07392bf910a1164b349b328b92560818dd207392ce96aa4951e2c7a64af878a06c886250581ce48b478b04187a64af878a14a89b18e1ddf636349b326c85ce07381c2071846215d84fa0b3a63a87dd0ba8e16087040813126cc5fe06c886250581ce4b6478b06c81ce8fba08625a89f628b92624b6820637488b6505a116236878a3d689b14afc7a6041923287d81b24af925608585ce07384624b3857e37090bd4afca2e08185c2375a22e41281ce92650bf2fc88d91e9c7a647792be1e9810642fa3ce4b985c6174844a482842a76a65437dba541949e11a84464c72bb8d418a1dd2a73c83966f950bf495a2864b985ee0818dd242f90c228ba2e639da4c6926e5aa4b3624f1939b714afc7a64af91dd4d7ca1a27a52bf1e99232041878699a852a495a24e4b985e635c935e38c8cbe33283ce314a66220d92bd893cdd228185c29a2a1e987de3ee4b9617f348a1f57a8ca067a85f5b743838e78b5443281944139ec15600f47a71e981068938e7a25a91ce27d88522928d4e4738f8a3e8a17e3e1878692a8d1234891da2869f5985fc51285f5ea3804944139edea2077896a27d87862188a4a3e095163cfa04e9268216949a0c23448d224a792da8c28a1a7d688f239e92ca09686568af8c5a2bc8ae6338666f28688f17a8c96a27d8862292a3ce3e095168b9908a4209ea2994c5ee931624f1e98106893896a27d88622928f8692a8d123489f6e47665ff1769f0d973d442494649b545a0e6968624f25a89f6893a49a3448d227dba39f49488628e7649b893a499968e2e6498649b25a89f6293896a3e08f8a5458fa2861a2e647c624f25a89f69728d123489f6e839a3ce4b6617f85f91bd7a8d2527a89245821c9f698e8fc249453231b68b3d359cd668f447a704193221e991c21e18a1a14aa5cd4d7c5e619747a704193224d787a625a89f62188a4a3e18786286852a97f9f591fcc9261fc47a725aa086352a49a352896a27d8862)) (q (ReplayFast.packedGroup 6 0x18ccd222818a2e35285b637196128058f1e412904e7cba5aa3e8940623581fe0808d8e01681b61e7879218c8e6a91c813a38e4d971698592837a1463bc929e18f8a5a11192951c4e47a37e8f5a1c48f023654f5b2168a0634892ba1d7a35a3d08f533cba6593c0e47a28187123d68f1e3d4a3ca494924e1a18f013d6d04a4149f2e3d2a35a5474f534b692ca5da8f038d6a3522354713281871281b4dfb216a47a2818dfa3c08d9634892524b484462f98b5292f8cb24b68fe217f8fa283a922d365ca0636592d249686862358f528138f1e4bb85fe48d8d4e146a1213c7c5b687a4f0391e8dfa2168a12296888e3c78d2249492da16da1ea4168efe3c08df278f8fbe17da5213c0ca122968f013c7c85a2fca47a28196124b6976a2358f5e3d68f3240ca29537eca0614fa06a1c4a5cd1e3ce621e18dfa1e3928a42f890304f875e2818a2e08185a637482762408e762418f1d1e3cbf21e34f273e8a2691e3c78e281885a1e1967692a8682493875e3faa3591e3c96e2819f161c4e6c216485a6081885a281902640e903e54596a23c98efe80882761e3863e243816e1c44dfb2818e62284878637ea0424a58a5a4a785b687a904a809a06692a8d1281b9245810c7861118fde42fe4aa4914fdf169966137ece62810a09e365c4462168be62d48cb23f88fa23fb8f263f7a0263cb8fda545896e2818dfa37d90be36589ae26481621898275810e6c61e1a0428278a12296a6c9584c5b658466cb2818786166a01692a92619b1cbf29b0cdd216485a62818e0240fa6bf3bfa17f10c863d83acd4e146a0e9810e4aa496602b305a3457c5e09e81b4f032818f0216d8dc687a904a809859a3804f0391e8a065da92da1668d223c08df9398e6c285f927a219812610ea0429af8e623f78b423818c167c5926e7f9c13e0645f177c5a02a04d9fe59b0e17e49e92662d4a6bf2f9886610ea0423f78cb185fe17e9aeca1280b66a720d880185fe6ba490926621681262fca6a685f92719a9c78692a635b216875e8d664ab085a6a5810cf2e0498bf292aa57e1ea8d1281092719aeca1280b926621681262fc944240e8f361ea86821a1967649c66b7302a6b31669e7d9abc4329ab63cb181a3c99abc59a2fca50e191564316696418a6cf2e809a2999aac97e29762cb8948259876c46217da1d9403c9fe2f98d228b28d8e8e181b2403825a3cb811a26466a70738a1209693a325ca4b24e866a32bc8ade1d0669f3d78f322fc87a19a6cd721848e359a5cd72184a3d19a2c9ae09b4a5b314888e9078a5a297490328b89018cece6206449031d7813e20da33a09b89023c78e75995ca1299566732848972995c88629760ab35c861238c52bf0db9c2d18dca0618d864249d859a2fc92be48ca03314685ae077a0a94afc46217f92e635285b6371961280c92be344851212c601b353851a36352bf06c81ce4b392be348a0198d0c51a0779fdd18dc64249d92568d086358b1cb4a8b14637510903e3bf8636148920918dc58e18d8426482662f073a5398bcc9c28bc65bb12f8aee5a565933488dfd82aca06166863a82a9fdd954c9e2096653b34f9f6982acef226b8bf282a64cf3928ea51bac6ea2cf646708489e98d4cf4a3d7634349d85a649562f32798259875cb360c055e72aa8aa219f95e5847ca862a58b8d837ca2e0818dd296a60cb0339205830c0868bc60af32e8e25811c2ae9194ed701ca085137ced617184dd7ffe53a12b5e2b29f8a8237b569b28688f27db969a8d0557b7049d0e0df9e15317ca1a0738c5d4e8c97282ba1d6517504708d89e91eccbc60da47ab1ea898e1ec47a71e985c216e94651e9d4b21719419190c6421e990454ccc5da98b8a651e9c7a67ff8be60ab8a1231f8d7e81198ba2e750474e8a3524cc472b1ca90454ccc6424e8933255e82ae1e98be678a557b28482ae1e98be631f878635f957a869a04762ea0467af5e2b7ff9b9951acc7e3025407258a1154ccd3a219087a62f981b2501822e51a8dc2374925678a864e4cc5e2b06c8be651a8dd24958dc6370822e31f878683292e68308c0a78a60c317fa0c1832c49615f86528ec540719087a62f994066e686427ffc7a631f87863025fab0858de216054074e886421e98be631f8a061e18d7e55ea1a6128940617b8a0619087a62f98d7e1e193a231f957a86984a2501849606ca4124958dd251ac8da4b354071989ebe1678b5658494054e8c1ce19050bf25b8b52215a0c91e9c1ce1e9a55242f500b5f8a4ce6cf47a718882621e98a120ab8a66249a2a6073a41e281900a7ff90be348a5ce4ae928e481903a3c9a14d42fc62209887a60ab90be6e9500b18882621e98a120aba2a6073946a907851242f87866e981c6121852a4028216095a0867ea500b348945a03892da94893a249485c6081900951ac1ce42f946a9548786302a5b9553c5ce847a0dd42fc62209887a60ab84a296490bd52ed206147922d42fc1ce12581c634481b299590bd528c92624a8501) (ReplayFast.packedGroup 6 0x26b9246242a10a3448d222389251172c13e27e896a21d8a223e28fa23e1a0263e08f3e2438912077880220289aa2698762307902e84285ca3458d1e3e98ee51c3c70e119475b209894638c470f25a88762888f82545a2e60818f8a3c88fa21e186221d6876a31d85e688392222d4852609b813620986c21c580ce47b452724389121c5870e3618d9203380ca2b58d221498ede1a5620f883875b290a6ce1bc88ae25a88762888f8e3f9a6d62d4896a21d8a223e38fe63e28f223e88f823cf9516287813e1b1a5728c2880a1c3875a244868236187de1f88d122f8823a23ca22a32c66cf25a88762888f82545a2e60818f8a3e88f868098f3e9b3922a488813e27e8dd209b890e244880a8428d1234888e248b610b8428d859b3c20625a88762888f8e3f98f82545a6ce09b813e9b5d202110a6d32d58bea32c66cf35c85ee25a88762888f823cf890e9b4a6ce4a266d3244896a21d8a223e28fa29b492022d58d863448d2223892b99b4c5ee35c890e25a88762888f823cfa6cf04f880a3058e3188ac44232492063488d85119c466212886e4b08c761799295119d25a25a8a223e095168b9846648da20f31da6c1179c76a21ea33d119c96a288a6ce49685e635c896a2888f8a3c88f868098f823cf9516287820643490ca4b089fa04f826e14a81d2241890e1428502883880a0bd82fa48384661d68c168538e364a5a0961a7a6d288a87ed9b4cdd22f890159b3cf82545925a8b992359b2ca36312a0d9237c9de1fa889627989de23782599adc84a27d8a4a3e095163cfa6b51e3c6a61e366c7220876a3128a361b58c3e8368bfa1a79f05836cab67cea0d99b0cd721798e319adc75e9abc13e8ba66a704da2059a2ca1e1a68b3a08e87e191ae3a62518c5291a63a71da88828e966730739409954e5521f866572dd87494d2d23e4d2921911dc47606b589f6279c3e0c39cb9291cb522916257089a25600f616b2d5a16980dc5f680d6647820966196acaf23f3653b085966951ecfe251e942d948c3866c164bf23986aa00f64ab0118ad20b7647b1469231237c7ee02088dd3baceea3aa647318c93d9918d7e26bb830e6bf645307785ae09e64373a382dd90ac2d20b2850d4cdc5b64cd640718c92858e1c31a971636f189862e6c963535969b5d8cec2d20b385758c7c37e6c662cb2708e298a6c36210762972bc8aee7fc626b3d38e8609b61eb2bc8c01876cb3a12888e1856ca8e300614b27e896a098878a2f9885e292a29a3e14f5787a8f56501613b2788255848caa630050171658e01236d416236882a405446b2ad8d3211a61073528dc684190321e4a38583ac09a00f609f258a40581be31e1f8606b348a06d3c9cf2618e41bb0b0819e3b28e4e06e81b60168cfd810c86226460331819f0d805ca1a85646471668432191502321a90217f7c59a6dc56a35a8945d7f6c44618f46432808d221905f2308195857c5cf1e4168efe16d9e3f166a17d691c59a10ca1495dac44604fa4515a8c7c60924783284a11103fc0fe1e04a5b2968c5222389be27088162518e25598cc628d1561325a9035547c1b2501ca0250152ff24b89e9362d2fe3625413280a06d42fd0be5438b5e4f750bf2d58b524f250b3181a41142ac592374a43637f509b21ba55d425cab62fd904f1db83662f7503727e8a4d40cc96a90a4f273c99fdd264cbf2049899218d502731d88a5403cc5a3384f273bd88fe3c94feb07786c61c44fe317194113f7c75e9a94fbf27888153eae53a8204f5f661985e0589a451c4c13e1d787113cec13e09e4f332d5810509fd516077820616ea20e09f875a9914f2b2bc86ad190c59a8054637281859a9184633190863218d4e6b1d7813e9a94e633528fa937ec43a32c4d972d08d1236147a33bf8f391c4c27a89ca6a518cce6228187121e88632348a6ba4b488661118be692f8fde4b6925217fa03294846331e88e623d78e6a18ca6ae1468d9617f922a37e922d365cd964948dfa4934e6b1c4897e995463318c92da4b28dfb04f8836049843295fa33918ccdfa42a90b24ae896218c47a382787a137ec13e1d785b63c790524158f4a7faa6a624382791e8cdfa1c4a40e22f8e622848a321e18f5e39a967607386821e88d9716989024b0844659847a33658a06493925a1d7813e20d8be61e88f2a3cc95163cf90369a98df6243a6893d6e06e84e86393c0cbda1e04e6b3d78dfa1c4a40e2818e622848e6a3fd882a59d81ce1a08f021468f5a16d96122f9925a7c882168db4f5b49882163d682593c0ca063c08216096811a3ef85b65848be67c84fbf04692ee3d684462f985ae0779fd93d7e6ba1c44f5b1e1a1da48f4f0339a924e498875e04f8d4a3c7904e4148fa23d28d8e23da6a539aca06164890280592c937ee6721c44d970858de28b2478f7ce89e91c4ce621e1878e91e87124a3909642686324a78d964a28902491a3ca4a58be69ad4d97425909a18c929e2848d964918216296929621985fe4888d4e146900d)))) (q (q (q (ReplayFast.packedGroup 6 0x99c922a2ce811a2128c261d9922206285260328b4e3929f523b28d1611586d1365c96a40d8f823cf951628b8fa63658eb93e9c96a40d8f8a3e88f868098f8227e88b633f8d223d98df63618be22d086fa33988964884d97085907241e8a1e1e381ce48a8b3a212a30a4884c5f173852a073a6652c4c52a0738c351aac1ce2ce812214a8a1e11286aa23c84be0b1867613f46ab3448df63618be22d08ce620a88824e6a30a4e744ff287a08a23c892624a86aa14282f68dd414f2908622098811e31f878a25a814e4ad90363e095168fb92268b98c5697f9249053ca4218882620478c7e1e2896a28b8a1e13f90f243a90363e08f8a5458f3e3e8814e908923e0778c5e0858b123ae878e4b2884a04fa30a3f5929e1b08896238869a25d8d961d0478f22f8a361da8882312878d2c4c96a40d8f8a3e88f867cb8f823488b11053c96a13f90363e19f2e27e811e3e9814d26bca3684b49a7212813e3cf951626b89a68ba4fa714a8c3606c81ce84592d930dc462287940a12a84b204ba625053c96a40d8f8a3c88f8281390ea43c8a1e49881229a18c360738b3a4a78fa61da8882316a2068748156053892292f4fa74b2a14e48544ff047a3ce13f811e91a896a3e981ce2ce90363e095163cf8fae493921a491884a077a3093ebe2e641e90729944fa713f811e0988a421888c7e1e2896a28b90363e08f863e295167cb8fa23e98d229a0921a0778d4e2c4e1862c48d853e9d22e8b992513b9df5a7854edf1daa22532cca361da88823129f062fe8bf683644ff8fb811f32c811e4bba3e248d8d4a25a852a4bb89fa83ba38e16784fe4964e7f1da887a9a24e7b04fa2dd32cc11e25a8cb208589fa40d8f823e18f8a813a0263e89fee21d8ede3488eba286a6720738e7e39e4edf908a3723618b564854ebb48ba3e24b64e7b2908d125a69f6e22c887639e4e7f34488f21f587c639ede6a37c9ead37ec7ce1ef8815373c14e39e4cb3047896a27e90363e09516317887632ca4224d24cb325a90363e38fe627e852a177865e2d284229b44c5f8f8a5a130dd25288c92d92d2e59e4854b47785880b78b83b2704470f28789e208c87ed0efc2fa106413b1c38d1d047c11e3788a4204e880a25a90363e28fa228e85fe48d83be861920d2c4c9fa25a88b68458cfe3d9805a2b18b121be899f2da868e19ccf0a3ed43bf3448d2211992d104ec11e0858de2176858217f86720ef813a22f8a1a99c9312981413b25a90363e28fa23e1a0267cb8f8227e85da3828dfa305a3463518d868428b522d18b4a26b8dce3728c36267922e077813930dc9fa25a88b68458cfe19b805a04e81d607781b641b85cb3938f7104ed51628b8f6604e826d0efc5da904847217f8216378966a28e8a1e172887625a90363e38fe63e28fa23e1a0263e0951627e821637885da16083560ef922e0778d4e3618b524a38bea3818df630589ae179826e04f92b90efca1e21d896a40d8f8e3f98f868099f2e3ae89fa8458cfe06c866e016825a0468bea10e8df632c83be3738dca2d58b462d282b63eb82dd19cc11e17f896a40d8f8a3e8821637885da160a41235f8d123488c3619c8a1a31781ce144865612090227db8e2e0fc80e22e78e1247e4c373488d1217f8de228e846619cd22e85a920504ec13e04e8c3619c8fd1172c8be11989ea34f867e1724dfb25a90363e38fe621d8e05347c84a8b547af04fa2d91b2ca1a99c45cb1dba645119ca1e08588be99c81ce7ec88f109cc1f2142411f11985ca047896a93a8a223e095168b985ee290880a3e189fa3478a4225aa4ea2888f863e0951627e8272244a026374880a8b98f9a399820609d859e1b28dfa8378be637d8d121eb922e0738c5e7db851239f92211ebc7ae9734dfb42990a24898c769a6814e055812227089e600f81c647f825a110a0e109cc80a8b9820609c826e1678d1f04d86c9202c6220988d1d1b2e02637486ca4898c768378be6983922e37d892686846cb35ca629048c1c24dd411f17287f61198e0a29086ca25a88762888f8e3f98f8a3e88f86809924a27d908641f86222908be6202a14a37d811e04889ae3738dca37ea2fe32c94922d18b4a3e98fca30d4dfb24481da075a2c6361480b25a8d12348925228681ce3179f6e144902249146cb18882621b245cb11986222908262172880a347c78a4ab480b25a88762888f82545a2e63e28fa23e1a0263cf820627e8dd23478df62f992a204f826e24389128428809347c96a3448d22347a6b64a987ae4894d1f48a92ba1ebc52a31745cb1888a4209885ca1b2c78a52245cb25a88762888f868098f2e3e08f3e5458e0a18889fa41f9086492924e2f9a6b61d785ca89fa2d626b820207f87ae1b386ca3068df60488d163479f511d8c76a21e85e61fa8c1688d470f2438809119c96a11988762888f8e3f9870e1d88c7617992462d48bea37e4763382862225a88762888f8a3e88f868098f823cf951641f908649389fa04f85ca09ba30a89fa2d6) (ReplayFast.packedGroup 6 0x3f48f824269ede07f88ea4a34fd73f48f827b781fe06d86a631a92513f4c1fe0988a420ac95163f4846a8b9a3c248f4fd306d826229082b207f926283ca3c24864faf248a26131cc8ea07f4c6b25e88962e2869a2ce874a1d080a66ef4c4b14c8c691a9d09a491446b081a04e5458dd657141ff365846a07f8d9631c81b611a86a63eb95163f49f1a04d8c4a4974fd33658a4290e90363e1a02627e925e8e3826a55641ff3e081fd31cc46a31c46a704f884a41b8f825458fd252fa2ce52d446b06d8d963f5876a220846a88989fa290a43a2938f825459022497446b36581b63f58e7e405826229082b21a98469408e6a6312c20609d85c24bc46a728d88be28789e6579888214a81220738766096812a04b803e1b98c3e3408dee34284b111ac6a622f876a2208c4a28789ae08b82321f887ea19d8bf614a876611a5017497820640595163e0909a50e9ef254a50178b992393f5c1b63658fae212906e3e095164978fd308195864bc4faf526a5d655246cf07786cd265c13e2128e4a288899626388f609da2724ca480723f880538dc996294480704fa26a201413b04f884a3928a521678f8238d95163cf8c1604e4f7383c8c652ecc5b63718bb240d88fa28a8b4e4164bb316d8bb1392c84a294890e3e04e1783c8e073bb9e3d380cbfa33c4d3f181a345349cc568be4d1f0ea991931ccd964ba88764bc81fe3e095163cf8e7a4b18e7e4a692122e780e20338b5a62a4c673e08a51307cb7a36e4c1b70486566ff4b1319f86761fb4467635817a69042673e49035075cdc638541b7075826229082b236585fe800923a07790de43585da3788a3a0858a1e8fa826607f92ea4b5843a3e388763f98e0606d8c164b18e361daa2e1099c21637885da1608366904847259a8a1e28e8c5e0738e021198d3e09946cf3549ef509bcb8a1d242038cd9055075c26229082b27fb8b1236581d67b781fe23a906e21d92d107fd06e21d92e9075c26229082b2174a33a2c482162878d963e09516813901614d81fe21d81d64bb41ff3658a1e0988a420ac8b1240588ea14d8f8e3f98f9a3998f8a3c88f828138f3e5458c7248f92da43b90e64bb81de256921611081b64b2876a1d88c664a741b72568f9a3998f867cb8f823cf951604f8d1e3f58c1e30681b6065826e1b3811a010820207f940a39281b2349a43d31cca1e7b5923648b8e7a256922a1da91ee11087624888c670338b5a0658cae1c5813695b47631109f1a179887a1d881360f99d76046a165075c86e21d9ed6075913650d8a361da8dc626185e63058c723198e0e836a07a3518b8636d4d273468d263dc4b132c48fad30dcafa1f74b130988a420ac85ce085846215f8de615d852a13e81228ce844a0bd83628ee8c362c481c600f8a86350a1513ebc26229082b23658fad243cf3e545813e09e8276243a16d3ebca1e085844a174a33a3eba3ba3f4902241b4faf316902e3eb506f27e8a5140bc9de220a1d2312867a7ce8bfa1f78ae63394fd31748f82112a3ba3f4502321292c5405cf823f4e04e545923a7b592f13ebca361da88824bfa1d10efc5f60efa03d3eac3967114fa725285093dac1c60964f673e68efe06e4ebb24a850d380c9265a38fa9140c5121404d970988a4204782b133fcf2e809a041045c7720454c5f230a3d9309c38a73c4bb33e68b4f3bf9e3d2d2cf9a1489a45291c96a88749078f584a9236c216118a05d235c84a53148bb79e9d260de9d9d22dc9fa7f4478b10e8a451d9c2d294a46fb3e1a0261b4c9fa09a46ab1da881d172df26380452727c88d513fc8ca231847d115cf86809826b3748bea405426759a9661076c59a2fa9e7d075c876212944906ec58e85f41b72129fe5053c59a7fd411f0478c7e05381b62908622098878a8f89226352896a27e903683ba38e3e1859e4929f2e14a8c5e99992a606ca11506dc14e04781ba076826a11581d6241a3e2352896a28b89fa40d8dc683ba38e3e08f863e28f92099907e42192528139f2e8098fa23daa11633f8d223838bb206d445709a81ce2cea3e23828a42188826231f878a25a89fa40da38e3e292463e88f2221b85262d78b4909acd4a25a8a2e87389fa40d8dc61128f823e18f8a813a0263e88e0e305845649488b633f8d223d98df636186fa2f88b4209a9245115c96a40d8f8a3c88fa23e1a0263e08f3e54585de27e908a420812214a81ce1aa8b3a13f9246344886e8c141db047814e07681b909ac89633941db173a33a0858a1e14a81221188b1215f857613e8dc22778c3606c823a07188da87d41bb8f88d4a3828a42188826231f878a25a89fa40d8dc68e38f82486a04e383844a3058d963528dc625a90363e0a04e3838a2e27e890683b82663da8bb209a81d60768f8a3e88f868099f2e3e4a38e8f8906e41d8e0a1158eba8458cfe34881b706e805a37d8d8622e81b62af8b0e17244573528dc625a90363e0a04e3838bb248682163e68e663e28f223e8907241b907641e8a1e1e381ce)) (q (ReplayFast.packedGroup 6 0x2c59d3589de2766b383ae6c162770e283826b6626b1268249899ccd230262633358c0988ddb0e0e29b65556d55a6c4838a6da555b0ee955941dd0766c0db0288d83a20dd9b0588dd8f60dc98e96c0d0766c098ee0e29b25838ca9e303507788ba236838837241d62431bc80d588de22e6c09ace0e59b0588be62288ae22a88b9b120dc9b6988bc3a60de9b0588adb026cd838e6c948ef7d988ed887c2b27f7621b25f9ef1221c97e221a3e68cf620f261a26587fe23a035806209361fb87b89517f5c5b67f561f716d846a164a1791eac1262fc87a9873c75e99661af3569ed636a4f8f1468f8d258c962868cd22352a1ad828cd22828618715ba24185fcd5a89e475b91f875985bc842886616b25b8d228d561677b683de7d15f6b0739f69856cfa28274cff33f8f85852ca4e9af8f9984dcae636a612f0aba4ed0aac20a17582a9845c9861d460f30b482ca13e4fe72b18fe583bc222378860a160472724e8922252892e2c887262e560e78399bba0ca989d839c2d60d0989d74dc2ee9618b6560cdd361c19831421c5222d78d4a42160e36c09b260df9ad1837cd9618c5fd7371859a7f5a22d7efdf622f19fbe0da60cb0b482ce16254077cb94050a4c20a0a460c710c842a10e93bd822d8ee05897d1820cba218c90bd818c31252f605f03f89e9814ca7a85644170b282ce105604b1f38c09810c5fa812580b810a45e6029cd9810dbea709837a6f45fe77859c2e0c29cb57f8c00e11f5fd37a18d8279c5f5b0ce83226ed4cc33309ed50aac2aa2849f597f2c5d60a88661099c26640e5f6f17aa65d7d6c2527e7922307192217d4c96621494427c9a4d5140cf825458206169a02207485017c6c88e8825f033fc8ab57bdc9827bcca120a98a657b5ce56376a2f9507c6125075c1b3659fdd5bec96a87f96f96d1c1ee4055ac3180857d4ddc60e4dd5ab779f9c2e6a6c38674a5a472fe8ab5644cd362b78dad643c66e8e0565b8d4965a8db9b495a9c5d20da566b3568e31598e0ca4a346bb2b986b93a7c8d27eb8e9e34a55c76bba31e6dc55876da837e6c4555b0e49b05552c0ba0c080b6254552b0ec9b3552fe5da0b754b7533884253b549f006a0c5526db3e68481666415497006800a034548b93fa5320ee838e643547f015805e6b0544b51280560179ab5512da9a0169c1950ec00a0b95437279829d4e7cae62e6539b17aa46d4ddc1ee056934b082829d137cd5213753436dfa4f66d153370c38332724532b4b6a2d222c531b6238706796531300c801604c52ff00b801204c52db261898222c52bb0178f0a2fb868d1ddc77620952533248c9e7b2508725aa425064e512064507341c9085493c60a088a2767c3894e87e523f7f88d8548bd22e7758c8e771522f3258c927a9522308ea061486cabe2c5870a3268b6947ccac629591371a391273c28e9943bcada90d50776b6836e6c14d1f41d8d1d43ac2223789f0282350e72f58369437ca3e0828c5d154d0da81496f9140cf823e68ee23bf855218e845214050db25a8a210a3c20a7e7a2b60a350d726090a32848a5d421dad26b5834a6b9507f082829541dd07641f83960e699b941fd07665e83ae95650770ec83b60e7996d347d07634799120eea559347c3a634750776fe992a0e89c2541cd0720cd832e6d450736cc833e6c850372cda35d40bcf3e545a6ad3fbc9f62188a511ffcfda3fb8f3e3e48a52288898e23d87fd38dccee33a88072b78b991c5c84a1c58f8238d8805408ca120ab8a65405c2a67b64ffb0108abe1e78fe71c1868d3f5c5b27f597753e3c5a27f2490724184b139fc206169827539ecd5a8e64e4b5458eee06e47af2e18b7a82547173cf95161eb445710fa3c509ac45629082620ac81fe09a884a21b88764a287164b0426b06d8456392924e07f8a4209882b227e8a5227e8f86809853209a92c1392c1fe3568e4a3e0906d201ca52288898e2014e4b04f95163cf890e1678e32305a2d9265c90e3e08995115cd964b1884a06d925e07f8a4209882b23928dde39e89fa17ba3d21154e7b0818d9643890da2498d72820923a07785ba527a62e4b54e4b36581b649781fe29082620ac89fa17b8e2a35c8e4a16e9239115ca5211592e935ac2168bb4c734cd9319319c9863fe4527256852511ecd6a11e49b325a89b1266c67a44948ff27e96a523ec842266476387a87e11c5cd5a14da00d14ccd5a4d041ff07f88fa14ca5d64bb88ea4b686c37b789f211546a71be8a2114cc8fa07f81b61a992620988a420ac81b628786c2494925a25689f27b788768398f823e68f8e48695163cf8e663f9853239e924e1d891f11b0c1b639f86c2496924e04f89fa8b38c651b0c87621294951a9c1b649881b623e88fe1a98f823cf95164968e7a4938c72494895a3e68e663e28f228138dc61da92463f491f21108b5a065871604d86c13f4d24631ac0ce47c46c31b0890a8b0882523fc87621b947d23ec1fe3f48f827b78fd64058c6a40d88fe23ea1364b65017) (ReplayFast.packedGroup 6 0x6e86fa37f917a25a884a28885523e08f86545a026444897642e89f281a517b45e81b937fc1ba37f917b40a90c126cc9b281a4f2335386763e38ef63e8a01a8278d12557919937fc6fa42490b625a917a2128a223e1a026374859227ea06a37f8d123c8555f25da41945ecf8e3be8f9221290d9444d0f228e8d728e5a356074a022418502b19d801619e802625f889e55749b340aa09d1bec442438450318c918906ec50211081ba42490b6444917a1be8aaa2a18502110909206e9112350a11e26c956657c919926cd0b6110909206e8502444917a21189b21a9517b45f91b646a919e20ea3aa348a3723e15113434844242d91121bed1ae46088461bea55d444c44284786762868dd216481ce23c8d124449ff655951131639e71362c20a579450306e909211085020a9a2a220090e243490ba41e859211195ce348851a1688d89140c02611090b600c815e2008aaa2a18d4284790e241890d242e813e5738d226a041bb424844242d803200981ba44485020578aaa2a1880235090e242e9062348913b04f9a89444ca1242d844214f8aa22aa880237b90de44e917a4648902444517b2848aaa14f8aa237b90de45e9102445a146441517b2908632429513b284853e2308a32579867619f889a1f882327f7511b10ca1f506ed09206e917a11091821648dd219d9ff63448d2259b917506ed0c27d481b93c8c67659b912d06ed0c2424844206e909a3e1a026374859227ea2b906ed0b642490c220ea3d6163853e2a880320da90b620e89661108a223e28f9a3c88efe06ea3da108863e9a585a244ea14e44663db3158a9600984129a5830106ec59e06e63d714f858e2a880320da8a1e19d88c25c99d2a79a95e66dc82321c399c63358376768639374a9da20de9e7d8aecdfe34486764648d22461966f073a66d582d68e466555f0348745517c9765a348ff51784a6582480325c968d140e4e27bc4443140909242da2ba21288fe20080160098442035909e41a80ce557444323f8d5a28e89868e5844200e80269b08e3217c81f5110c8fe3568a3a261a39659b867a19d802600580d21d38b4242da2ba2128c16434906a11087fe32b566f2618676005867a2e2a2d61d3555f14ca39123fd0b643ca2ba27ea38e55788fe212966e44085e2080912959bd0f28ae89fa8e38aaa14f8aa237b8a1e4379061557c8fe8ae850243c853e2a88aaa4558dee27ea38e55790f923fc502424a2ba42d90f227d875e59b88fe43463c7178923523fc5361e190b68ae884a200801600988fe36b80d22e288a241a909e55bc0ce62848ff42da2ba1e1880243c8dd634e956e22888fe418884a0a89b897ccc95a7cc63c342d8aa22a58c7e3088c7a22a9eb18aec8024305ee38ea8f863cb89f2873555f28790dd522d5c25224e4b0c0841d080c20285c4a270f88e2923fc75e0818a2642e90f28ae8e767c84803140a01e4244503140906208185a642d813e3928275140c5027bd90c1140c80242d90620818dd216489fa23f90f235686123e085025459ee241e4613958955e29445031848501200d0b620089fa35688ea42ea3c23e1a0261b480e643463c3958a3aa557d09e20a884655790d1200c53e42d8aa22aa8dd227e8dee43c85aa08290de2868a1e42e90a625688321d7a49690b90423e0907a242860e3cf880155bc67619e89862e2956e1d3628b260a0bd200c80207ba2898e6c592905639322b98a18e0c67619f8a1e1f7637735680e5317ca322848216317635f358a35d8dce026504636f28f8222317610734889fa25aa1058d7ca32260a3958b1c5367f25587561a2c58d5ca3e07ba395272c9d62728951064c19229263532838a5d8d1df9281f4ac32b087066c1633f2608da98cdc3f6197631f28782558c4c16669a625726f8825891c07e0b9577f059977d854e162854617b24a85ea405425f1b1883e308825e8915d77056a311553e53a895503727a87b689449a311aa179245c52a55348fb23e8916268a3653c4c02200b815e105458b3c4903515ec57a1624bdf2708bdd726dafa0cf9ac90cbc32e75d9c9a0c19c050cbc32e6fc83166ee432f0c2832e720630b0d985898c1e53611f84be00382e53f9c04a3f94e032e08e018bfc02600e81f68e562ef7d6981171dcd5a59aa39238a454b7189c7e1529c751acc0821ac478f285878d072c2a217a81c98aac44a8aa62eb2b88d422a48b990a3c20a7e7828e01c82518b8e4ce96d4d032b78cb630044b73408dee34284b58b7cae68af44f725484f687562db2c5832a2daa5867b45fb301e9fb28944e3b0af80f60238e3989fcf9e30c5faf0d491f92fbc32a2fb5b17018a5412fbcb161c1804a2b391f22958bee9625acf6b3838e6dc5b070169fad6b3e27e6b38be25569f8a6c58df26c162d702780d18b4c3122c5809696347331cc80e18b3cb160259d3563ac6f21f1a2bd117c19e117555b55698f663a838e64062c76b39aea0e39ad98b0c8d26e05587561a27f0eca52143bd0ee3ed627b))) (q (q (ReplayFast.packedGroup 6 0x6ec14e098813a35f90b62aa80322a1802606e89ee4578802350915a348815e44e49ef06e8912053813a27b863246285527c591b127bc9123178de2053813a7c590f106ec13a0538d9606e49a725f9021263c11e06ec14e09890b600c80263bd414f06e814e422444323095e5053c14e11090c111ac2a217582220a5a0ba43a4443418846a41882a68299061053d06205381ba42282a211047ff7fc84a62394613123849223c4443175a48e80e844200980160358a4204e8d7e42d8a962a1861211283d62e6906a36288ae21282e6627461300580260358d7e2a58a860c08b9a41a82e638444435178912175813a42d80160a890ba11090a620c941606ca112092a086932444392781b22129415053d06206e908a424814e07e813a42d90f25a38976212909e27e908641a414f110814e42490ba8db8dc204e8d2227e8d4a25a8a4e2919ff63e28626856414f110813a07e916a288a36e370814e04e444307e8a1e11090b604e896a184a4963e1a02627b8dc69778636456461304e8a1e45591863718d22053444345a919642d813a25aa4963e1a026288964109ecd2245d41fb493a0ed074c46214a890504ec13a110906104ec13a074909104ed0e28078139074c1ba42281d207e85fe43c41d316d813a43881fa8d781d242d813e09e41fb41e813a11090e206e86121ff914e16b8a3223097764159fea28495e607ea1c91ffc98228c8d5a8bf4613438a18a43c97764159fea16b81de3ce90b504ec13a430444304e90c27bd90e104ec61243881ba42d8032009898e057813a1ff8441265cd5a34f444326589fa212844241b4997450a18a46547ff27e87fe2128dc6269906e7518f863cba1ce450884a26585b644aa3be45549a72a88a8644093123038bf204998d91ffc13e44086fb1be93122fc812667f46fb2a88a86303413b1be8a4222a802600c815e42d884a06e8aa22a18bfe2e489a63568de21ff9a7635c910e46389f604e4d732128d722658716167a02935ccbe644047ff212813e440910e43e8d3e1118c161ff9491269ca862a88bfe29088aa009803205790b621289a686f9a7a04f910d1beca4222a802600c815e42d884a06e8b928008d7204f910244386fa4454d732a18aa22ff884a58d9a752e4ca862a88bfe45090f6451813e2f99a75263d0e2184898d269d18e8f09195263c98e42d89fa2128a523e18f2e269a1ce45549a742d81ba42289fa212a17e2948f828108f863cba04e87391965dd9129263e2c624446fb27da5f9184d0e242d89121be90ba27c8032009898e184815e37f9061184d0b624485521be90ba27ca042184a2c6424498f15481b641882a2810861242446fb19d81ce1be491306e90891beca1652a4613184907a43c8f828139775154cde228e867e23082168d8446b24a9ef109ec27a5458e05110cf861d78f5106ec1ba1be4437348919906ec1ba110853e11a84360ab9a064c482ae2a1902a2a58026244866a092849a2e6852a0c08551244ca120ab8a6a0058aa200c8a86335836a0b99489154c01600980d6384906910dd0c210d8d96244855214f803a2aa847e2a88032263859e0da9341263e0fa06e491310d846a06ea3ee154c9fa3f090f111ad0d242d8f222118436365896a1548206098867a00c80264368f823e18f8a545846a8098fa20578f3243c813e97a8716269a36640b8d7268281d2244898e22b90022e4a1093cce2e641e4f2315490c13bdc15e37fc13e6844d8b3628b522d79121362d17e2d5911d154c1ba11088022aa8a8635080de1544b9334890b9288cd22469465b348919d037c8020ab8a12005802662e80de5f88d22598455306e82ae1659b6d10dd06210d81ba42d855211282a292d82a2178820a28f853e23095e637489ee2868a1e91085ea196851243c8a2244c919a16fa1a1288ca2216f912e8419129288cd4a868904220c9185266dd1a73883966f646a70a89f6d154c1ba85e9ef110dc1ba14f88c210d8a3228485525c28d89154c44206e84362008aaa2a1910e4418d42348855243fa11e2d49ec5154c2ae37f443742d8436442910e211896a1a944371108a862a58b9206e855226ca09a10d862219d801600980d292288ae8e0950626696367a7499b42f8f3226649b32a88a86300455306e85e214f803a2aa847e0a8820a28f8aa22308a865798a1e2ff855241f86660f2963673d455317a81b910dc1ba0a8a4d906ec55242490b606e976a43441bb10d85521be81ba11089b2288a2a237fe196440910e2a88aaa2a188023508bfe4418d228e24a2306e89b215486fa11082a67c291024438aa22aa8a862008d422ff961e44149b328890c110dc5521be909242d843604f8e7e5458eee5da8f8e48d443741e8a2215486fa06e909219d8d4e146843644391aa0a9a196463967628189b2467443742481ba1be8a22168851a35384363bd8fa2418a21a3c8a09e2559609288c6fa424855206e859237486765849ff63e18d12348a02655786d2467455342d9092) (ReplayFast.packedGroup 6 0x20f8b520974caf1dca06d308d70a1f7425f3088cae3f68f3e813825d6fec0ce4854913016891135bd5b235b504f37a904d47cc62247c46932b18691486cc8e7bb50ef0ca9219388c67a38840531e78051343cde63434d8b0068d89314cc4630e8c520378ab50a3c2a20a3405701590ed5e9caca8b4577f20ba1694bdd7a6822816e5df50977ce92f6425526349885a647a5be31fe90b95efc1665ef5bdb04d8fdd6f2e1ee6a259ef11b821962ce0e6628580f76a816669c569f30898b1388ca862aa99ed268c67a19f969d10fc43e268447b17da0f211e457b7ce857a2ad447b11e85f69168e220be822660356437d28226590580f118a45a17d82ca6035bbb1878c7279356af5ab9b6f3188d3d3bfcefe7f65a8b08886026a25b138248c616c1cc528be5a8b832a3196a0df3a7c04ff3357a0b27ce8ff132ac81a0374be72f98ca969dcb7233b440f0b282ce1035a477e48c01268c5b62685a1382ca595682c5b216a941967bd50619fa3fa037596b0ed98f5658c516485469f1f987ea1a7a259654c87e874594b0f29d2918bde4e18b9e15630ca0e21fa1b562ee13e6cf460b182a08d52ad4aa768543738c8e2e2539435182c60a253a23d627daf26cc832a5f458671ed87ca27a584348c85164824c6331d80de3185823825a2f9605dd7276184ce71f483b20e929532ac85e32a541f14b941d603df3a8c28ab5602e35a89c9f215ddc85a6284617356a566185576b98288a95d4c9de278857d5d0c9c227787e15cfc17a6c8570b2fd9a455adcaea2bf8db55a7c8260374e032258e015a4ca120a98a695a2c14e8648635493d24e47e5657595968a70883ba649568b0ec83b666d565767b9c4a0eb9e6d35ec312603458b1628b3635e564328389ad58fc2ae681561f86697f5583c312725560b6239c2e0d09e7157cd9c679f95e70e49d29543d50e0c1830e57c45872718585573ddea717833262d499b26695e60df95cd579d5e670755f3611837e6084c2752a9da2309998552ad4aa74a83a265955e726683726fc55cf746836e76352bf8a195ce4af9da1573e4320dc9bfd56cc67a19f881603755a360295a256c83720e99be156cdbfa0e39bc9568d80a91783b277b559b56695a265a83a666855a30ee83a275f559b75c99920ea9e0d560c46e7e9555f3138b7633b49ff04096a513cc9fe13c551b5418ce1543d50e719836e71f550f0e5837e718550731680de4bd54ab0dd8372671508742196b6568838a5a2508742196920e89599421c3760dc95b141ad06a52a95060dd9085541d4aa74883a265854ab0e983aa0de9951524dace6c44b9b358a1421424b232c88b99505d0e627a53f7108818605b84654f7ca7a88853a308585814dad36a7269af54dad36a6d4830a6b9536b0c483266b54d6b12aa202094801e35a535f21d88624f753073568e294aeca1229a524f47f86864814e2311882f613e4d872778e222094d0f11c8d0d149cf8a3e88f867cb8966149870636151f34669f5e145923946cc986356a1b1469c1ee183a319014cace014868d466d1f67d79211463d51a04f93693decf7a910895a4b8454f793854e77c51870b282ce104454f1539d2945ecb162b29d3545ad16a60451777c98df545ad16a72b47631d88c0945ac3426ed514f180a319450c72e885513b2f18c0d44cd3864fd85c64c1512b44a974944bd6025d888d25cd512b5d88d825bd51230ea970d447cdf25d44ec30c18ec1445c31e96b51135cf8df25d04ec30c796553acceb23b0845d443c6722da510b01ba5a9441caca0c48b162da50fb1bc80e143dc30e52f4f3b1c18f3943ac9da26e8259230c06223088ca03ea0e9436d0da597838e58f50db0ec837e5a750d3246a63942fc30e42ecb1a51390b73ba8c31429d8c205c9959421c37266e506b41a9086652838e65b50870ee8392736506b65e9cea0e29d95410c86e21d950d40bc8be4d7502b7349ec60ca98b513cc95e84044ef13b84f22725003287a06d3f8c86621d95093f0cfc26779e921e69e993f0cfc27ab879667f4fc31e4879e67a456715a85653e3ca1262e46af1aba34a84d4f5327e896a911a2491a4c7061a44f3b01291f13cccada4ae414f281814d3c8c9f67cc4d8b00c8d891a5cada1a54ef7356a33d340cbba3404e9f2b59b05381c1123c04dff56080dd105d60e03743bf10583bd237c9c223744df07784dd362c02e8df4d7335da035317ca0a4e84b9316d8fe11a5c05e1a5447b3798479288ca1e2868fcd27bdc0a0ca9bb1263c98e27b9bf20c79c3d27bc3120c19db9263dcba72083366ee49132b58e9d1d6c75a2449efe0d2834660549131d6980e71e834e727475b1d689120c6831e61949131d698420ca9d791d6c3160c98322614450361b830e70441bb24d89e9053c836873413b7b9894e823411f1868c760568759037c1ba244814e04e80de14090c2287896a047a11206ca0a286090b9140c13a053898e037814e1408139037c13a35f8aaa2a1880235082ae0379ba5)) (q (ReplayFast.packedGroup 6 0x2ba8cda1c782e6005a40e01f83ce4a99abe2349e8622aa1a60f28b7a1dda079453ce8e623505b62399c670b838274a90330f28c2b0589a691e9c3d669a40f303c87a630a8ffb2bd913a52a4ff71249df13cac6fe1a34c2b03ca54d2d8cb1e86347a767180f276883aa79f40f303899c63ca80f279f988e3358e8d03ccc7e62380e6290817e79a8cda3329e8203c87f622840f379c988e0398ff62ea8b0e2af80421e787063fe916e3c18f166438f9e3ee8c2a2da8b6235289fa0d48d1640c40ef03c80ee1e94f2b62399c63ca80e53fdde5a0ed9f8270b4f2b29088b23a3c17e79a4e632bca2bd312c70a1c09e728b79e59301cc062f192bd1e9d94a69a479b0ed9c2d1cbc79a1e79e6a1cb9e5917ecd9a55240e717e8a12039905a80b87a67688c4a398a6223a392bd398ce627684e8f0858a12038988e3a3a0f601c807a317924e7964e8f0cc83460d3914d312de7e7688c4a8e447a7284a02e03882165c797261e98cd63349f923fd8f2a796924e95d96091e9ca1280b80e2623821679f8e8e4739cb60f483c215d9d2a1e99f6651c9e5a23f9e8659888d2477c48e6af51cf0c3832a0c8914f70b9e72785a61a9694e8f6238e8e74a83860e49c2e671a61a7d99e724c68bf24f24e8f31f83c20f283ce72d9a6a7a08baa51390ba3a687fa3a39e6a3369e722fb9e5a7d9a4aa70b505b76a933d398d48e6714c4b0e783aa70b99c601da0f530bde5a6239cb62fb9e711a9c39e76846470f39a9917ecc4a039864617ea132178927630b83ca81c46477198c4a03986a649d8602398a10e793a3ca610864616c943e51187a33719689191d53a55186461e8814d3fac6f22284c4b0399c6675ea3ca1749e4e3129fee9a34f1301882593bcc06a9504c4b3129da210a9309312c44a75e463b53894fe1a194cd10fc61a3159435047c8d259840e710f863a10f811e0398c4a1839e4e1a9927649585aa4b94c4b039843e0478c4a76884326dc82a249d4c4b1128c4a0f79e4e3bc9275312c44a69a92763bc8c4a6109e4e78583d272d8e6235f8c7e1bc8b8a79c97a670b9f66127849a12089137969e866af9df233e89113bfd49683f40e7047a69610f811e039a376253a09a31292753a0c3fe3384e63038920a4a4988d215d31a79c483f796883e671411f10f811e18ec2a66dc411f398843e4b78e8279a863a4dd811d18ec856542411f047863a3a09e6a3bf8ef27939f120f8844676848572158fe13bfc8665384e83047863a5c788b24dd8f123fa92da6dc8ef279382868678e8252c941a1118fd53a0cd463a08dd628a8efe4164e8354e8e827f64ef36828ef252c4feb18e811e3c493763fa4ef316894653a0ce823bc4feb49592e24b9a47a81d4f134dd94e251d942a540a1724128e838099eb9398c8aa79a8e6254d88365504e6322a9e6a2199ee518ec2a26dc45330c39cb510fddee14c9d7a284a02e18e8f123fa8e62435888e038988e10f9bfa0338c6a480980a47f443f4a7924610f91f9398dd7a18e8f123fa8a1280b91de08185a63a0914e39892c64ac980a4bc4e6318c92b639892a1453e4064a64e8380b888e3169e6a297892220881363a08186060988e91d99c53faca1280b80e26238f5b49980ce47d4f13284a02e240c0e2623863f47380ce46f463b9a5863a6ee947a4d4463b75e8a1280b8c7e3828a5a31580de7a08902260966a1678f5a3fa863e3c49ed686ba3023388d121448be294386393facf5a315966a1678a5a499926a4878fea49b4f5b315966a167898229691ca47180de31591d24178a067b5a1ae8c08d121448f59240dd7a296914e52b8902477d25e18c9249240d1de4b189024ac51df169820618ca342489514f4728c4b47c853a7854c2f10c9da11e9c38670b463f16784220f783c60f4863e69a9d2a72d8eee02580f62ed8b1a5458c2e3f28fc63908eae0bca2e60d746cf91c940114cc53277b86ce477844a3129da280787a64539d362e29e720d29209477e01e47746cf76a853247794860819b727bf95561708dd61b39eed14cddee14c92a974dc0e26238346482529303392914aaddaa77b92aa4c2844a10a9da151ec61e51e9e4d4d4d352187931e7219e4d52bd26a18c927d521d48618c94ad4aadd364aa5f230e099c57c0c3da72d5eff83792a97bbde4e17794617b9c8aa54b884e79a550b22c950a21c9e6977bddee4cf548f038817a623533f113a0c6768526352391ca4cf85aa498533f31a933d523d48e16d9261523d282170924151bd46e53a85a6523546f16d85c251b5def7199dab0ab9b71719cc0a7199e7d765c3da7f95d7b0ac9b7174dc6324b85d2329f9fc173dca827df5ceb2f58ded734dace6da5cbb1db9f625a99751727c39a6b65c9b6649c020e09cfd65adb6a65a9ad971ed99270083b67835c672fa8bf254d431b0c69bc5718ca828385c3f2fa8bf24ab514f785a24e7934eeb088914d0bbcbb60248b1a0bb8eea30b570b2d795213f6cd827644caf0028cad20fc79e79f425f) (ReplayFast.packedGroup 6 0x2584d6136c326785849a120862e6af44d70ae8c822c38baa96da27a3a68d163db42db79f8baa70b8ad20ed99c60f283c269a9cb60b69e7232083121cd873a79642db70b83b667183c272d8b1a0f29a6a02583c67938ad22ea87865c697221f282da0509e6a32187fa30c8fca3f18e423c382f213584da13486961cc9e591a5c2b619b86961a38f6e2578d1a1bd8dca39447cb2b48baa1ce9e5a1cd87c63219e691cec05e52f40f37a09e7e2ea80021e1988e1ce87ca74a82be0e499c69869e722af8b0e7d99e5a4c680f2012990e0d49f8a7859e861208cfa77c47cb6239e7e2ea808e00087860f09cb62049e722af8c820ca80f21cd99c61f28c29204c08e9869032671473b6239c2e1ce881272d47371f183ca1cd9e69204de820c39e7e0e19d2a0118ad21f294be69a47cb0f2808d1cede7e70b83860399d2903cd88e03c9e5918bddf20efcffe33e8a75050c73a03840e70f0808f039808e94683be0509e6a0239da20009c2e18b9e72329a54e4af83f20ff87d672d9a6a796871f1bf97a518bc08e34083bf0509e6a02380e600095b29469e8276887865c7972670ba54e4af87d6796805e2b683be79c83361bf868e19ca5c10efc7da1ef8e6e15980620efa54210643bf2b782ce028a5e60fb806239b82260ef41430398142946808d050c08e00087ce953408f7689e7e1c7862e79a9da2023a3920ff817669a408f050862e79a9da279f9e72327808e0399e822eaa39204087ca72d831e6f88ef269a47cb56c806a0b180a200f82e629e81220c0462f79f8142768808e03980021c79e7e79c8abe7688c9e01a87865c797261f287c61ed9e5a18ba39204083f20ff8bd272d9a6a0fe836a0c791168b382163a690363c28de615c8812127849a7a18ffe6af48137939cb677c84d20b19e1613e9fd248d8afe541462f79f9e722af9da23279e823388baa1e49cb60c7a39218b849e1269e8683188f214d93f918bc1027a09da272d9e720c7971e5c99e1618b9a6a106a2ce42e856635f9fd21fd836a129a67623fa4c118bdda20fda33618b93bd1e4c06a9904143023a616039dda262380e605080021f3817a67140e77689e7e039871f0ea99c5039de7e039988e768a392050988e00087c61c79e820ff816e69a471f7968ace62380021e1a61a79c834e03cd31a3f986721c740e76238002023a54e76887ce050405348687a5000c0e601480023bfa62203c47376f89a6903cdc2e1e49e722b2960a1cd9e6a62380f25c79726204874a01e8af22889f9689448131c28a420158e623f88cbe7969e822c38b6a3ed8f0a2188fe51e4e26603c473789880f113de4f293440f303c8076768813203e82df69a816e62340f36239da203c81430619e6903cd88e7689c2e0cc804629080f279c8aca05086f20b78aca0cc8e923df816e9709a6a2049e81050dc2e2b2988e768833222c8cba7a08e624c6a5c23ec8e9605b92be1e49a6903ccade3338c05000c0523bf800103ad49604c40db8b580da1c8873613d408f79f9da20e79c2d015c862410400301480e662380563cca61a79c80ea0ca83527e29f6672d9e167a19e5a0f08482126866e01283d674a9df26af9a6a0af80f60678ac2023800103ad88e2909e7e03c86f29869e722af8076821813274a80fa69a808e3a79cb62c5a2da7b48c7e2fb8ea63aa9e5a3968f7e2db80ea3269e6903acb0201d8a2204c821203a8a4222a87f62f3814236582513a7c07604c801a8219e7e9869e722af971e5c99f8a7d982e67a19e5a29e8a7e2a083020f483da99ea0727a08dee1c7a2523ed82463c28e9e6af40f37e09e5a9869e722af8076821813274a80fa2eb9a6a03c817279a40f322c88a231f8cca03c87f67a08fb22c3a27d3ccc0520158076821a3911a9c12200f405779f80520399c2e01586a51e4e3860fb9cb5015dc2e6239e7e0e19d2a015830e312405779f9c2e0e19d2a0f39e822b4988e29087921bc8ffa79aa08601c807a6af9e5a3cc9e72015871d3cce08601e9e5a1bc83ce7a08cda22a87f62ea83ca0f09a6a72d90be5138f323a64ffb0e19d2a0f2817269a4c4b0f09cb51e4de7e2b48a421e49e6a82188b201c807a6af9e5a01580f11e4c792796879b01ea0851e4cc4a79f87924f2471f320a5bd03ccc7e3368cca79c9e821c1a5bd014c05279680f22bc871e9848ff91cbd7a672d471f0149e5a1c7808603c8af20b9471f416a54d03cde7e0149e5a6719f661e640536718ffa014871e76840533fe805203ca51a79f40f33fe805203c99c61cb914e79a873a1cd9e720e4a61274a8afe98b83c27a192a672d88d26af849a7858dae0c99fd24f8514f0e49d2a0f2816a69a4ffb3fea54d204ccba2044ffb671879a79f9c2e0e09d2a0f29a6a05aa26279a40536718052768a54e1c7c3aa3fe9e7d014c0f2014a2621a0a2661d24053416988e67180f21bc80e62909e7e2b380523c58fba0e49d2a0f09cb6453871e79c832a2c581622da9a6a32083fe7a0471f6719e7e1e782c6))))) (ReplayFast.packedGroup 5 0xf30cd833261f40ef2b6805e1a3867244140e71bc86b5024c566505408f2c690b69714053090823227a40430b39f3a439400302380420148cbe2ee9fa2010808e0148cbe5c7972670b800276580e662383da72d831279c8ade1c98c6e5db873e36689520249d2a7c880628b540e770b830e7c0400370b8052010808e000809274a9f220f69cb670b83e669a8d0279c8b1603991267b44053000808e0109e7e0149e7203c80ee67141430ed99c503ccabe1e183ce74a82be2eb864670b80f27e29f667a19e5a19b83da72d8b1613640f31919c2e0f39d2a2eb878603c988e0f69cb62c59f667969f8a7a183da72d83ce74a9b160f89a6a03d9ed23a68eae3c2835e3ff91de15340f31919c2e1e183da72d80f279a90ee3ed8f0a3f99f6679640f31e187c63ce9e59014de7e010808e01499c6023804203bc3ce579409302383ce010405379fa61a1919c2d010c0021e19e8203c8052946988e0109e720249cb60ca80ee6718f3a79687c23a340ef2c3988e1e187ce1f59e6a796931a3238ac64438fe5024c08e03c8052946988e98899c605887a5010c08e03c8052946988e2bd9e82000878698699c60b99f6603b804201f9e5a6af866e18b9d2a0af8bb60509cb62c680920ae8e9a9718322785849e1209e8677c8ad60ef42bb0af866e3c28e3e3ff819e3fd9e85050c052023a61a67183d60509a69014c0f27a0808e0009c2e0ae9e720149cb60b69a6a0f29d2a0e099c61f387d60399e6a7968f1632386fe3ee91050b6dc2e0ae9e720149cb60c48aca03c9e82000944e3a68f0a03999c601394bd039caca1e187ce1f59e6a796805e3ca40537a082ba79c9c2e2b280f202380021e180e674a838267187ce1f59e6a796805e1bf868e3c18f9e01442bb70b80f27a0808e00087863348ade1359cb618b9d2a0e099c61f387d61f69e6a7968696623872687482ba9809fe66c5841e69a86521fe8a6a0b646972b6805e0c380921c0913696d462f02380f23348bc681f4143058816a623814279a44d70f59a6a0f09d2a0e099c61f39e6a05ca3de62342db4fb88764fa42bb1139b16192841d03cde8202380021e19e7e2ea80f20ae9d2a0af83920e199c670ba61a7e2a61279c9e867d98aba2c39e5a19b82da8f784da72d42db796866e79f9e8279c9e868f79cb613580966c59a690aede7e2ea87860b6a61698483c27d99e722ae8afe72d9e5a2c383ca7a182ba19b9a6a))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,60),(16,8847113526531722),(20,8811376984801933),(21,16520107311697),(35,2021525393107865097),(36,2051559162478999712906),(44,4439367835568381575),(46,52260007),(54,2051378982138071551108),(55,105667),(56,102537),(57,15695472822345),(58,27417449092),(59,2021312224493325861),(60,8172128239374885),(63,1182753896725525078054541),(65,8459658733853248),(69,7224499296082059),(71,7472846499752457),(72,93843),(78,17555459489951),(80,18819086373),(82,14247790450827),(83,87072333),(100,1750639675715886092),(107,12252775786643),(109,14112633700895),(110,8811378326975639),(114,14663337460895),(116,4476100042879233684),(117,51304520766),(118,61923905),(124,6838365632402564),(126,66942623),(127,17482303980063),(128,4475093413557815),(134,23932512403),(135,3501489495608204420),(137,6838640511356036),(138,32275028708),(146,42018956),(151,4476745499316784),(153,99926616),(154,14183769096735),(155,8777498014091400),(156,1163494918183321801921668),(157,19662099985422),(158,7472856982415944),(159,1952536255923265259466271),(163,15145715973782),(164,34273575071),(165,13078217176206),(166,4006951487064061066),(167,13078081645710),(170,7929841251599519),(176,21035958691349),(183,19094599729),(185,59853444),(187,2273762495512464905),(188,20217230544390),(191,15896651830404),(192,30917873286),(198,5851882348365833),(203,3753480931387678761),(215,20492646372874),(218,31455794826),(259,25547589262),(261,31734471363),(269,7895894081202784),(271,34288778894),(272,8952115813512346),(277,9575656581255694),(278,10774465837557287),(279,21043878585877),(281,3753197116437044233),(282,34276210335),(285,6592073953781907),(286,4403548629875388036),(287,16655125669522),(301,4584504604173093012),(311,8734904181791),(312,8734768647199),(315,8846147426546359),(316,23380213668425),(317,25372678991949),(318,13081444705446),(319,28368792755),(320,6485212726841895),(329,3258034230969790403081),(332,11415496968713),(338,3212767088782106662),(339,13080635930683),(340,34279360187),(345,4006951489216804523),(349,25550480554),(350,153671001157223430222937863046298),(353,17209580414122),(354,315037542049191405510224072342),(370,24274378209340),(376,50687647),(377,31998188233),(382,1178022451056588246838439),(383,66942647),(386,17555459489422),(388,15146924730021),(389,8989158306853068),(396,16265550367),(397,51034757697),(398,2069861580121076435520),(399,26884979721),(400,8743636206111),(406,8458844034624112),(420,11406963394220548),(421,2002453400643193353),(423,586236700529506369428604044),(425,6838365628992644),(426,16383207119502),(427,4494255456309579973),(428,14595962014357),(430,16040144767620),(431,31865277069),(432,15192074811),(434,55932556),(435,8741144846422047),(436,51032408635),(442,8671741968469127),(443,15833181032070),(446,53577293),(451,16245362606747),(452,2784866206236182),(453,14789418527),(455,2021312567680190991),(458,16039743163012),(459,2994338027472439823),(466,15970888681608),(469,1922197203003926977668),(470,8175442374234153),(472,4331810448400815244),(473,48318100),(477,16386830994574),(478,30255718093),(480,30248091796),(482,4265088844609609),(483,2226677025043123094682),(484,43862665),(486,27432146573),(488,17066400321),(490,44581296708),(491,4602520039787431074),(492,31858448010),(505,16245767637132),(508,14937676148390),(511,15147331848357),(512,59091651),(513,17074301029576),(514,16242535594552),(517,16383207118022),(518,14321487285390),(519,16383207117966),(520,16383207115918),(521,16383071587470),(526,8458008254521935),(527,16244139924028),(533,15969260966460),(545,32002907849),(557,26130477269564),(558,8601228253128764),(560,14521590422153),(565,3718016174550978624),(566,65631927),(567,8848146074540684),(568,32805067465),(569,15147331848340),(570,127701),(571,16796599274132),(572,16797136160916),(574,1989206343643592788557334),(575,30254925989),(576,26884995102),(577,8742382893884564),(579,28391902051359),(580,4402421625205592124),(581,25953136288),(592,114353),(600,8743636204600),(611,4186670920545378345),(612,26157982456385),(613,34290916539),(614,14317318129744),(615,529875341137587553456132),(616,62490254),(617,59085505),(619,8811239547181722),(620,63036099),(621,114368),(626,17281662946454),(635,2143142813759340562441),(639,16106311734925),(648,30659676804),(649,17557085609649),(650,26267917806654),(657,17077420606),(658,24202299093072),(659,47270115416),(660,47270115408),(661,39487557129),(662,34288812751),(663,30256771280),(664,15491466895520),(665,30256771232),(666,30256767136),(667,30255718560),(708,16247378249356),(712,2291601657314299973782),(717,8142874722520726),(718,28642218644),(721,31723702328),(722,47410610729),(723,113541694),(728,16524813635749),(740,6768205724679711),(742,8777701752139430),(743,33349030600),(744,8742243837465118),(748,17071112735),(754,8425243860378778),(759,8390129952855210),(761,12955629018978864),(763,7504533933577),(770,63036108),(772,30254932128),(774,6801875431088164),(775,8777844702417592),(776,586260312361920717789430946),(777,46224524),(779,8176265657899580),(781,4421846912978754250),(783,16592989691590),(786,23801395238),(788,8988677405264034),(791,7931148401453197),(792,17556010027170),(793,17143019446473),(794,24983663625),(795,32140284616),(796,8949636802314815),(810,14320815146638),(811,3970641080187164811),(812,1140123200426475392943258),(816,4602449121289536674),(831,47404325441),(835,33081648827),(839,31721605260),(841,34291184369),(847,34290130107),(857,8988606929140898),(858,2032499012684277164164),(859,4294759441364491396),(860,15899345904790),(862,1700095637231528856072),(865,8989291306385038),(866,53815435),(869,21640823327),(875,33484296376),(879,208757),(883,7296518382493316),(894,8390194910039181),(895,34288804035),(896,16592183595696),(897,27702433451),(899,26267917806702),(900,8174891275718697),(901,8736113978911),(902,26267916753982),(904,32397673631),(905,34291182830),(906,34291182782),(907,34291178686),(908,34290130110),(909,4476066650185109680),(910,7009926146103710212),(913,204595),(914,4295532332009987206),(915,207637),(917,4602449191089046690),(920,16313948932749),(921,221969),(922,22962928651295),(923,31858448013),(924,4474699542047),(926,34290900673),(927,19662509981198),(928,8495682654656143),(929,221983),(930,20285677914628),(940,20562842248725),(942,8670293209736358),(943,201523),(944,8177296158773799),(945,13218598908457),(948,5786777945588392982),(949,27425319565),(950,17143949522615),(951,32400841417),(952,211771),(953,31723705400),(954,3501383942355362948),(957,17556950864097),(959,53549705),(960,14183645927050),(964,15138993279621),(966,17143955554999),(967,26267917517343),(968,7984500742729),(969,1118119977939388874266),(971,213837),(973,219981),(974,7225763712521),(975,211791),(977,7568867561991580686),(978,217935),(980,8743642776144),(981,8743636204564),(982,26893910025),(983,12113723592752),(984,4186670913416106544),(985,47395929147),(986,29568342149),(988,4475093413555743),(989,1903479815300374883343),(990,33344825433),(991,208745),(995,59085472),(996,220001),(997,17555867407561),(1000,215929),(1001,8669056259419814),(1002,14315683871281),(1003,33481133752),(1007,16383207115931),(1008,16245765249101),(1011,15696548432516),(1012,26892334089),(1013,8736113454640),(1014,4185541234463371824),(1015,22962928651278),(1016,7895344994361928),(1018,15421268400201),(1019,92324429),(1020,308845357888066572226860500122),(1024,3826384948061870212),(1025,34291182833),(1026,23664336008),(1027,16593130200752),(1028,4439367835568378503),(1029,30248877718),(1031,13081847623334),(1032,59093185),(1033,8988539689998536),(1034,8600952024131625),(1035,17209721459866),(1037,2309849960703840557700),(1041,4511425704497851021),(1043,16386972555963),(1050,31721608332),(1051,92324432),(1052,8175442373722153),(1053,46224544),(1055,25543392910),(1057,29976777868),(1061,2236405611060827616930),(1062,92324425),(1064,59093200),(1065,3752986010194548745),(1066,4087718094599728),(1068,66942642),(1076,17209454072986),(1077,65389264),(1078,16246161098813),(1079,33612203679),(1081,33737496202),(1082,55388300),(1085,2003119356790968836),(1086,70217),(1090,16315023723145),(1092,8601232960692285),(1094,17062721055),(1095,8600958056845373),(1096,16246132204045),(1098,4403832719413408364),(1099,4403831274281687125),(1100,4582917730230369832),(1102,31869474987),(1104,14596634151561),(1114,4185192348230111782),(1117,24274380314716),(1118,2165675691735796230),(1121,31993716899),(1123,4582918967193538575),(1126,17068247773736),(1129,3501243204868056196),(1132,17556950868681),(1148,33333740089),(1160,6838846670842509),(1163,15970882085487),(1167,12428414272196696),(1172,16386940523057),(1176,4582707314971672073),(1198,59089056),(1199,46224548),(1213,12116140038280),(1215,53560973),(1217,34291184318),(1219,8741764418586772),(1220,53577357),(1222,13487298613820),(1224,8671741968487078),(1225,31733932196),(1226,2300951271014707333256),(1227,53549703),(1228,8987506343507616),(1229,12116918815241),(1230,114340),(1232,13080635981883),(1233,16312470165133),(1234,25543126158),(1239,16520080302632),(1240,8811378329081483),(1242,8175441031544873),(1243,29976777892),(1244,3500680253165605508),(1245,54357663),(1246,16317300164756),(1247,1116585389422719347036292),(1248,8601373761398897),(1252,17479206497832),(1254,14250877730458),(1255,17073763356869),(1256,33604335274),(1271,33350340308),(1277,14312746803721),(1279,30113579069),(1281,56000555540),(1282,29576997004),(1284,26128992731707),(1287,8989156282298018),(1294,59853451),(1296,99654203),(1298,13491067975685),(1302,8951423499038292),(1303,55939779),(1306,62232689),(1307,4582848052438531615),(1311,26345490949),(1314,31720032396),(1316,31720030250),(1317,71305),(1318,23664336012),(1319,52500105),(1320,14937676148402),(1323,8739768846286879),(1325,4042487016464622144),(1326,14592988457017),(1327,2003119425784651268),(1345,16662522611874),(1347,6204154114495013),(1350,4367980121962930338),(1351,45673149013),(1354,8315627931721765),(1362,4439649723683007655),(1363,4510438477393366148),(1366,31720030348),(1367,16592452817584),(1368,61980324),(1369,4476030499710358112),(1371,14311925781033),(1372,17205014651546),(1374,24740710456),(1376,33604335251),(1377,31720032416),(1378,8351982711292045),(1380,4088820294521356),(1382,16242538780728),(1384,31721608356),(1388,62496963),(1392,31720020005),(1393,44648608),(1394,14316511238224),(1395,8597103464998953),(1396,100005),(1397,2199422119911302156368),(1399,17070935552585),(1402,4258303817322631692),(1404,31720020028),(1410,15964965992489),(1411,3320497155124253221),(1412,92336737),(1415,2996169749554024996),(1417,157491313198883474298312919668832),(1419,34276210354),(1421,32265832045),(1422,29976774816),(1423,32405560001),(1424,1182670669746669221659780),(1426,8317829131065424),(1428,4258306848361576504),(1429,16248978085992),(1430,13081442861121),(1432,28506630153),(1434,34290916542),(1435,64072388),(1437,59091652),(1438,8809174864835733),(1441,56732356),(1443,56732355),(1444,59089055),(1445,8741420821203092),(1446,8601301947593876),(1447,8383243481292296),(1448,7931149073858708),(1449,16106311734922),(1451,8988952682919586),(1453,8777844433973413),(1462,4402949244878872597),(1465,58548388),(1470,4476743355236923),(1474,2217651559315804569641),(1476,17556950860472),(1484,27971127435),(1487,6486040581773833),(1488,17276559788172),(1492,27296102066),(1494,7896443444081812),(1498,4331844944100693134),(1501,14311924994568),(1503,4263160801694220),(1513,3947874892925455),(1519,9776432159240),(1534,4185825808144715817),(1539,13080360156173),(1541,3429221758189727280),(1544,4602448914733434018),(1548,1921998196476869644842),(1561,4511425017169654925),(1575,4185544332631105577),(1580,4186670233074835497),(1582,25547587649),(1584,16248049867404),(1594,15696143915593),(1603,539329297475363698656260),(1604,33482459832),(1620,16385488820934),(1621,16243342514238),(1624,17471675593271),(1626,16239850231868),(1654,31863166629),(1659,25140471955),(1665,32405559968),(1668,2300969356057775796386),(1678,8315216172996622),(1681,4331810036355540122),(1693,8777502048493744),(1696,300138674135202012910626620570),(1698,4510438267477894276),(1705,4402421487757457456),(1707,8598480542018104),(1708,4402422449830132796),(1709,31720032316),(1712,17205014642330),(1715,44646509),(1728,23666966668),(1729,17557086397135),(1732,8988814572872866),(1733,37558921),(1745,30248890015),(1747,6486037373407781),(1755,8988952414484130),(1775,39129734),(1778,2309344393156048262276),(1782,22971519113798),(1784,2021525393510518287),(1787,6697148184820784),(1790,34124370441),(1798,16265806367),(1807,63019117),(1816,63822540),(1821,4602448570858699938),(1822,8316178245122104),(1825,6768202503454263),(1830,6485628823828536),(1831,11291484774925),(1838,7226772282758794),(1844,31720030268),(1850,17488499274923),(1853,63824109),(1864,30784706189),(1868,6696721345443379),(1873,8743762542094),(1885,32400841375),(1917,25923647756380),(1930,34157218490),(1932,8389848203586158),(1933,16929735394966),(1935,83919422),(1960,100440635),(1974,25543392918),(1975,92324437),(1976,6677218762317),(1978,25543124622),(1980,59093151),(1981,65389215),(1982,32126883466),(1985,8495681052187332),(1986,59087561),(1987,34288008379),(1989,17077404191),(1990,17143555274959),(1991,16383070510219),(1994,7118946850904203),(1995,213845),(1997,13353362459780),(1998,8847113526539938),(1999,2125489689979423114394),(2000,16383207117454),(2001,21516594318),(2003,33479309472),(2005,14319173534265),(2006,5851883828957705),(2008,53310635),(2009,101029),(2010,64073941),(2012,3970004592727493764),(2013,32274499755),(2014,28506688165),(2017,59853453),(2018,64309901),(2019,33604335282),(2020,8354875116201114),(2022,4277449768890374298),(2023,29578575500),(2024,32274502821),(2026,34275423914),(2027,13758007112201),(2028,4511425704496542861),(2029,4511953607518925965),(2030,4241209039393228961),(2031,4511953608862430379),(2032,31455794829),(2033,17074704732876),(2034,25953136799),(2035,28641167508),(2036,16798722586681),(2037,8743630954527),(2039,81985),(2040,16655125669509),(2041,12666706884649),(2042,219935),(2043,50689719),(2045,8400046965308),(2046,34291176167),(2047,8601641915870372),(2048,34290893499),(2049,66972859),(2050,30784706186),(2051,17144230548152),(2052,196477),(2053,55918746),(2055,65389249),(2057,213885),(2059,32405567689),(2060,66968763),(2063,4151347050742367386),(2065,34284602032),(2066,32274489997),(2067,211839),(2068,63036135),(2069,8740414975519),(2070,16524545215688),(2071,1182753896725525078029453),(2072,2003299470813699588),(2073,64078549),(2076,25550483114),(2077,4476739051877944),(2078,8777776389260450),(2079,32274502889),(2080,2291726912159299719776),(2081,27425315460),(2087,25854794574392),(2090,66968759),(2091,8989227832695505),(2092,8777913827689634),(2093,16799258174029),(2095,32405565645),(2096,28507736741),(2099,29577003148),(2100,59076255),(2101,16524007018663),(2102,566865534806481813436712090),(2107,34274628767),(2108,25549696675),(2116,29577003156),(2117,8776879538801800),(2118,29712021170),(2120,32274499747),(2121,15145839962245),(2122,16792158029972),(2123,59091649),(2126,29581197452),(2130,3419218112707644),(2132,32808988850),(2133,5779596979229220),(2135,2301059322084894273686),(2136,32797451427),(2137,23798562454),(2139,22962927866382),(2140,51304494647),(2141,8777502049804489),(2144,55932576),(2145,4006951489215751851),(2146,66974395),(2149,30252831392),(2154,37032582),(2158,4601426637876966541),(2159,16245743469133),(2160,24603604110),(2161,4602449116050059426),(2164,16383207119558),(2165,4006810749037784198),(2166,28642218681),(2167,29167271566),(2168,31998184587),(2169,51304524862),(2170,32274502853),(2171,6836922120737924),(2172,17075377129621),(2173,8736113188895),(2174,595841864647958121852769412),(2175,7754327270167174),(2176,6556962062936210),(2177,16589365548174),(2178,33479309520),(2179,8776878597959816),(2180,32946379498),(2183,30115183681),(2185,32400839881),(2186,31721608352),(2187,12117488255117),(2188,26267917514271),(2189,15965777612813),(2190,26882675334),(2191,13081841052814),(2192,18423023689),(2193,59853461),(2196,4511425704498371204),(2197,16384951946382),(2199,16245767606917),(2202,24873615500),(2203,16314604524676),(2205,22860087309),(2206,2165675699789123078),(2208,26881102468),(2210,33483506381),(2211,8847524772546700),(2212,16865848279194),(2213,16317309628629),(2214,8386962400025739),(2215,24603868826),(2217,32405557920),(2218,32397162144),(2219,30241010828),(2220,27425315465),(2221,27417975428),(2224,13490522991125),(2226,34290121406),(2227,2165675699789123087),(2232,524792144103432805420036),(2233,38401764895),(2234,17075374762184),(2235,2996169743513440806),(2236,65874060),(2237,16383072373902),(2238,34291184366),(2240,17556947710136),(2241,4404043547412622515),(2243,3699788616697973892),(2244,19074671117),(2245,6836922119429764),(2246,1792762621682012202116),(2247,27556656268),(2248,33347719880),(2249,16864778488452),(2250,14595962014349),(2251,1154438325033162529392781),(2252,17213353486002),(2254,49903267),(2256,2182033472508149274),(2257,4331810379952923802),(2259,8668024525903510),(2260,30255718605),(2262,22962928652831),(2266,17211460253338),(2269,34290918047),(2270,8493819694731312),(2272,31730014915),(2275,8740416812575),(2276,31721608252),(2278,9768785966623),(2279,32397160608),(2280,13238067549753432),(2281,17555867409094),(2282,47270111824),(2283,33481149112),(2284,25953136816),(2285,32397162168),(2286,33470905520),(2289,16518620176438),(2290,66970299),(2291,34288796347),(2292,34290131646),(2295,43850377),(2297,30255718603),(2300,16592591494832),(2301,32274470565),(2303,3500820990655270020),(2304,2254762350482360162346),(2306,29712021175),(2308,34275423922),(2311,16591650660000),(2314,16930540701334),(2317,27020186634756),(2322,33333771895),(2323,15696548432533),(2324,19662508932622),(2325,23666968716),(2326,25147043494),(2328,11429486858281),(2329,8811378329097355),(2333,26881104521),(2336,29569924756),(2337,25543392915),(2339,13081841319566),(2340,8847524773337796),(2342,30249680056),(2343,27556658836),(2344,1108825958437523311108),(2345,1034912775658805414404),(2347,26128994564155),(2348,15147331820165),(2350,8388202041261710),(2353,17075377134292),(2354,29712021162),(2357,24202298040397),(2359,8988400770710690),(2361,47276409436),(2362,32265781841),(2363,59091616),(2366,42751012),(2368,7330466070831164),(2369,5992634760854028),(2370,22860077116),(2373,62212740),(2374,62212745),(2375,16243344099390),(2377,13081846038676),(2379,31183161448),(2382,65631907),(2383,47270113357),(2384,37556868),(2385,44648588),(2386,41965093),(2387,46221452),(2388,7754883076794508),(2389,31326309001),(2393,17144229513944),(2394,31328406153),(2397,31871047845),(2398,17140310936708),(2399,28672284467277),(2400,24274237956173),(2404,13378461434423868),(2406,12407864320630286),(2409,15143158494348),(2411,20217629527567),(2412,14177456167558),(2414,8742039296493716),(2417,20218434833929),(2418,16270803533),(2420,15350261967935),(2424,30917873289),(2427,2346201817042747686455),(2428,16378902418055),(2429,31320526470),(2431,34288009915),(2436,59853449),(2437,61164169),(2438,61164173),(2439,25009408653),(2440,62212749),(2443,60141781),(2444,16792291459725),(2445,2291987044771078206),(2447,6556063871077508),(2450,17549419704496),(2451,27425327757),(2453,8495335842613384),(2456,31729996880),(2458,16521160351833),(2461,33350342356),(2463,17549418917536),(2468,16239836559921),(2469,66970295),(2471,12004203831792708),(2472,8354461990884038),(2474,30256767177),(2476,61921345),(2478,63292105),(2481,1140123200426818990326938),(2482,298910405483810527054027113626)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29541,get4 s29541 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29541 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xde9d1e7498d8273f548f8e483720e99d59204c32620454876ad9486715838e6f954870df83b2756547b21388425345477731830e629522f3208c867a94ca748b9de67b08ca67ac485f2179dba7728c86773485f2178c9a3239dd9217c85e76f4c975758c963289eb5324cc923299ea91a4c8d61a454735e899320d099f1519c38e685544f51398be0ee9a1d513c3b20eb98d9511d4460ec83ae640544763983ba6ba543f76c9aaa2349dd150dd4360e5952950ddad20e99ae950bc3ba778542b63b98f60e598e5506deae0ee9e691ffdf661ff4e930f3a2769418e9120ec3ce0f289a120cc8322ce8839041c1064ba541726fa139340c87277140570158d0109ce0f209c4d033409522216953509cc2f609c4f5f4968f578e391e131cd2ee3d592d105ecf5e31c816e05e98dd500dca6607833a6f145e7179a2814fecc9a76453ef12f81a612b4c1f357898630753eb91d84194efc30a60053a77139e260ce98a94dcc3266bc533727d89f24a9530b25893a5429c1ce092434f279a2910ccdd3277e431b42983325f2834e6b943070c1930a4cd831942dd0b64bc535362d989a23497c50c1d30a6008306607530b61793366ff48fb04f88f91b3c6ce4c2533f67f8df2680410704192ad4c7cd4a3718d2277da09d0ccd0a60cd83325f7502b5738aea40a52e76e4865677548ef34e84be12c848e23b52db14aa67d4aac52a12c529b0ea9d8d4a4cbba31e4edb1748536407a0720be83f23b683ee0d989a281e528b112a3b9497cb561479e25495cb7e2c148d721b88d521ac2d2858485f3209dc1211c2d22a282c62ab8d4212b483b217884620e485f4b0886a4a24833495885e20c52574ab88464a8524f67c99a63609a01410dfd278546137d9861104ec13a410a0ed172c9fa1724cab1dc9cb91f2c0761f2475732a8755398c7d63984e232ac8e213fcc9323fc4d6b8448d691a7cb121a7521f357a15d486c31e8b351df05680de8c551cf37aa369466e4561ec8d1d20cc8324b0517b6b39b7945bdf6273a89e92cccb3233b516b0f7840a339424f0718a1e093514f3569b6e34b96ad44dc8d26cb426727e8265093c12e093512734e897a36a4267099a4ad445c9f6049819133fccfe3fb510f21b886253043170d283166be45cb1729611441dace6e74647040864543bcbf267e50bf18c92c540edcce0c398ad3d1c1265df4f375ce97661e795bd31cd7be5e84a2f6a5a2c26e9496f3cd903923ec6c625b8a2e0778d4e23e8f452e4cc722e44a072808a051adde364dc86b542ec20a42e802687f50bb082a1fe5278006008809a1cd50b747a86324ad50a75f49b320d09ad1416db2a63e817a5f6503f5f5973e63c4b932e4a5ee50b4b932e4903d3ffe0263ff50430ffa48d40fdc864c74f373cd87a940cd2ea47886324ab4b4f5f49b2e1c19b3118dc6362d3903d281ca064a9418305d81825de501705f98c53b1cec6466501352b91c9400ca120a9901624a8a613ffca029644ffb28482a68778a613fdd4d621694e53f9c0ce4a64fe36fe93d53f2d0a6058817e68c4fc756292bd3cccc2a3cc482f29e882d3eecf6a4004853644a0b280346931a494e120bca8e30343830e0978d1a4c82e2148832531404b01286913ecc922251a5653e7c76681e4f6f7459aa22349d253ccde5e61e87067944f2b01b87410e0d82a0e097f53c5c0e286a89863c3c0a61d04f0b0dd99b13bcca1e9544cab19e867e32a4eaf02591793aac94a2cf480f2038e050e6d64e5ac839a56b4ea703ea26d396ce5a0924e9f63899ae23499c120bd4ce20b94ed3a5dc2266d83827474e9389d98f53a3c8624eb4e5b096820a0ac42db0b69d9275c835261140f303c9bea61183427644e530279011390e6129858e3f2bf8dad289cd5a289a2f9387c9c28a34b2f2f28b2e3878c79372c7ee5da4da70f683d259a4d9b60a98820e4978d346e11a83346470f383c697f8645345dcfe78383867004d0321c8fe130ccc328bb9c9530ccc320c39f5a7004c335fd830a61840ef1c180ed2dbc23a5614acf2b38b6e782830a7084c2b30a9e561c2987530ac6fe1c0987d301c85a21893d12c5cb1679b4bcf5fd98820e198292dbcb6e2b34baf7449c160e19e452dbc3260c49c012b5cad645a43b769998ce0ed9a192dac3b666a4b1770883867474ad72b583120ca97f52c0da1a0e19a2d2b5dc2261f830e72b4acf72b9bb60cf9c952b0de6270783b666c4a7721b884254b495f1c197a5204cb162d947cb98682e614da3ad1e9c0960c4a2791cfc2b2734473b28fa1f91cde1ee7d1473387b829d03fc24203f80511c9e4ee08e8c5d1bdc572342847d1adc1f214146a765489221de468f01d80861fb40b305780aa02c46737c386474398e2d18bc9322758e2517ec43245844db0ab8249135c9a603843bf2ea9be102ac0aa05743475c596fe23495fd0bdc2f61a942db0b6987e0d19e090b6c34e0d298610afcb2a36985f90aec39e79b40db028806203640f303c97f60d39c21) (ReplayFast.packedGroup 6 0x58225087c0160874b53005a1c52c4c0168c34ae7005a0792b0c01680f4ab70058e552acc0167dc4aab0059f352a8c0167ce4a970059f3d1d7c0162ad403f005803d13cc75e13c86869a74a877a8a17128dc3729004a177728df675f49b32a2a121268d7ea6ea83226f3433b0ec833a61a830a606433b0ce830e728497725d9c4a0df9d4d25dc3b20e39bdd22dc8b60cf960d22ddbb60c99c01220c8822d68b5654944471118ac122cde9e72f832678748835c29551111c4460ec83ba648483b4e9883a0cf834261b483b8559c11200cae603742bb2009c220ae9d91200c8020e583b2772480371283a66fd46fb75f86fa772478b7729d920ee99751bec32672246d320b88051b0c3b20ee991519fd48a0f38d1d19ec12a04b865919dd6ba5b695f5196c01687b9ed917ec91e24f8db1140d40214083224ef455328d88aa10d9745149c0168148c022a98bba60844f70509c2e64c83ba715414313d814279f44f70ec83ae67f444771083ae6794443511996910dc44210d88362129535110c84e219887654b4437550886254c4417739995e0e89d1d09fc21a477427b378a539099c23a076c2ce0b1a455063ca120a9a481037c9c2924403b00582ce8ff40330eb9bdd009dffe8549fe20b940170058e2206390920638032200a21d005c03220080de00c81da5a3803200e86760058a962a18026255897603580562e388b27a99e9262895b25598706305917245f844609e41db0638a860378aa22ff80324579156458a1be51788b1037c18e00c80de20081da0ac815a00c8a16037818e20081da0ac90de082968e24a8a3619e829e361860211041db2a18a9600c803a5a389762208b8e19d801600980d624a880206381da0999f466e49b825f895661c1915270690fd099c8820638aa22a18c0217e9b3e0f29105063c18e00c8802430418f076803219d827e4188d9625a966e8608d120639089076c03a438418f165826500cc032037907a2a180162a8818e00c8aa22a18c02105418f2ff931253f403300e80de19f818e00c81da10d916645691563488f22454a226063843600e91664568d2207691562aa8a863508aa22ffa0b64584437076803210d8e2233f803a4649c1a44044372a181da2a88bfe58da6b109ec4f62f941db2208aa22a18c0200e818e0378a962a18436149a38221e8b8e154827a0769165154c5fa7af9dd679c838e20e9d5110dc03a0638aaa2a18d427b385fa77a883a758838e7a1403300e8aaa2a18d4246b843600c91aa1548bea7b3455326c80332208031063c18e154803a46b84362aa8a8635080de2a88a961968882300a38221e9625196c18e00cc55200e91ae10d8aaa2a18d420058aa200c918a04c8c0e04999f9154cbea2fc91aa2209189063caa22a186fa300801600c85520638132540418f2a88a863008aaa00e8d4203786762a580262c4811a8e0882a21e8b8e0639ece7a69ebe149827a468918223487066b1a23a62b427b2d48279149c03a19691b5063c03a2fa91ba46d919e45f8d4a3d4865a8ea85263058f863e689a28098e6604d88b60e9818d154caa22a186fa300803a0378ab28e0855220a887a1b08bea46d919e451a3aa37485963ff8f851b0c9fa00e86c246d919e451865a8ea8dd245d46c300e86d246886c245246d327e896a2928f8680986d21e2913d37dcd827774ab31be8aa22a18c0200c801604c94fd1becaaa2a180de0058ab219e80321bea3a637f8c5204ca5fe0b995291bec0de19fa226220909e0058aa200c8a8604c8c0e1be803a19d91a242691911bec032005813200e95de27e8aaa2a18d42009886e2928f8680986fa4a991963488dc635288b61498df60ee80d65e7509f2aa803a2a18d420058aa200c918209e888204c8c0e45c812643b509b04995e941ec88e5354f9714a847d2ecc20a0a9a2ad09fc20a54880dd00ed5ce418803a42480de56295be430827e2ec90f109fc0de562803a56f90c227e95ce41882b219f8aaa2ac867a2a18f966c18c5258c909e378a0aa426908a41e827e3e055cf388958956fca127c6558b2a88a86300958953fc2e653f4b132878b11562c03a0058a860b985fa5218aa22a18c0220e95477789da254ec3b26ff552b00c919a33594fd00ec0162a182e600e55230a8939900ec03a5489312287952a20e8a862a88c02521552b037867619e9f0632f8df9548c676005867e2a88a860b994fe3038c022878cd61f855178159235542c57212a403b00e85d28ee403b542801600e80322a1802698f82e6568550b2a88a863038882300550357494ff522883a3474fd71668fd517ec43a17e548f523a39273c838e7784a534cd8a51220c0de22094d731695b1534c7ce8d454cf1db9f921f754a317da071072c2a2082939a03781c911ec52e11884ae17d847a52896b552ce486477907d4aac4524aa54af27ea63552ac3626f24c135a88c11317cc12073967609287c63174efb4cd8a4d3bbceee3be8f3e3e4a599324c4223248c95527c3a6)) (q (ReplayFast.packedGroup 6 0x86824e769837274b424f0e990f1086de46744837a76142070da82221cc42032bd822907ec85e3248c9e32541b30fe9069069e5160b9819b2ba8ce504eccd236b4107126848208640cb2b186fe2c3899d031e296303401703191e200592ee18680ca03191e200592ee04e810607e9259041c10603191e20a992de49e8cfe4ab8a1e10c90ca06685a245f9235066ccfe4ab843227e810642aa14a344895a25992d2238929504ec0ca49e810603191e200592ee432829204e819248d925a3029c3e1689e45032c10603191e200592ee43285f20a880ca064c20a19ea31d041c0c647880164bb8596166925a11a9279032cc0a70f9e7d031c0c64b780ca041923600592ee0ab92d9041c1064ba80164bb80c64b780ca284a12e0ab90224b493322498d22496859616e85ee1988e2a0d39e49041c0ca031a01e4b740cb49e80c64b780ca041925a164820600592ee432819248d8ffe4ba819a3c98d12348a0664b4419b148920d064c20600592ee39ca3428b985124ba8e765c488ea8098d1250492d1041c0ca49e80164bba18a17f860690492ea48d9e3e11481de1468d4e3b440cb49e80164bb85a616b916249640c703180164bb80ca49685ee04192ea59a8e7a30587164b041073748596081961236585ca7fd8f826d79ace3448d223b885ba0d592d248d855607392a9032c62229080164bba0024ba81065848d962878f86860a1127cb951e4b440c729082628879279005c0160329259005c01649e80c647885b60648e1648d4193005927a16680c6478801649e85b617d843245c40cb03191e2005911a49e40c743280c649680ca4b7818e16f8bb1032c01649e80ca07b923610c8fd5032c0c64968602005927a29090ca88f813605692c22128eee0328a1e0648432166917d064d236005927a16c9e3d032c0c6496860288f815a4b081364ab801649e8fee3e08f3e3f788f6212843244540c7005927a37585aa03192ae03289f693a8fee0808f8248d8f3e81381ee28a890a4dd860e4b09bda4d240cb4b7a0d248d92de0638bb201c80c64ab801649ea2b63fe882a85c904a3cba02626440c7005927a43290ce4318a1e06492de0a9818e2eca1962d6807204a929642e858e10c87360fd83de73698460d680c603380ca4778402102819a069854a8b89d99064c01649e85aa06492d223a8a464ba4193005927a16a8f667b74017432819206c81ca00591e1072ca1e0a89f9e1758679005c19238281b20858a1e0aa81b6095a18200595164b441b30648e0a0aa89fa4968f5628790ca0a8820a7e7a49e093812a462419338282aa06492368f191e2290862204189fa432a38e3b69259064d2ae0648a86496419338282aa27ea4ea0648e0a0aaa4ea06c92ae08590ca072939a4b49ee24b041b338282aa27e82a2064cf7247840172368dea06490ca14b80162b982fa9164017064852e1188d6212c8072005419306488ce4baa66a382827649e82aa29089f23658106287a38e4968a4e8448f8606c940509dd2ea190819338281924b782aa4b4927a25c85e24ba9ef2478903216d8f1e1de9f0a41490564b092963d29fea04fa16e26a8275178c8ea4b441934b489fa2908a1a07388ea4ba896a178927a3969c1a04691e229181ee167934a10c81364dd883206445e31789fee3d745c77b792a5170c97a23b45bf1808b590aad2de0ab85c246491e243292ee8f1818e0aa925a06c85c616fa1963178c71171c18e2ec92fe17a45c34b782ae28485c6298897e098a01e4ba90324bb85c24a545c709892de464919e46592ee170c2ae28485c28448c124b4925a2808d22165a232804a4ad170c6f20ab81b23178c7217185c248d8916496519f4b791962249295465d2de8079031464e01e4ba45cf173a07117ac5ea2d6518b0709183477873545fc20a4dd81223c881c6396812e22a84361139d8d45dc59a00051731139d85459e21212f516317f9235457d6aa45783720db964d457d6b20df96453e5dcaa61c9e3a7908bee791420f085820e3e5515b01c82367eda251455c46212b515314792e9452de72785931a7eb5147623983e0e297a144fcb9e7c29fc5440cfe648450ff7838d8279b50f30e39cdd43bd0f243b9dc943cc3720e99d4d3f6ca1643c838e22e8fda75c50f373b9cd63609ce543bc38e73950470919045438de62707839e76350df50d9b6a6b6839e6c9447b2f4875d005c01611e50c300594a909cc01609c4dcf0058dcd1adc0161ad485300588513e7c0163e742f700582f5427c016937404300580411cec0161ce473700587351ccc0161cc509b0059821425c01668450930059a81308c016308457b0058579422c016425507b0059641418c0166a24ff30058ff13ffc0165074f53005a0b13c8c0164694eeb005a319395c0163ba4d670058d65388c01671d42ab00582a937fc01687b4cc30058cc137dc01655347af00587ad32cc01632c4d87005a6c52f9c0168364b8f005a6c91e3c0161e34b5b005922107cc01607c4227) (ReplayFast.packedGroup 6 0xbe84050cbca12109a20a20aa02e35f832e56f80f210185b616192a204d890e397845647f458737185b64a8813e69a9d4669c859248985f6492446b33584f5109c40616d842637180f218d92b1109df16101c2a6284a02e16689010e0e6561d28b822f9437b27085850dbc126564432f0a980f20cb95be0db93561e893590dbc5b637186364a1432f4d985b65448dc618d42fb16d86350a9c18e2ec80720a98a1203c8a6624aa2b67d142b73b191f249f42735aa82720dc838e5b442735ac837a5c3421b08687de2fe8e6e2b0846235c421b11a9f61069d7b20e397a9061c0be00f40f3226a28a283963e82f897e03880f225c9f7a5cc8186248892a249873604ba62298680de0ada3d24008272069821a4e8958237d80be0ff8cdd086c6222e48f95069c89a400a0be249a3d225c897e03c9f7a283873698887de27880de986812e58f81a60f68cdd069c1a60fc85822e482190adc97225f9f7a2268a0e1cda6220379f862a0a61a04b97320b1892a248916a3fe82b602f84060f481a50adc972249963e8a285ca00f8906048846e401861d061c2c624a892216f853a120873604ba622986803e0bd80be45a835903ce0be25c897e24a892658f8a0e8a2889a5a480f208581860b383620ad853a16a85f65d4850e3ee812e0bd42b7226a28a5a480f206183620b3a0be248897e038892a0ad82fa07181c217280be0fc83c20bf8e350bec9728a2889a96e930e33c83ce33742b7226a28a58fa0be061897e03889720f282b63d6832e96ea54e08e92b90ade0be226a28a06183f60f283fe25c965a33b930e08ea54d061c89a8a2963e5a480f282f897e038897224a892228385f2211818691582160968cae3ee85ca27782fa16041878a2a0be25c963e226969203c85f22839a0608e82b606142fb0f483de02f42b796e930e56883e233741874e889de96e969630d84bd03ce0be25f8972283889a0e0812e03c94867f09f6229f937d03cc38204a963e82f897e18887e2038891a226878628c8bf639887be1ec80f262897f661d982a0ad805e2b6836e6118cd232f92ba30a987e62180522c38bb637b8cf664340f30e0812a1eca0be25f8e628a2963e18887e2038889a3d692621fa899a061842603c9bea6fb880654382fa18741870619d8a1c091f91fad63e82f897e3d686221f880e21088cd25828fe247e863e87d8c690e0d63e82f897e18880e225c8a0e2268cae46687ea1ec8cd2572838258291fa1c2817e66d47eb1fa9f6252247e382f897e25c892658f8a0e8a2889a315a3ca9a58e2614e89de2798dda3ee9ffe211812e4f7a326308478f2ca8b311cddf661f987e294589e23da46d31668f5919ecd1619e9bce0ec9d0919ec37e0e39c0d190c57273a44df3f8863e13791ed188c59a165924117cd4a214e45eb17a964659783a659345eb17a83960ec96d117ad70e0e796b10e1d0da5aa970e0e1964d102c9d6274840a4479705179d88e62d8df262b45e353a885a53642774a9885a532424f2b98d0d060c0ce5dd417709398a205d81825eb408f0239dbd093c24e09d40d788e8f1203545d7169843247e885a4ad93027f593e1172c1c6070803d16fc12214e4087021888e316835d155d7fa22d85560ce832a0d49bb116ac46214e45570ce97fa5fc83265f9446b11897510cbc32e11a85d65fb446b0e783a65fd432f61597fe0e59881023c3b26fc4087316888e0b3810a05583f60fb83ca0218556284808e16aa02e16e846a0cba32214e836a00e8462085975212e8ae22e345bb28482ae907446b31683ca0218a1216a815616fa02e023888e628815a0fd810a284888e15582ce8c8836a08585ba874846a32c45bb47f888e1558a5a290863e3f886d294785b618c93c116ac3ca8fc408f0f2808e8fc45a74ea885a4eb408f02183ca0558c5a16f85ba02383960e785aa0619881023c5ba31685a616a8c5a05583ca02185be1fd85ca0239856175c3b261145cb76683b2776408f0c3804631fa5c60238e9a29ca43516ec3ca0219bfe31681560f2808616f85ba70b45bf284810a16f919a085825a221a23916fc062179a2b116ec3a616a81865ff45ab2f18ade1a98c0d169c0860f283ee31685a66ed9bae0e8990a1a9a2b206197e5169dc920e59cb5168c5a250a83a272745a350a9b260eb9ad1155e28a33a8cee2f1854b2b78c0d00ec1c20718039148de6a146d9c605f988d11ac6e24e7408722383ca316810a02187b233a40872238c5a0f2819a055810a0d9846a0218c0e31683ca2238ce911ed9e60e99971066caf606640870b3a1d228398c21da892e1b88af61f88042021907911ac2ce01da64e0898a0e1e38d867de8cb10d7c82220789228f940f72ed80f60d7446703e80ae00f440b5d3974a27a44035b296ce27a435b2498eb9060d3f606043572c784790d3ca3a2f2a2f90a4d2a6218883654f417705d816a5e1424f05c824d09dc4660619015098c3ca0f1907d03bd83e71c9d5203b9d3d093d3f6119816265c421b))) (q (q (ReplayFast.packedGroup 6 0xf791de1438e2a2e4972d012c0ea343849a03880760b98a7e1208d4e7f096aa986a62222f9f7a19b973658096ee5d295e255d819e012466f34380760b98a7e1208d4e7f096aa1269f8a98688be03a9f7a0e383465ba95fe5c195da06796fe01280e255a404b19b805a0128e3a3c14d4f27689d655c4d0f27689ba96940eb7d980e931ccc725c3839256b4cf756e83ba5d84c5f27689ba0954a8708e96211adc9322468db65bf97165bc970656b96721e78d820c993e103acc5e12384a6126892e2468d161d3a51a33d891a317849a129848e345893236d86b634380ea0ee83925bf97165bc97065aa879e36083c24f8832659c40eb317849a129848e33d8d1603a970e2a18c720f096a9345caea8544a87317849a5bd848e5bb967e132893224d8506129891a36d912a5d28a864e34d0f31784a603a95ba56b8df256d4cf703a8c5e2598cf656b95b60e9959d33dccf644896b133dc3a20ee96d1325df8643a4c730e3838a56d4c5f43a80eb01d86b624b891a98680ea1d348db56b8df256e46b727689ba1ad825a31787ce7e2971e5d98df25dc46b727489ba25987ee986891a317889612689d226e89661fb823a04a848e1298c72236807e232892e24c89361d38db61ad866a324c2b66d648db236844d31cd6aa5c7838e58a43775aa837656b837256743770e283765ac4c5f24b891a1d1a6161d048e3238838a258420f302844a08349933178399083c992083a54d264d9da2644417105838a0dd9d91264c9920838c2531ad2ce4768d964b548fb65788fa66d4c5f56783965634c37410924e0eb9c127178d827134c2376383ae6fc4c137468f0a763491f71c9a3e7529be2757420f264820e08ea6223f1420f3048e6e0858bc64d1891e988882e7188c0a303a3ce2b78aee308820e12e80024cb85f630d8cee14a933a0c0841a2038c3227a4c3717d800231696e603f8c3359983965b84c2330493460908665083c25208384b9304e6224af491f302891e8ed8e6d247e62224784be08e95c524fcd763e98b3d247caee303891e99d8bbe2f08bc698888be4ce8052571491f2ef8bc22f18c0a2f2891e014a622571491f247893e4cea61a36e4bcb24689325c796aa36e83720df8cd29889645158cc0e2869f91157c5621579fb516ec5ba6d94bb758a96060ec9621238c8e26644baf70c99ce0eb9e452e3cc9a323890d2d7de0e0e499912ccd81a604838e6014b2b01680c9219db7a0ee98f9015c82a10d9f4201546e74d792de21993d9055c6e605588192c5caf62b14b038c7a0ce08487b12b1ca620b94ac36c29b620df9ae12a7ce520344a875bd832659f4a6f29b9b5529cc36a29f8a9e0094a6f6d283ba63c4a6301f80760924a4f6b89b860ec9b61061c93624b88ca06140bf248892a02f4a2b6b59b560ec9b49282de0678783b2701485f2178bad27cda3a2c083b227c49a319e8c320ce8a0226883220e39bc1280d7ea0e397fd27cd46668e49ab78aa251267c05e0cf80c9264c44a30249672bda245097d20209791f91ddc34260945bb88d9b0e63f837e9889ae513cc3460e3912d063dd06782838a0df999e9889c09033c2ae25984f2033818e19890223e392ba16e8922229877619e497b29b8a6a249a2c9256cf8e40992b9063c95a19280ce3e3818e26483ce25e499303389664ae8f8e2299022248895a192818e284a1e204c807209489e220983ca25ecd7e2e78a42820a52d259c95a13c85ba1b08656110490338c8e2e24989c229946c31b09c7900cce9600c838a24049636f3994e0eb9cfd1ddc9fe0fe83f61dd495b033895913cc0ce13c895b0ab8c0a437491764a830a650418f41f8bb206380728ad490f67d9e760eb9c51242cb5a06349030df992513cc4f216ec0ce30244f314482ae19883c652140cf0ab80ce8e7436f25d8b15033c9020aba4ee8a980f216e92ba135890a112882a281836e17980ce59891fe4808d2213c436f2f88cce24380ce59891fe348836d243c666167851262385968aa85ee243842a2d79851243d30a481490b0aba4ee13585128a9844a242988e165a2aa491490b199859e598896217b929d241d20656491fd240c2ae93b8a1203c849e35fa676240a2921288782084836a11295a1240dc6293147ff25c8a0a1ff48fb0dc997523dd8ca5e2817266646c31b099a20eb9c0d23bc38e67f48e3653837e64548db0f18661233c3c2155403300c995d22dcbc65a943b751383b5226c02a0038131217c85e0e3837e70c485f6f583b274b4847768942e66148335f3837e5f2435f3368cce34740d7284a02e2238c5a29798a20d789223ef80d5207caaa09448076dc9b9e0ec9aed035c09a03547f73568a12260a20a3308db91fac3ca88f47e30948ed6095476f1db875d093caae093434f377834d032cc8e03247a30b390c1190c84223e4637280931d17dcd0a19044670b284650d5c2ce0d545b701d8ea5161c2d2341875d109c93e3fc42f70b282f5101c62a771432f2bd8aea33742fb371832e) (ReplayFast.packedGroup 6 0x34e86be3eb991216c8cd632f90d63c5a1161eb88e23038dfa1de48e32fd8c3e1a445b325088da16c932e20b8302226a6223358cbe3348c7e47c8efe04e99122b982f22e98bbe2f0883a01488e2091a2024e883de247a54a6bb48e32ef889a7e4915a085a20116ce6223358cbe334844a03c8bf62fe87d647c8f5204e90963eb8f162b9892a37e883a2cf83d60f48da64d29f560ac85b26df48db3358cd22a282c62a98aae1d9886a30388da1f5a1f23c5883a41948db0b1a545235c8e272645b344c85b2212938916cc5b216b9315229c2b228a48277d9807a8218679207c6921eb47ff1de87ad1fdcf5a61b47af0388f5a62847a70f0879f7139bc60ca98011dec8d652d46ef3a393b91addb16107466f3848cbe0f3836e19b83420c48b3119bc66e1ad832a28097f51addbaa0e386711abc3260d497e519cd61e0d08312604466f6f09c4a0ca97fd0e4c66e19c83920ee9cfd19cd94e0e38b5d19bdd0a668838a7834647172823a02f8a6518bc1020f1867109cc23a880403700d8272811864a195890218b8cca25644db12684d918bc03681186561928979185d32e28482ae2074527269910109ce04600d86161499f8609c86561919585185df0a283827200d8616347906a1ff9f7a1fb848232a4617283827200d864a195890229983ce249948a38a9f663874527283827200d8526192865619193325619f0a038849e17984824d08fd1149ca7e28382720ab93327f0a22909cc2ae08380f22838a6629a89261f382722bd85ee38c8e92199422b26c822a42745070f3948513bda7e698838e68d44cb410834e0e39d510d3cee60bbdece3609ebd09ccc0208a8dde389403717ba49900be01e00b8036113402f284824e00b827234b8d3631842730bb82725688d1e0408d5a34f90e68be4273260824e35682721278db909cc24e2bf802e3888da209c89822979f4e0bb803634e8d2e0d3875e7fe8b1e2c98c1e2779f7a13283f620988a698687ed132c24e2bf82ee0e6df8641a434f28e8a8e377834e42689e20d5805241a42730bb824e231862e0e68ae20d582710e6c24e356898236e849e18b82ee56889d60fe93050bbc982356a56600d852509ec9920e683a20eb9645093c2ee0938ef613b89c237889e627584ca0938ef600d8a3a8d180e209e44cb0bb824e3bd84ca13bc0364c1a2fa31b8b620fe95a1132c9c227989d63bd803628ea3460bb853e27089d627984ca3bd9712126a61a8bc44cb347a1ba56842ef5c4803628989c27d38656113427b3f485e5093cef600b87ae28980363bd8b862de802e388909a0fe97122609f0a18595a21209b1100bc2ce0b18036260802e07695a2534861500bdef610882ce0b182d200d8d5a2608a12807827a23a9f4e00b877a185948a08e84ba3448c7638c859e281908e42a908100bc02209ea01e00b815e42390ae420a39a417403735689822968a127bc90d67d3a02e09380222a680361bb82ee3328cda8be8e328c089ca13b81f50bbc2ce0b180360088d5a568826682b8766272852e07d424f09390d603c8d5a1fd8cc24018ef63768dde34d849e1288c52359a2f213282ee1418cd60f789f1141cc0e33842ef4358cc235690063bd8d3637780f21418c0e09390d63308d5a80790063768ef634d8c5235987f6128a2f2132849e284a02e0388c7e3828ce20db8da60bb866e58742ef03886ae6f49c2a5fd82ee6ed46af038866f1b48a01141c24e4358cc22608d5a4018dda3bd8d363148d661fd84a28bc84ca3778ae62c2849e284a02e03880f223a86ae31f8d7e1418c0e33889760ec837e3698aca1e99c6d141d44a3038c7e0db8bce2b2834292844cb0f18e6e338424f378a53a35689963118c3a2b9824e2ad8ef50d1c90a2ec42532f48ce1012c0ea038834698680760b18506012838e5aa83c204083ca061404b0d1a61a094804a22f80ea7de97365d284ca55d450701288be03a9f7a5bf956a5c184cb1c1928d0d1c25222f80ea7de804a22f89d226e87ee3cd92a5094c9662bd8c95012c04a98882510bcc8c622f8bca350425343a8966012c04a12389da26e825a22f80ea7de804a1248346094838e0bc96a9102c3661d742f304083c201d80ea0b183ca0388185094c04a22f80ea7de848e124912d012c40a5bb89ba09489da5c38c725aa825a0f0967e01296f61298cf613283ce0f2975e5788b1a02582f23a68ebe11683c61509729102c25210283c231c96a9102c6b6353893224d804a14189d226e88be03a9f7a09487ee276866e2a18d0e12984ca23683ba5bf956a1e794321c18d1610246b7353804a27489ba22f80ea7de82521fb84a698586b637c8cf5353c25243a4d0f56a83ba5bc4a875ba83ba569466f59c83ba565425335382525aa866e5d9838e2a1466f01284f37e284b1094c0760b183c20409fc20f28a7e9848185012c8be03a9f7a34380769889f8a0b9849a1208a7e3539fc25aa84f234389ba276849a0948656120807635389d60b188ca24c89360128466)) (q (ReplayFast.packedGroup 6 0x336889e86a8f5a1e98a01128c4a29ae8f5a03897f5128df6698484a23d69862146c49e179851733590d5128c89e09b4487004859a0be802e03c90d633592b608bc1262fc9c267e199b9047c01200b844a04791f60be859a4f1411f004844a70b898200b89427d9804a7e1a6120b98006003807e1488cd63368a120a9940a1878b9207da1d63e540130478cda0049c2e79a9f869848519004c11e0048cda08b9c461668271047c012057811e166836711291f508bc2e601fa6127e1815e2b1859a15ea2f223a9f6611293ae04985b212082b20829ac21659395047dc2e23a8d7e7d99f8698482e62b1807e15e86ea120849e1e0874a047873630a8e9e4f340131bb9c2e00481c608b8cd20d980220b282ce034a54608e85ba14588310d9c22e00486ee0d9a54600486ee08e9aed0d9ccd22f18f521e980e226188521288da908bc15e1bb94860b39c12004848612881c605786ee0d98b8a23a86ba2dc8cda08b8a1e03787de8cc876d08bc6ee00481c2071844a08b803e13d8102521422f006932e110948a0ac822e0f183ca1cc43670d9881619b8cdd0d9c1c625080e20348986008886612891b236a89323558f525418cde2258efe110948a08f822e0d9916d219c0e221986c22258efd004c6ee00488167119802233817268848cf0f283d65218cd21e7466f0f68cc619b48571638f59205ccd633687a652146db3368cd620a88ce098401300480e22e286ee70b88ea250844a21588161b6485703888963bf84691b6cf1639684465728a1e44e40130388b8a26186ee70b88ea250882a2058f161d0894602986da36a80d234b8012541875e3378bc695148170388b8a261844a01b8a220348e5a00886be33783ce31090da3d48e511e5c3c60f293491bbc8ea0578d7e7d99f8698482e62b1807e15e86ee1ba8482127878209b87365e38e9e59847377d987360474783336885624447371cd817e61d473705f879662297c21c3c8d24a9411f6289e526ae811e79946eb66486ea618878205f9e051bbc6ee15ea2f27d9844a166859618e86ea1e0812653894c2443956d1bbc57a8bc9f6623a844a166859616c863b12082b20829ac249045b311286ea665878218e910e666457b7d98a1e0968736335870d145c32a6b2427311293ba212886e1bb93b23b793a9025cc7e0f383ca0f09e126939c960259be289e8baa7828cd2783426319e8cd67819c060df9d0106ed93e66f83be66e415f14482fe06e83c6057948506ec512145851206e827226082620bf84f64bf889a08e823242591ce8804273144826206e89420bf844a0ac8516082a37609c857a52283ca7ba934a24a893616c9f62880823e45b89ea34b8d0a85445b30b391ce425457b14482fe06e826211282b2145827208292fe226823a12fa20234b91ce5418f522b98b7215e83ca0f08eaa4d2457b14482fe52142730f18602522889a09c451706e82627e1a6120b9807e7d986ea11282fe05783c60f082c635985161e083ca0f382b292e844a20783c6166851a7d5451728482a6502a20a2e48cda3e585163d697920ee9895145c2fa1639962508415f0b9807e003800a0019f860128942112a2f22388d261458a120a995be260940a88281f6057861e332a1d610745172378cc606e82627e1a6120b9807e2389f661ba87828bc8d260b182fe112842239689be16c90962488816207a6623f0857a1459225237c1ba0989f8698482e601f88e27d986ea1e082c60bf8865228cb9265548673378dae34b95051e0c44a3328cda2288fae0ac8e5a056a2551bacb8a88345b326f8bdd098cac609844972199b5d098c2fe0988441109cbae10983ba0ec991d109cb6a705426306e82fe09880728219585098c1ba4bf889a88084be12a8d068608d4245387820bf95864bf95060bf844a10883c20d9875e3d48b722cf86da4da86e22288a4e15e869106ec2fe16c81ba7e18a1e04b826208c823635a42630bf85b223881ba04a812e2879f8634b8942109a376098823a1d98dfe12588ca67b916e521457b15e938a212938515ecfd665844971d98e56880426304a812e9278262070918200882ca86a89a2419442706e812a04b8a1e7e18d2e03c894211282b235a95862ed849607082ce0f383c60f0803e359916e15e84261ba41bb250890a52283ca0f180f211288de2878e5a125844208b82b215f934a7d881b9242c0f211284a62878e59240c57252145b3854886a0bf88e22409f8616c84be4fb83ce0f0810201c8a7200f904e11c8f521d786eb2dc86e9240c8e223682fe1f99f6613d48db3368dad16cdf862db84bd0bfc44a0bf82ce0f08bc60ad8cbe334813a644837b3eb8f522cf8ae50bfccd633485b223899123eb82fe303837a8458e42951437b3358cd23eb8c3e435813a112a5467d98e422598492396837a20791463f4858e45242ff33588e24358cd23eb991204e85b22368cbe1128bf628788523d491262b98e5a32b8b3e07081c60bf48e311282b516cc44a0ad844a334813a) (ReplayFast.packedGroup 6 0xdb830a70183ae666436f16694f50c2c0f220d92b60be94e5025c3c27818ace02541bb1b0844610983b60db816a64f991a0c281b90dbc16a189836e0ec890e24587fa44c436f642992e1338f750cec0122ba8afe2bd81a6046844a0cb8dae0f383d1069c11a11290a22608539046c44a046853a046888e3368cca33580f203d801211281a60e4849a2a28a7e29e8a120b8833a4cba0860db433b2ac940a006836a0ce439322780f22c18a1223aa32a1ac84265028b91069c0122a28a7e29e8ae5046c89e3368cd603c801211283923448afe06983c213d811a8ac872615591fa2418bf247f4393223889e3368cca33580f203d801211288da0ad8a7a0e483ca0f083da1b09f66038815d0f6c18e9938b050e4c3924cb836f96c8e49069ca8a29f8a7a2bf867a2b982b503dc3c603d81a611283e2004836e33683d236b8afe52143d30ad8ee50e1c24240d436f0cb9485069c0122bd82fe55e40f7112853a0db8516112853a0db88ea03c801234d8b7e0f883c6337889e03da32e52240f70db8012112853a2df83e2337889e03888ea34d83c67d9849a03d85e63d696621668f6d03dc3c6004844a14e8d362df836e0f783d20f88cde22780e2120861e1269f6614f8aba03d838e06985e6223889e112837b3d682fa6fe918d069da6268981a62fb9a5903dcd7e77f9ac67b3845e03d8e4613b9a2a5ee8ea229540f733e845e3b38e4636f8eb634a80f62349e950dbc012112853a34d861e14f83e20f783c60ac9ace0db95865249b966839b9a126848203d9a923ac9b410dbc3e20f783c6004844a3358af62fe8c663ec8ac22089fde1a4436794b86721e7837e1ae433b18788a10c3c59a1de42bf047813a0ec98ae6a19cce7af895e7a6418f1f1879904ecc2e79f411f7139c3a6f198022fb9c5503be52e047947e03b9e6a7a09e5a58280c9047da9e7169c3a711879e2ca40ef0df80ed013dc467a99eb279a8aca0df947e75283ca0f0a2b269e9cc262c94bd00cd9c69519c2e0f283c20138aca69aa06272d4013004844a0ad853a785844a00482b614e813a7e1811e00c818e098dd0e0df9c11063df863358c7e0f283c22f18c0e1f59e1a7889a567299e261c79c1104ec032335811e1129e1604e83ca78899a605a9a5504ec8d67d9a6121d286d25e2838a609403304780320f283c204e86c27d9a612057c18e0579c9678296526188f3a780418f6689a520589869057c3ba5e2993a6678bee66541437859e2e0ee99a5047ccd233680320f2811e04edf862d1411f1b0a61223d9e2e0ee9e1500cc67a7e18391004c15e250801204781420d9813a121818e00c8cd22e280e20af40330ec837e0b5803232f83da0db831271b40330eb837e11280320f580ba0988532335882284587fd098c0e212880a22618cd63ca80d100cc6ee03880323bf889616e8cdd00cc2d600c831264d418f11282ce0f383ca0f0818e3348cd62f18f5209887ae1de86aa303426326186e9063c3c20f383ae0ec82d6112818e337853203888963bf96560c49941063cb8a3d680e262b413b0b59e160df818e0b383ce0f0830e04e8cde0ce8b8a038413b0b38cd22f1837a04e418f0b5826219e896220a8cd216e877606343670d981430048142081c2060b58386166a50a52183bf35f8c7e3348cbe7a09e722c38aca16e8b666238fb6011a4350e1cd7e31f83ca0f08386334859a69a9e723ab9cb50e1c3ce0f083ca0818c7e1669e6a79f9e8269a83be72d42070b58d7e31f8cd633694860f283c21669e7e69a9e7272d8ad28b3414300482d6250815e0818cd6336814219e8386570836e12183120df83b214c80da71b41430818cda33580120b5894205782ce0c3848614c80e22258efe050430f3368cd621986d9081c11e00482d6250815e14683b216c866e0818cde0af83c240e42bf0ec837e0b5867a436983a0af830e71b42070df844a33482061ae46ef1bb9c6a0c398351bbc3420c498051aedd520d0983d081c3ae0b582ce0f183ca0f08bc651c810291882b2081812e30345b30ec837e03889862e285b232f85ba1ae82ce0f08bc63d486eb36a93222b946bb0b5a54516ecefe1f58f1516cccde0f39d5914cc3b214c83c251d83420c4981914cc3b20df82d60db834260e451b0048942057848678544a30f0a3de57044870b58c7e5c7848603886f22e29e721288312312a545128db168f7872e69a44870b5960a62382be14c411f004811e166848643582d63358cda22780e22b583c22f383420db448700b82fa485411f11291f6004851626082d6047848657083ce0f084a2038889e85d44a319c965633690d5121c0f211290a23bf8cda2278f5a2f3987e0f08671047c982112837e0eca6ba3d680e260e90a20f08cda60683126294013057844a00489820478486128a6ba16c82c67e1a6123d6851a425978a0ee838a61a8bc660945b311284a29ae80f216c85ba0ee838a3d680e25ff913a5fa45bb112a6ba3d680e25e045b326080f211290a24cb8cd6)))) (q (q (q (ReplayFast.packedGroup 6 0x284a02e1c9a32a051932e86a844a0f0811e03e8f5a0be8fe214c8ad503ed88e0ec98ad035c14600a804e03c8a1228c844a8828a6a297891a249892a03583c60f081020218e068d3835a01485aa43940d7521804e03c8a12297891a29a823a08ca20a051802a28c844a2f88cd232f9f92054851217c8c0e78a8aee03fa12a01380f2284a20a80b8726051932e86a844a03e82fa4ad818203598b23f84183041885a2b5858e52040fb1eb80fa3fd863609d415328c804e03c8a1229a8232297891a7e481ba3034147013844a315a69600b801214e82b618b867a33581b9013c04e284a5460f181468f4892611a8a5d051c04e95180860f28a120a980f205182fa4ad812605488364b24153069a02e46380e26fe97a1051c04e95180860f28a120a980f2112815280b87ae0388f5a33583b6060812605199c5069c3b633598d5054c04e951808628480f2112a02e0544183537813e4d3415320a80e2169815206088425374153530883653141074f9885a4f5404f95183ca13d8cd633483c2041804e09c809605a9a6a0eb9a21013c04e79a41475e683b25e04143112802a8dd8539041c106050820a10fa1c200a4143112a21d041c3ca95140fb53a85e220d888653e409767c99320c49945013dc460eb99e900ac02a0a9804d020c53a0ad815d011cc5a056882100cc06a03880d2227897e3c3402b00c8096013801229e804600a8cd23358bfa0208c66038879603ea5460d9932e0c040fb112859a16987ad020c01200a8aee0118032025804e2a0844a14e82b609880827ff402b0118032025804e112a16600a853a0ad8809020c3c61fa402b0048b7e0138a8a34d802a2c14047025804e011893628f801229e892a253954a07a8a8a1128c7e13d948686a81020f28dfe01e80720af8b7e2b882fd011c94e252892a00c80121128cd69a8a566038853a0ad859a1fd4033025804e28f80122ae8a8a29e844a5c78032020892a25381e207a954a72d804632f8aee2bca566041966e14e81c696e404770b84f6521a1aa0f383ca6239e8269a804643d40330048a7e00c84f67f0948500cdc2e0048a821128cd232f8cd62bb9e727a09ffe00c853a12183bd020c0122a28602088a23e0f28146056815215d93a252185ca03e8cd62bc8bfa5a69abe7a19e6a79688d20a4402b00a860288f83ca15d948a11b807a395402b013820a28f80122a08a7e78a802a11f814202084b900ac02a232836a52282427ec414308280122a28a8211f8eea12e83c608e9489041c22218091de8a6873103ecaee2404097069844a004804e0258aea2bf820a03e83de0a08dae2a281060b88ee903ec0122bf844a01380962ba80fa0f1814103ec44a004804e0258aea2bf80fa050c1424d240fb013844a069820a00480962bd804a28f83e21809e2a03e82e209b838657c426f0f8832e0044207058817266c40fb00482e211280122ba8afe2bd9f6628f8a8a03e826e00781c2041889a0348ab2236874a26fa20608140fb112820a7d98a3e75d833a1f98f161d2830e03e87ad0cec04a2368386126857909bc44a0048afe09b88da166859618e426f0048aea0129f662a2844a35b8206261826e1d089462a74207038830e03e881d069c44a004804e0258aea2bfa166050c92a2538da903ec58e3f498a1025caf62a2853a0ad81423b9820a01d83c60f281021cc404f112809601380f903dc38e37c9d61013c0120138afe2bd809603d8a7e11282b208188da1268482092a5260694207112801229f80f60138af602582b27d98206125824a2e4848e346420706982068448a1e993a4c9081c216123824659e857603787e1069cb927f09179046c32689e40ef8bc9f8d013c04e025844a03b82b211040ef025844a03b80fb14e82b232440ef1128012025804e335a5460f08c660ac80e203b404f0468cd60048af233480f632f8bfa29e932e0c081a61d28096112804e0ac80ef112a4626bb97e20818f59013c11a33580122bc8cd203d8cbe2fe8a7a4cb8302069874a0258a8a31f833a0f280fa0d985ca0138c0603b433b11280120468bfa2bb80f632f8a7a4cb83022a2841e04085ca0bfc53a12f41a78ac86b5046c01231f81a62b88afa046833a52141a702580f611282fe21781a62db8b9208589c25d642ff00482fe025844a0e4807a8218a1e0ac836d0e4cb062df85390dbc01229f9fc208583ce0bf844a1f8853a2df8b061f18cdd0bfc0960048a7e11282fe12f80722db9fc2821823a28789420db88a649582b50dbc21612b85f62ed9fb10bfc2fe52180122be8ae231f833b0f283c20afa2b222580e10c2d71e59983b25d942ff0048ae204641a721793a22e4411b1418cdd025c0122a28a7e29e844a28c80f204681a60ce80964cb8efe0c08a1288282b606e867a28288260218e068219fc201c821612f83822b8855617541bb2bba6324ae40970ce81a6025948a0bf88d5025c33a069811a03d80122ae844a31f83ce0f283c202181ba33499122bb82fe30d8096) (ReplayFast.packedGroup 6 0xcf435b3ea9dc50cfd2124e48d8e4068f9258492090cad8ae7af832a73342df0b7833e1c0983e0dc985d0cfddb60dc9d3d0b7ddc60dc9d490a6c05215c81a50a3c06a9788a7a0b942770cf9e79035c0d69404043129804295340d703583960e89921097c9fe1994237231915e0b38bc61d7404312992be2f18aee0e48c0e1f387be0108a923139a7687c404308e810212980420d641470b79da1047d6660df971d033cc06047886e4f640bf00080be00d80ce7c2814629080f20aa8a0e0aba01e29a852621f843a09740cf2908a12408a01e269892a14991fe0a3863218f40bf02f820e0aba01e14980ce993910502fc03629080c203c82aa10b80be98894d2260852644f8b564b9883902fd02200d8a4203c82aa10b9f0a28380c226085262e78b567759ebe0ec838e93e9d5204a82ae04b83c20f2864602f8b1100ac5ea4c98029009c02636b41b371683b27b2402b01490dd009c5fa009a61a12f802a56885ea04081b208d8246455829906cc026986802a5688b722df810201085ea17e84be21a8a7212b847209d875d009c02a00983d206c8ce9009c3d22df8cda0d7906a0b9807e12c855a00941b333181b10f4c3d200a865d0c8c7e63f085224a99aae4d4832265183ba73343d32df84f60b983d201f84b10f4cb7e21a8b720b9807e0f4802611c84090f4c13a41a436b00083d275683ba6594027078802a12c8aea009a0d60daa3060f585de2e643d704e81e10f4c38a23b40270788aea261813a3c68db2355802508bc22e5fe83d235e97f10f4c34227b43bf0ef9ec27af8c8a77543bf4949de23208c9e77943b72a28aa62ff80fd08cc10208c80526198f01094c25241a43932bb9f750e1c20e1f38a0e29a41e307888450dec3a267c436f76d83a2677436b2a08a922e543672fe8d650d6d63a41196065858396588411329f96a6043811215989ea17b9e290cfdd9e0ea99c10ced7527d8432f0e897990c3c3a60ee97850bfdce20e39d8d0b5d5a241a9f869868afe0b542f30b890ee0e9838e3269ce10b8c2e232893f90b8de5e3279d8d0b5cfda0b5949e28d90fd0b5c8ba0e9837275542bf738838a65c429310588f909dcbda411427357e96de23496bd09bce6e15c9fb5098c9e627389da271856e7ef424f3489459015c82a1f9805508bd7fa0cf86ad086c9be287976907cc2162879091078c1e267f83a667141e30ea83a279f41bb088860256087a216041a70409f624398051060cdfe3ba415f0049519054c1f2143413b004844d03fc2c60b395a1023d0e202383a60e59c41035cc2265c404f51e94f221c94c500cca1e8494013112804e00a8af600480320358c0e2f18151035c02a013809f259a62215e8b1500cc04e00a8cd6946a622148402b02783c201380d603ca64e00a80fe00c8083284940900cc49a916402b013809e03580f299380320f083ca7d9844a004802a2bf8aea093808103fc09e0f083c604e84fa14b80d69a5844a6d180fd04ec0d69a5809e01383c6124848e6d1813a112862104ec09e01380d603ca64e284825a084836a29f9f6623f83c60b5844a04e822e4a9413b3a79ab2049946e47440d702783c20f1804e112813a03582b205781a613e848e06041a712681832b19d22092415f118901e8468143126a11104ec09e0f183ce01382c6112802a04e82b2050815e59a8539057cb520ad8a6d050c09e0f3862d04ec04e0048aea29f802a02783c20f283ce7d9844a050a37618282b67f0836a525815d035c1ee1e540337d9a61600c409f0138182012844a250809e04ea696035873e03c8a1280b80e20488d9a3d682fa051dbfa4a741237e1807626a40d704e8122060804e0b180d601d95f104ec182112813a05181420ad9e1504ec04e0048aea2bf802a7d991b236980e204e4147051804e0048aea2bf81827d9844a069a02e00c853a0ad90424409861069c182112873d051c18205195f1060c44a0278621054d4a218841470909cd1027d4a20278029035c20a3c8409f1819fa9013c0d611281460ac8806054844a03581460ac804e06083c639b809e085a40a1f8409f0138152060809e0f08cd211280d605182b21e187d66e09b925f88f3a6bf409f39b83c60b38cd68aca1aa1f687d60278216086418311280d605182b2571415311280d605182b26dc804e004802a315a03218b95863348cd62fe8af23bf88321d288563f44147013844a051801200a81422a28c5618b861a8dd82b619e8b5a4de414708281ee1e5948628f81ee183844a03587964d28146013a29e090823a6c583e60f593769a58cd2335818214b8151060ccd212f893e13e8aee0bc9f92161415314485f216f91de01e812e1d2881e054983e623837e60041533f49102163a0765828fe1051c04e9a58aa62ab92fe8cea42a24c948637b9fb5047d3d221893c903fc0f2290901203c8a420be90b5035c14601380f24cba1aa28482a6112a02e0358cd6223a5b203f89f20de8bce28083b20df983903fc0d63368cd603c804e)) (q (ReplayFast.packedGroup 6 0x2d9ec60938d91043c2aa0ef842e31e92e621e888103bc1220a88115022c10e0d3802a08581220a880ee086808a195849a120825a58b857698880767e1a61a8218ce238083f20388002045832a37c902902dcfe6179408b0d3802a086810e0d780b6004808902dc5ce40783620bd408b086834e00a810e0d782e62bd812203b9f6659b808a02d808a0d3802a992810e0d782e62bd81220a88116484a0860b540b73de9f66502959a04691fe482921294f886296094b9022c21a0d3802a043835e0b98aea2bd8a7a14f8c7e02280b61d68efe009842a09540b797883020b6932e566842a07f408b086834e00aa64a043835e0b98af604880ee7d982160a882c632c808a046842a02d411b085823a387967902dcaea29ea5e20b682ea7d9966e12c845202d91e606d9556138946102dca7a0c080b62ba8af62a09f660b58a160fc811a06694ba225867609c898a162408b0d3802a7d9812204380ee08582c632c821a0d782e62ba8af62a08a7a59b82a21d6a542038841a225869e305823a022827610a9aa652e9d7109dc42a1be811a147922a470871648c411b37c9d81022c34e043821a0d782e62bd8aea1d680d20228aba7d9966e31f836610a86fa37c9dd209d811a760436710a9aa66059455086c34e08640ef00a824208f802603b864e12c410f0d3802a0858afe12484a67e182e6043803208381e107fc1fe1e2435f01d807e00984b10d6c65230940f703d83290d3c2ae048422b41a96a61974123048822a2c5955908ac12208a84da050422b0d3802a048822a6dc434f048a269050c6620f18669048df8629f81229939fc227f8a1e05086610c8c322410412388b838a198812208643230d38ee60d6835d048e22e0e286620c889420129f862bf807698882c602f8366185824617481210e2df862bf807698882c6192849a120857600a80be18583677c280e2179435b36084c908ad9060ee838a6e7822a6c6432300d85da00a42ef0ef82a909ddcca72c83a67234257566878a0bb82760ee825509dcabe0d69c7e09d845a3608ece3df88110bbca1675a9da61319239095d98265e8df265b4027120821a198802a124802612382161b29fca0968a1e083a0c2095933e0ee9ac67b39e9a2348c69095de867969abe20f870d08ae3b68fd421b174802907fc3520ea402712081fe1208492009802a1188dae2ba82e6001a5f67d9848e170a616085825a092803226f8652083a4ca0f283ce5da8fc20c891fd009cdae334802507fe3b200a410f092865203b409f0e79e7d00ac10e00a8af60868002083a6222b1809e194822a4ff8a1e7e781fe16591c5086c02a043820e988896636287b2309411748281fe46f410f045810e4af411700a8e6e953810f00a820e28781162f18e6e1ec83c2004810e52582561959f760e4a07e08b991230d9211045d33a00a820e045a5461f587be1f395c6194865608e9fba01481a61d9836612d41a71f387d64ce823a7ee916500ac1a6521821a00aa61a0f4823a090865619481a63b983d61248dae7d986120bb80f600042ef79f82ee7569e8e7b39ac67a6854623494a50f5c21a00a83d208e865613c43d344181a700a821a7f08a7e7e188067f08a7e0f19f860f08942195823a06984aa24d893214284fd00ad48e0869f627f0a61e2f580290eac30e615421b078836a0f383ca7d884f67d98012015821a0e5d41a67a438f287868d086c21a37243830e0838e4a699b10e3c3ba11e438379f9dbe0e899e50dfc7ca0da435f0e39d610d6d98a0ea9d650d0c3a654e4307768a312671421f19595c5063c772919411f19495c5045c11e5aa41070848115036e4860b2846608740cf00495a102ae54e4af8e6e085814602aa3ca5b98042083a2b2821830601e80720638aee5a684ba15685720338cba106880e0cf805262e8a2e4ed40cf95392be821807a036874a16980ce0be8105063d2be2f1804230341474af8bc60108549036c35a79a40ab4af8bc6010854a4af83ee0fca54e0108cee8ac818e051804295392be0fc8cee8ac83ee31f8be202a9db68de9bfe77980da6178ada0179b4e2c3835d036d2be0fca54e5b98c7e2f89db68de96e26ff9de62b6805e0368b0e61783420d7c70692940ab0e5980205b9a21010c04295392be39b87da1f387be2fe8bf695392be0b396e60cf856602a8263313955e1e393e9024c26209b404395392be39b87be1f680421f387d62fe8bf604b933a08592be0b3a54e04080f21e18cb22f98382313878e024837e0d79e6a70b988e7969e821a59cb50dfddb66179bfe7719c921a59de50d7c39670d9c4618a87790cfcc325c740930b380920fd818502ac2162f940438ed85124af820e2fda54e097a3ca7fb93464a282ce04087da1f387be1f58bfa03c933a08e821632c8be6313955e1e38cee10680e20c182a202a80428ba898a12e8b2211484de55f4043085966e40b852a144820e2fe8aa237880f22708d1212780424f7a54e8768e621f380e2239878e0c18956) (ReplayFast.packedGroup 6 0x87ddae1c19db9084e3f630942072b68e89042d87a0819a5d02cc74e02f40af22580bd002c24a00280669509499002c00a092849a168400b00292f60fd9b01002c24a002906a259a455002c24a07192f6076810a00e865a002848e168400b596800631792f602b801e00682120768d1a13e905a40f821e08b8dce08c8d5a02c89860908b5222b8009084e2ae0858212092919a29889660b9a00a41a42571d28f3202f42531c180bd093c1c60188249044c6d602f410f25f80bd033e6aa02f4087021811204380cd002c00a1eb404f002804d090c00a1de423300282b508bc00a2e4422b0029011087c00a974421b00293b904ec00a04e420f00282b107fc00a4eb41f7002926d074c00a4ec41cb002942506dc00a53b41b30029271069c00a4be419b0029269050c00a49f41230029275047c00a4a0411b0029241045c00a4724113004a3f22ba810e00480860e6410f223810e2b780f23038c3e24890a1043c0128fc40fb7d9801200940f700289b503bc74a02fd17602f40e31669b25032c2fa00540bf002926502dc4067a240971648001022db3a44d9a8d015c06201a8d1d012dc622bb85629314043287825900dc00a47d40330858a9500ac00a14e402702a809d002c02600a800a010402b00d802a8aa800a201803600a821600c800a0838bc67dd87868c7a07e0978af281283ce0f080c900dc03228484d600d820e0e18b0100dc00a13d80be0124033002802608792bd009c00a00d9486022802a8ed8096198802608e800a022805600c8b9e4c38b3a7f386a28214033002808a00aa3b2009809619883c27f282ce01580328ac85021b380b648440970028036022802a8ec8652201408b00d800a52182ae050404b03e9801009c02600dc00a03b808a28c820e03c8a0e025803629082aa95180f27c2a05281680e22f183920f383c20128c361a9822e50391025a793f1025c65e09ea4560449f75022c02a02285d2198408b03b8056002808a00a82160838a1e096810e95186522f19f8e379809688484ad025cbfa87c84ad022c02a8ed802a022855a1978bc603b800a81fa21230d842201580ee00283c248480967f983ae3069bc60c99c4d022c08a03bc00a03b95c603d802a002933a015820e1f6823a12fa5ba2bb88be085a3b669140f70ab838503bc20e0029346198823a03b8a3253484aa246809103bc00a04380122f182ce083a07e03d80ed043c65e4af934695340430ab802a085865619392be953833e5b9823a473809e083804209ba21212e409f551810e0279c2d043c3429a440cb6e29b926bf9b826e89aee0c4805e03240f700a80f600a800a15a811e4af403300a85d200a80ee00c80f7002866208e89d6069950a52140ef00a81ca174802a0028216198823a00c91ce459802a085800a19785820f383c21988a1e06695620c298667ec80ee1d2a1aa02987421fc842200a819a1e1805600281162b381b20438c1a7159c4632180f5043c3b222c9ebe78b899e7a640ef00280e21408115022c00a951405700aa3b200c802a00285d208591ce015804a13d4057022803200a85d21988216473800a800805608e83c212f8f9e30780ee7f2811503bc0e2140408b00a80321748662085808a15f91ce002805608e83c20f39fca09084624cb889a07d804a154830a81784be3e78d5e48786e23678b3d022c03200a85d21988216002805608e9509015d1ce521804b6448c0100ce3b600a402713d800b002801200c80261f2834e015400b0128aea0b980320098536197800a22da61a078404b00c8026012808a03ba3ba043a51600288b503be3f614d8dae2bf84920b98caa0e3408b00c808a0098536012820e04380ee1d683ea197410f14d825236b822a2bf943903bc20e022804a00c802614d9f660b180ee290898236b8dba2bf8f522f480360bb40ef4ca86e60e0408b009853638fa611012c7ca0094033048804a0838af625982e60ab80320858029012c37e009c1220ab808a048804a00980ee015e3f6009802a0489f6607886520f283ce846975201587ee5da839503bc02a0d6857502dcd9646f404b0129f862bf802a02da61a01da622484819a0c880ee82140f74549235012df862a09f662bf966e00a812208e81d229ea61a01da6220128efe821932e000830203d404b022802a02d8122090819a7e18afe08e84b22a09f6659b81d2085a61a988811a06d82aa10b92e20c8925e2d585f6514943e0c8807601289420f39036043419b1769f0e7ea83ce197411b04882a202d808a479811a10a804a5b8411b7e18afe08e84b2090802a0858a7e986a6220c889fe17d865e0f389ae2508232005810f4e08b5678c922e7af40b77e18a7e29ea61a01da62200a808a0489f66195864e1208216846857e15d9752378a0861f780b621e8c7a0ef801502dc02a048864e1209752988a11a7d9807615da0861f7882a0a8808a085857e378a61a7e18a7a29f86562bf852a12688f203b810e41b8f8a3e881b63de85120388ba2))) (q (q (ReplayFast.packedGroup 6 0x2c7c204e800202b8bfa33380aa0aca6120ab4003000813a1f3800a02b80f1002d0fa00240f3005843a2fa9de1002c7ce002813a027400b085812e04a813a1f380fe1ed80f228f817a180800a06094b209f88ca0a681bd03cc1a298687ce04e9f8629e8a7e06781be04b812a04e87ce03f87b60ff83f206181920708c7a03c820d070c87e08341bf1f3813a52341a3986813a1f181a202b8b4e003843200d41a3005843a04e9b3d000c28e000419328e8de2014418f81fa1ea03b407f000821e0dc807d035c0d68fd82bd05ec602088840e1cc416b33ca51a00941671f99f6606f40830208119058c2fe005403b33b8039042caf222f86be042414b429836e096410b22fa44e43a41070c9801501fc07e03b403300c8119036c2e6005407f0b582b500ecca6005401308281060a5823e00e82ce07081ea07b81a224d8a3e1bd9362172400b036811a00e82ce070894e252893624a800a01f8011002c0da046803a0b381c2253894a24d892a00280130d88739002c03a0b381062d6806605e801200281c225283ce8bd826d004c10600e82ce2d6800a07081ea00441070568009036c00a056853e036803a0b38b5a0418d1e1238071041c03a0f3800a070894a00e82ce07a9f1e1724013042801205e40db00e82ce2d6800a07081ea252815a036810605e810b019a2420c98755041c1c2252800a00e815a03682ce2d6a3f695340db0f39f1e1ec40730c18166150826100ec00a07081ea0898b5a05285c9002c00a004810601c8bb222a843600e81c207a820a6ef82660368296042816a3f2823e151811a8ce82ea0719f2a08b40db0a09b8901cc03a08e8b5a0b48395002c03a04181c224d820a28f800a08e80722d682460368aa62aba33a81784120ed8c5637b400b00ea45641a8af604181c224d820a28f800a08f9f9900ec1c207a803a0b383462d6810607081ea063801205840b307980b1058c43622a99ea69e81626ef98a1063c27230281e1041c1c207a81ee068893628f821a0b481920a085ca06386f604142ab0d88119086c1c207a8226000821a17283620a3c596046426360399d1059da4a75b8166663421b098839107fc2c626c9489070deda4d281c6070821a07081c67b6823a4d281fe4d283ca0a3934a52289b2477428f0b191dd02fc3020c980bd099c43622a98a1098c2620cc42270b482ce8ce811a1538226098c5461509cf9089c2d20b3a33a0468332153421b00481ff09991dd079cfea0aa885a29d41bf111965619f8b8d021c086005416b05a82e106ac86e0aa419f0ef8ce2005408b24a894a0cb405b33c801500ac1fe03c8219003d07600a800e986800900ac00e4378bc6051a07d003c42a6cc800e6279af20c49ad294683160039b326bc83126b4849e6ce9b2637c9b35003c31600384820d2831e003831601680ba0a39f662d380b20bb8029016c53e6a39b1e06784c20b08eca7d9849e3939b2e022805a06f400f0c782ca6c983160c680a200384e613a9b1e0e58336150811a0d885a20188226079803d003c0a2585961a9788a92098835211f800e06a8b3695e80290d4d616586907615b857216890de7ed882d098e5e20d2838e0e285a24378262814434b6c79b26046907615083ea6ca431f0c5849a0c680a26ef43170c5831e6cc9b220d4839a5f4431f41c834a98880090c5c39e0c59b520c79af50e7db324dc9b210e6c79241c434b0e783a66d5834a6e341fb07e83990e7db4a0d29b650e6cce600543974d0839315d81190e3c3ea41d43376dd9ade0cd9b290e2c5760f085a243787ce8ac43870c080150dfd0fa0df8112019806243a89510dfd0fa044a542034881a2748e51033ca120b980cd096ca1a073825905cc10e05c8a5d0d0c76a0d0437b03c80150d6c0160c08359046d176046436f082820d0d9c70602c435f00480150d6c326044832d0d3e69600540bf0bb811202f434304488190bccbe20bc418f287818d041c12a041433f0889ac102fc75202f432f1d080bd0cac74602f432722280bd0c8c69a02f430f1c880bd0c2c71a02f43032e280bd0bfcb7602f42fb2e080bd0bdc6de02f42ef26180bd0aac2aa62842eb27789e23818581079c1e611d42e722780bd05cc89202f416b05c979205a97b505cc17205f98d10b8da6e672816262442df0b89e7d0afcc120af83a20dc995903ac43a3d8404f985892e03a96aa230881a02f82de10c837201397010b7c9da27596ba5b086fe10042db0b780010b5d8321bf870a60b42b77509d3a1c09835087c74a02f82b60b5821e61342d71bf870a61242b71d282b602f42af000836e1c182ad0adddba614870276c42b3775837a79c42af61783a25e842a30a880010aadea61c19e910a8c3aa0c3832d094d9d65e599e21d2825109ec2fe59242773b0968109cc02667681e109bcc0a13d425f004900d092c7ce95d424397c8aa908dd5a22ef8bc22a38a7e08d936e27a41af082810204b8dfe18081ba3ba8b5a15c81ad08cc0fa5d0422f1728ab1) (ReplayFast.packedGroup 6 0x3e68e66065818a10c8126066403700c803e41b8f82813a1e500cc00e010811e08880020138042047803e06688620168d1259b9f6a1a0803200d405b0008042050803e9728199013c00200f804206689f6218814225a8a4a3e1a57e06c4043010803e33f800247f4043000800e01092b6088800200f92b22d29611010ccfe00fc02a45d812100dc926084403325b944100bc02e167829900bc0020d78016009807695d81320aa948d003c02a083802e0d7800d00bc02a083835e10c80e1003c00e00d402b0008a420a98a1200aa20a00b822a03290b6033884279a8592085402f0008a1200aa20a0a9808629091d642f92a100ac2a60218a4200f80ca00a803247592ca18c802e4b14033000802a02192a100ac0020a9802a474802a00f80da0a980424798f46476897259d81ce98b98ea00c404300a82a600f80ca00b91e900ac0da1b1803e032882a290813e00a8e6a18c8f4e3a18e6639fa452115804200b9215010d2f2071923900ac00200f80ca03680424ad802a0d39225010c00200f80ca00b92b500fc002066808607d82a6036803e8d6811500fcf423cb814d00cc096020402b00086c619085ae07787124ac4017000827230940130bb8359002d0fa03482f60cb400304e8002004800a016801203e800a0008016087a51a0048025005c01200582c6009401710c8a1e00480fa0de800a000801603b825601f83a216580ae086802a00c886e21081b500cc00200281ae094402b00480fa28780020028016095859602b821a03b843210a8786074802a069884200c40170008012002801500cc26a6e24013000843a00c801221c8bea76f4013000803200f80127d9808d004c00a00c801200f8c9a7d982b9004c042000800a00c81fa00481020b0803e01e80ae0ff83420fe83f21ee87d203f82de10e96d676f96d27229da60ba89ea2139d6a0c084d2054859a072404300c803e7d995a100fc002002803210e803e0bc9de100fc032000843a002821e89780de07e80fe00481020ff82c20fe811a01082ae00f4043000800a08780a6043820e7759de23269b8900cc01210e800a00082961f587be087803207980420298156013832e2498ca60848179013c00210e800a00487d60878042028809a00c822621c80ea6fc9dae690898e720805e081a5ad010c012000843a00287d6087806200c81020ad803e89080322f1801207987d60a5800a00080420cb892632982120ff834204a4043004800a00088ca00c81e62f1829624e811202482b204a803900cd2be004800210e800a1f5821e01887be1f682b60b3820203d804e09094cd004c43a002800200480d600ca4560a482022bd8c8e65fa61205f985900cc0022878012035887200282e22f18af205a823e5cc97423bc808a0199416070803200780a6099810e083403328781da08b40130028002059400b04e80120028a1e000843a00c8d0205c403310e80027689dc621d82fd004c00a0d7800200480f207881820af948d004c35e00080fa051973208ea622309400b004800a00c8a1e0de8026010a6220838259010c0262ba80fa000948e1f780f20d580aa0fe8339004c0320d7400b058800a00c80020d780fa03c802698582da988812e000817608c83f60b58012010416300c80020648b1e06180fe058880206f416300c81920588aea0094163064818607c400b00c82fa05881fe0d7800a46181be063826d07fc2fa058819206180fe06f81f303f8262063c0aa0b54033063803207c813a0c1a61a02741f300c830621c80021f9832295a813a10e80020a8817605f83fe65e8c8665f403300c81fe0da8ade09f829604e837642181f100cc03204ea61a568403304e8ade0ad829606f82461ef87da1f5887200080ae00c82ca08d90d203d82e6985892e0ca418f000843a04e96c65b0818e266827a0b18aea09f829607c418f04e80020c1818e0e043072b782e1063c00204ea61a023410f043832d05ecc7e4a4416b31f818d035cc7e035411b05e8119005c16a005430331f8b2d013cc7e01340bf02f801507fcc7e07f402b00a80150bec2fa005423308c8015033c0ce00542ff14f93fd097c25e00541f307c81190bae186046427309c801506bc1ae04640fb03e8015009c02600542e71578119051c14600542e331f9f7506ec1ba04642d70cf8119057c15e005404701180150b4df8e04642a70a98015080cc7e08042cf31f9fa10b2d3a204642c314f9ef90afc53e7f042b731f89b10acd0b204642af56081190a6d1ce046429731fa0510a3ce82005427f31f9cf509bc11a4228015099d06204642635418015096e0ce046424731fa07d08fcc7e1d8423b14f87b1089cc7e8fd42238dd8015086c01632c8119085c0168f28119084e00604641e714f8e6d071c5fe04641c314f9f6106fcaa204641a33358015064ccc6005418732d8015060cc42005412f088811904acc7e31e40f333a801502bc21604640ab11c8119002c602046400304e8002078800a04e8002084a54d)) (q (ReplayFast.packedGroup 4 0xd99755005c1a21af8015006c0020828a3e22f8a1a7e480c5002c0023bf800a004c1a2005400b000813a00e8bba95d8025001c03200f804e43e82ee0e18006034806e01a8012010800a006832e0078d5236e852e0d780ba26391ed007c03e01390fa00180d201b801201088ea0308386006808a00d401b002804e00180d2018806643aa2f209390fa0e182ee0038a3e0c389520a182820d78dba36a848a01c82d1002c03e013800603488ea43e806e0048042030894e3518035001c00223a804e43e82ee00c803e0038a3e001801e00881ea026934a167800a0418d6e0df8c163518e1a4158f923fb85c5002c00200381ea013809a4d2859e23a803200f80422948f82813800a351a1e5002c00200f804201380a600381ea00188ea43e83860bb8a3e254801a00297024428fce34d9111006c00200381ea01390fa0bb80a628f895202688ea028838635f9142017835e00696e209d973a57b96825d591fe481868a486401b000801a001849a04c90e9017c04e43e82ee0e18db9013d176000803e0668fee3e18f2e01380be016c14e07d404f000803e0668fee3e18f2e21888ea06c86861ea4043000886221292a100dc00200f800e0828036167829e04d8a52) (ReplayFast.packedGroup 3 0x3835e01180426289e6a02d9dc605b828a69e400b002801298b9f6a34c835e03f815d005c00200a80063de8efa00f4013000800600c802a3de803e4cd800a003820a0d7825e06780423058a4a3e0a04e004801600680b2252829e0ff948d006c002830809d005c00e00c80060d7819e3058012015801607ba44a3838dc237581b9005c35e082829e0a3948d004c59e075400b000800600f800e0828a3e0028012005810a2bc804a3039f6a2f1a0c21afa545005c1aa03b4013000800a003801a005801e0688a3e004802601d824a16d81322ef877e0149009007c92e55f973a))))) (q (q (ReplayFast.packedGroup 2 0x4c03e27e800600c800e08296fa00b8a45001c002001803e0508cfe4ac400b004800a2d08032001802a3de80163e28fa245d81b20508d228e84013000800a2d0800600c803e003820a00a8a1a805814a98b9f6a5a1a4b2344a556039872a0c2801227e8142939896a352923d004c03e) (ReplayFast.packedGroup 1 0x7784003000946a001400f10e8005002cbea001c002002892a003820a00c8006352803e2558012066886252b859e0a7a4d63e18f2e0568059)) (ReplayFast.packedGroup 0 0x800e002813a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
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
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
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
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z736:=zu 14 0 [12,10,30] (by decide)
  have Z741:=zu 14 0 [10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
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
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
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
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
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
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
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
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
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
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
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
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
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
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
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
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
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
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  intro h8 h12 h16 h22 h62 h64 h76 h78 h84 h87 h90 h94 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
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
  have good : Claims4 f s29541 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 57 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1191 87),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u128 128),Z2018,Z2018⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1409,(zp true [31,47,62] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,27,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (R (R (zp true [11,19,38] [] 0 0 (by decide)) u12 12) u76 76) u84 84),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u87 Z1612 87),(zp false [9,53] [40] 1 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1850,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1850,Z1850⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 62 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u8 Z1220 8),(zp true [26,38,41] [] 0 0 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2056 8),(zp false [3,23,27] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2817 87),(zp false [17,39,53] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z326 u23 23),(zp true [28,37] [32] 0 1 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1467,(zp true [38,47,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,18,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z2993 u126 126),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u78 Z712 78),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(zp false [17,20] [46] 0 1 (by decide)),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2435,(zp false [6,23,39] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3322,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z1005,(zp true [14,28,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1884,(zp false [39,57] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2628,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [11,28] [16] 1 0 (by decide)) u12 12) u76 76),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u90 Z1335 90),(zp true [28,35,62] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2078,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2078,Z2078⟩,⟨Z2841,(zp false [18,23,39] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z369 8),(zp true [35,59] [32] 0 1 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1516 u94 94),(R (R (zp false [3,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk107.2.1.2.2.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3067,(zp false [23,27,57] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z755,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u12 12) u76 76),Z755,Z755⟩,⟨Z1731,(R (R (zp false [18,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1731,Z1731⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,51,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3465,(R (R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u22 Z1101 22),(zp true [14,55,59] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1939,(zp false [3,5,17] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2666,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2666,Z2666⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [11,47] [32] 0 1 (by decide)) u12 12) u76 76),Z141,Z141⟩,⟨Z1360,(zp true [31,35,37] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,6,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2872,(R (R (zp false [18,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (zp true [11,14,26] [] 0 0 (by decide)) u12 12) u76 76),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1588,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1588,Z1588⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3105,(zp false [23,39,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u12 12) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1784,(zp false [23,39] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3557,(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3557,Z3557⟩⟩,⟨⟨(R u87 Z1175 87),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1981,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1981,Z1981⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 54 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 59 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u87 Z1196 87),(zp true [26,28,31] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2032,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1413,(zp true [35,37,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,17,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2946,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R (zp true [11,19,59] [] 0 0 (by decide)) u12 12) u76 76) u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1616 87),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3234 u64 64),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z993,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨Z1859,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1859,Z1859⟩,⟨bk49.2.1.2.1.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 62 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1254,(zp true [26,41,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2060,(zp false [3,23,51] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2821,(zp false [17,53,54] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),(zp true [31,35] [32] 0 1 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1489,(zp true [47,55,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u107 Z2241 107),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R (zp true [11,28,41] [] 0 0 (by decide)) u12 12) u76 76),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1659,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),(zp false [6,27,53] [] 0 0 (by decide)),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3327,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨Z1009,(zp true [14,31,62] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1888,(zp false [51,57] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2645,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z2645,Z2645⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [11,31] [32] 0 1 (by decide)) u12 12) u76 76),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u90 Z1342 90),(zp true [28,38,47] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2086,(zp false [3,30,39] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2847,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(zp true [37,59] [32] 0 1 (by decide)),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u62 Z1523 62),(zp false [5,17] [46] 0 1 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk45.2.1.1.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3077 u64 64),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z773,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u12 12) u76 76),Z773,Z773⟩,⟨Z1755,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1755,Z1755⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3496,(R (R (zp false [33,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R u22 Z1105 22),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1955,(zp false [3,5,30] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2676 u84 84),(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (zp true [11,55] [32] 0 1 (by decide)) u12 12) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1371,(zp true [31,35,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2175,(zp false [5,6,30] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2879,(R (R (zp false [18,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z512,(R (R (zp true [11,14,37] [] 0 0 (by decide)) u12 12) u76 76),Z512,Z512⟩,⟨(R u87 Z1600 87),(zp false [6,20] [46] 0 1 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [23,51,57] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u12 12) u76 76),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1807,(zp false [23,53] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3572,(R (R (zp false [54,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R u87 Z1179 87),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1987,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1987,Z1987⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 54 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1201,(zp true [26,28,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2047,(zp false [3,20,23] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2795,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z260 8),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1431,(zp true [35,47,55] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,17,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u62 Z2958 62),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1625,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3252,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z997,(zp true [14,26,35] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1870,(R (R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94) u128 128),Z1870,Z1870⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [11,14] [32] 0 1 (by decide)) u12 12) u76 76),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u90 Z1281 90),(zp true [26,47,59] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2064 8),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2828 87),(zp false [18,20,23] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z354 8),(zp true [31,55] [32] 0 1 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1505,(zp false [3,18] [46] 0 1 (by decide)),Z1505,Z1505⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,20,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z724,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u12 12) u76 76),Z724,Z724⟩,⟨(R (R Z1674 u94 94) u128 128),(zp false [17,53] [46] 0 1 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2483,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2483,Z2483⟩,⟨Z3393,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u87 Z1082 87),(zp true [14,35,55] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨bk45.1.2.1.1.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2649,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),Z2649,Z2649⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [11,37] [16] 1 0 (by decide)) u12 12) u76 76),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u90 Z1349 90),(zp true [28,41,55] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2097 u72 72),(R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2856,(zp false [18,27,53] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [41,59] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1573,(zp false [5,23] [46] 0 1 (by decide)),Z1573,Z1573⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,27,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3093,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z806 78),(R (R (zp true [11,37,38] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1772,(zp false [20,53] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3503,(zp false [39,51,54] [] 0 0 (by decide)),Z3503,Z3503⟩⟩,⟨⟨(R u22 Z1109 22),(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1964,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),Z1964,Z1964⟩,⟨(R Z2680 u84 84),(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (zp true [11,59] [32] 0 1 (by decide)) u12 12) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1386,(zp true [31,37,47] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨Z2202,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,⟨(R Z2888 u128 128),(zp false [20,23,39] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u12 12) u76 76),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1604,(zp false [6,53] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk109.1.2.1.1.2,(zp false [5,39,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk109.2.2.2.2.1,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z929 90),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u12 12) u76 76),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u128 128),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨(R u87 Z1183 87),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1991,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z1991,Z1991⟩,⟨Z2734,(zp false [17,20,53] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 55 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 61 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u22 (R u8 Z1215 8) 22),(zp true [26,35,37] [] 0 0 (by decide)),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2051,(zp false [3,20,39] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2810 u23 23),(zp false [17,30,53] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(zp true [26,47] [32] 0 1 (by decide)),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1446,(zp true [37,38,55] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u90 Z2982 90),(R (R (zp false [20,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z699 78),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1636,(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u128 128),Z1636,Z1636⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,20,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R Z3262 u128 128),(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1001,(zp true [14,26,55] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1879,(R (R (zp false [30,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [11,26] [16] 1 0 (by decide)) u12 12) u76 76),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u90 Z1287 90),(zp true [28,31,38] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2068 8),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2832 87),(R (R (zp false [18,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z360 8),(zp true [35,37] [32] 0 1 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1510,(zp false [3,51] [46] 0 1 (by decide)),Z1510,Z1510⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,23,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [11,31,41] [] 0 0 (by decide)) u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3460,(R (R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u22 Z1097 22),(zp true [14,38,62] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [57,63] [40] 1 0 (by decide)) u64 64) u128 128),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2659,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94) u128 128),Z2659,Z2659⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zp true [11,38] [32] 0 0 (by decide)) u12 12) u76 76),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [28,47,62] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2101 u72 72),(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2866 u64 64),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z459,(zp true [47,62] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1579,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1579,Z1579⟩,⟨(R u45 Z2312 45),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3101 u128 128),(zp false [23,33,51] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1779,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1779,Z1779⟩,⟨bk113.1.1.1.1.1,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3521,(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨(R u22 Z1113 22),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1969,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1969,Z1969⟩,⟨bk49.2.2.1.2.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [11,62] [32] 0 1 (by decide)) u12 12) u76 76),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1393,(zp true [31,38,55] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2206,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,⟨(R Z2892 u128 128),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [11,19,28] [] 0 0 (by decide)) u12 12) u76 76) u84 84),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1608,(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1608,Z1608⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u62 Z3176 62),(R (R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z962 u23 23),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u12 12) u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1837,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1837,Z1837⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 31 1 (by decide))⟩,⟨⟨(R u87 Z1187 87),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1995,(zp false [3,17,27] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R u62 (R u22 Z2754 22) 62),(zp false [17,23,39] [] 0 0 (by decide)),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,(zb 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u87 Z1192 87),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,(zp false [3,18,20] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2783 u86 86),(zp false [17,27,39] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1410,(zp true [35,37,38] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk43.1.2.2.1.1,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,27,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [11,19,41] [] 0 0 (by decide)) u12 12) u76 76) u84 84),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u87 Z1613 87),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z990,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z990,Z990⟩,⟨Z1853,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨Z2574,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z2574,Z2574⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 6 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u8 Z1221 8),(zp true [26,38,47] [] 0 0 (by decide)),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2057,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2057,Z2057⟩,⟨Z2818,(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z340 87),(zp true [28,55] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1468,(zp true [38,47,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2999,(zp false [20,39,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z715 78),(R (R (zp true [11,28,35] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(zp false [17,23] [40] 1 0 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3324,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1006,(zp true [14,28,47] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1885,(R (R (zp false [39,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1885,Z1885⟩,⟨Z2633,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2633,Z2633⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [11,28] [32] 0 0 (by decide)) u12 12) u76 76),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u90 Z1336 90),(zp true [28,37,47] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2080,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,⟨Z2843,(zp false [18,23,51] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z372 8),(zp true [37,41] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1517 u94 94),(zp false [5,6] [46] 0 1 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3073 u64 64),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z756,(R (R (zp true [11,35,37] [] 0 0 (by decide)) u12 12) u76 76),Z756,Z756⟩,⟨Z1742,(R (R (zp false [18,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1742,Z1742⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3467,(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u22 Z1102 22),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1943,(zp false [3,5,23] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2668,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R (zp true [11,55] [16] 0 0 (by decide)) u12 12) u76 76),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1361,(zp true [31,35,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,6,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2873,(zp false [18,51,53] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u12 12) u76 76),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1591,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1591,Z1591⟩,⟨bk109.1.2.2.1.2,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,38,59] [] 0 0 (by decide)) u12 12) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,39] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3559,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3559,Z3559⟩⟩,⟨⟨(R u87 Z1176 87),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1982,(R (R (zp false [3,9,63] [] 0 0 (by decide)) u64 64) u128 128),Z1982,Z1982⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [17,18,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 54 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 8 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u87 Z1197 87),(zp true [26,28,38] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2043,(zp false [3,18,51] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2787,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z244,(zp true [14,62] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1418,(zp true [35,38,55] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R u43 Z2225 43),(zp false [5,17,27] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z2947 62),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (zp true [11,19,62] [] 0 0 (by decide)) u12 12) u76 76) u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1617,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1617,Z1617⟩,⟨bk109.2.1.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R Z3235 u64 64),(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z994,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z994,Z994⟩,⟨Z1862,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1862,Z1862⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 62 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1275 u26 26),(zp true [26,41,59] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2061,(zp false [3,23,53] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R u87 Z2822 87),(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z345 87),(zp true [31,37] [32] 0 1 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1491,(zp true [47,59,62] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨Z2242,(zp false [5,20,30] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u12 12) u76 76),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1668,(zp false [17,51] [40] 1 0 (by decide)),Z1668,Z1668⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3328,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1042,(zp true [14,35,37] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1889,(R (R (zp false [51,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1889,Z1889⟩,⟨Z2646,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z2646,Z2646⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [11,35] [16] 0 0 (by decide)) u12 12) u76 76),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u90 Z1343 90),(zp true [28,38,55] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2087,(zp false [3,30,53] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2850,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(zp true [37,62] [32] 0 1 (by decide)),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u62 (R u22 Z1528 22) 62),(zp false [5,18] [40] 1 0 (by decide)),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,27,33] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3078 u64 64),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z774,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u12 12) u76 76),Z774,Z774⟩,⟨Z1756,(zp false [20,39] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.1.2.1,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3498,(zp false [33,53,54] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨(R u22 Z1106 22),(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1956,(zp false [3,5,39] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R Z2677 u84 84),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (zp true [11,59] [16] 0 0 (by decide)) u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1377,(zp true [31,35,59] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨Z2176,(zp false [5,6,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2882,(zp false [20,23,27] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [11,14,38] [] 0 0 (by decide)) u12 12) u76 76),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1601,(zp false [6,27] [46] 0 1 (by decide)),Z1601,Z1601⟩,⟨bk109.1.2.2.1.1,(zp false [5,33,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z883,(R (R (zp true [11,41,59] [] 0 0 (by decide)) u12 12) u76 76),Z883,Z883⟩,⟨bk107.1.1.2.1.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨(R u87 Z1180 87),(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1988,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z1988,Z1988⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 61 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u22 Z1212 22),(zp true [26,31,38] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2048,(zp false [3,20,27] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2804,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R Z1434 u12 12) u26 26),(zp true [35,47,59] [] 0 0 (by decide)),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨bk107.2.1.1.1.1,(zp false [5,17,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u62 Z2963 62),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1626,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1626,Z1626⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R Z3258 u128 128),(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z998,(zp true [14,26,38] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1873,(R (R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94) u128 128),Z1873,Z1873⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 35 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (R (zp true [11,19] [16] 1 0 (by decide)) u12 12) u76 76) u84 84),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u90 Z1283 90),(zp true [26,47,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2065 8),(zp false [3,27,51] [] 0 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2829 87),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u8 Z356 8),(zp true [31,59] [32] 0 1 (by decide)),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1506,(zp false [3,20] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z736,(R (R (zp true [11,31,35] [] 0 0 (by decide)) u12 12) u76 76),Z736,Z736⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2484 u128 128),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3399,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u87 Z1083 87),(zp true [14,35,59] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨bk45.1.2.1.1.1,(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u128 128),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2650,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z2650,Z2650⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [11,37] [32] 0 1 (by decide)) u12 12) u76 76),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u90 Z1353 90),(zp true [28,41,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2098 u72 72),(zp false [3,51,53] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2859,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [41,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1575,(zp false [5,24] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3098,(zp false [23,30,53] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z807 78),(R (R (zp true [11,37,41] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1774,(zp false [20,54] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3505,(R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u22 Z1110 22),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1965,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨Z2681,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2681,Z2681⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (zp true [11,62] [16] 0 0 (by decide)) u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1388,(zp true [31,37,59] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2203,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,⟨Z2889,(zp false [20,23,51] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u12 12) u76 76),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1605,(zp false [6,53] [46] 0 1 (by decide)),Z1605,Z1605⟩,⟨bk109.2.1.2.1.1,(zp false [5,39,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u12 12) u76 76),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u128 128),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 30 2 (by decide))⟩,⟨⟨(R u87 Z1184 87),(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1992,(zp false [3,17,18] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨(R u62 Z2748 62),(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(zb 55 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 61 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u22 Z1216 22),(zp true [26,35,55] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2053 8),(zp false [3,20,51] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2813 u23 23),(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z300,(zp true [26,55] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u90 Z1452 90),(zp true [37,47,55] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk107.1.2.2.1.1,(zp false [5,18,20] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u90 Z2987 90),(zp false [20,33,39] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 Z702 78),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1647 u64 64),(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u128 128),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,20,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3263,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1002,(zp true [14,26,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1881,(zp false [33,53] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [11,26] [32] 0 0 (by decide)) u12 12) u76 76),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1292,(zp true [28,31,47] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R u8 Z2069 8),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2833 87),(zp false [18,23,24] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z363 8),(zp true [35,41] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1513 u94 94),(zp false [3,53] [40] 1 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,27,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u49 Z2505 49),(zp false [6,39,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u22 Z1098 22),(zp true [14,41,62] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [57,63] [46] 0 1 (by decide)) u64 64) u128 128),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2660,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z2660,Z2660⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (zp true [11,38] [32] 0 1 (by decide)) u12 12) u76 76),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u90 Z1357 90),(zp true [28,55,59] [] 0 0 (by decide)),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [3,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2867,(R (R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(zp true [55,59] [32] 0 1 (by decide)),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1582,(zp false [5,53] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3102,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1780,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1780,Z1780⟩,⟨(R u113 Z2521 113),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3522,(zp false [51,53,54] [] 0 0 (by decide)),Z3522,Z3522⟩⟩,⟨⟨(R u22 Z1114 22),(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1973,(zp false [3,6,30] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1395,(zp true [31,38,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2893,(zp false [20,24,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R (zp true [11,19,31] [] 0 0 (by decide)) u12 12) u76 76) u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u87 Z1609 87),(zp false [9,23] [40] 1 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk45.2.2.1.1.1,(zp false [5,53,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R (R u62 Z3179 62) u64 64),(zp false [24,30,53] [] 0 0 (by decide)),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u87 Z979 87),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1838,(zp false [27,53] [40] 1 0 (by decide)),Z1838,Z1838⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 31 2 (by decide))⟩,⟨⟨(R u87 Z1188 87),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨Z2763,(zp false [17,23,51] [] 0 0 (by decide)),Z2763,Z2763⟩,(zb 56 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 59 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u87 Z1194 87),(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,(zp false [3,18,23] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R (R Z2784 u86 86) u126 126),(zp false [17,27,51] [] 0 0 (by decide)),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1411,(zp true [35,37,47] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,27,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u12 12) u76 76) u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1614,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1614,Z1614⟩,⟨bk109.2.2.1.1.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3211,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z991,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z991,Z991⟩,⟨Z1856,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z1856,Z1856⟩,⟨Z2575,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 62 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u87 Z1236 87),(zp true [26,38,55] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2058 8),(zp false [3,23,33] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2819,(zp false [17,51,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z341,(zp true [28,59] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1471,(zp true [38,59,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [20,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R (R (zp true [11,28,37] [] 0 0 (by decide)) u12 12) u76 76),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1656,(zp false [17,23] [46] 0 1 (by decide)),Z1656,Z1656⟩,⟨(R Z2457 u16 16),(R (R (zp false [6,24,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3325,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1007,(zp true [14,28,62] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1886,(zp false [51,53] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2639,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),Z2639,Z2639⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [11,28] [32] 0 1 (by decide)) u12 12) u76 76),Z88,Z88⟩,⟨(R u90 Z1337 90),(zp true [28,37,55] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2081,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2081,Z2081⟩,⟨Z2844,(zp false [18,23,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(zp true [37,47] [32] 0 1 (by decide)),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1518,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1518,Z1518⟩,⟨(R Z2294 u76 76),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3074 u64 64),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z758,(R (R (zp true [11,35,38] [] 0 0 (by decide)) u12 12) u76 76),Z758,Z758⟩,⟨Z1748,(zp false [20,23] [46] 0 1 (by decide)),Z1748,Z1748⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [6,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3488,(R (R (zp false [30,39,63] [] 0 0 (by decide)) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u22 Z1103 22),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1946,(zp false [3,5,27] [] 0 0 (by decide)),Z1946,Z1946⟩,⟨Z2671,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2671,Z2671⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R (zp true [11,55] [16] 1 0 (by decide)) u12 12) u76 76),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1362,(zp true [31,35,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,6,27] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2876,(zp false [18,53,57] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1594 u23 23),(zp false [6,17] [46] 0 1 (by decide)),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,30,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u62 bk45.2.2.2.1.2.2 62),(zp false [23,51,53] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.2.2 62),(R u62 bk45.2.2.2.1.2.2 62)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,38,62] [] 0 0 (by decide)) u12 12) u76 76),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk43.1.1.2.2.2.2,(zp false [23,51] [40] 1 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3560,(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z3560,Z3560⟩⟩,⟨⟨(R u87 Z1177 87),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1984,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1984,Z1984⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 54 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 59 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u87 Z1199 87),(zp true [26,28,47] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2044,(zp false [3,18,53] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2790,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2790,Z2790⟩⟩,⟨⟨Z247,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),Z247,Z247⟩,⟨Z1420,(zp true [35,38,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u62 Z2952 62),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u87 Z1618 87),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3236 u64 64),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z995,(zp true [14,26,28] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1866,(R (R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94) u128 128),Z1866,Z1866⟩,⟨bk49.2.1.1.1.2.1,(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 62 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1276 u26 26),(zp true [26,41,62] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2062 8),(zp false [3,23,54] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u87 Z2823 87),(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z346 87),(zp true [31,41] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1503,(zp true [55,59,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u12 12) u76 76),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R Z1672 u94 94),(zp false [17,51] [46] 0 1 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2479,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2479,Z2479⟩,⟨Z3388,(R (R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R u22 Z1050 22),(zp true [14,35,38] [] 0 0 (by decide)),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1890,(R (R (zp false [51,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1890,Z1890⟩,⟨Z2647,(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2647,Z2647⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [11,35] [32] 0 0 (by decide)) u12 12) u76 76),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u90 Z1347 90),(zp true [28,38,59] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2089,(R (R (zp false [3,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z2089,Z2089⟩,⟨Z2852,(zp false [18,27,39] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z406,(zp true [41,47] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R u62 (R u22 Z1534 22) 62),(zp false [5,20] [46] 0 1 (by decide)),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨bk45.1.2.2.1.1,(zp false [5,27,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3087,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z775,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u12 12) u76 76),Z775,Z775⟩,⟨Z1768,(zp false [20,51] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3500,(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R u22 Z1107 22),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1959,(zp false [3,5,53] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R Z2678 u84 84),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (zp true [11,59] [16] 1 0 (by decide)) u12 12) u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1378,(zp true [31,35,62] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨Z2178,(zp false [5,6,53] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2885,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2885,Z2885⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [11,14,41] [] 0 0 (by decide)) u12 12) u76 76),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1602,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1602,Z1602⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [23,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u22 Z895 22),(R (R (zp true [11,41,62] [] 0 0 (by decide)) u12 12) u76 76),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨bk107.1.1.2.2.1.2,(zp false [23,57] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨(R u87 Z1181 87),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1989,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z1989,Z1989⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 55 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 61 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 (R u8 Z1213 8) 22),(zp true [26,31,47] [] 0 0 (by decide)),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2049,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨Z2808,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u78 Z282 78),(zp true [26,37] [32] 0 1 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1440 90),(zp true [35,59,62] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z2970 u26 26),(R (R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,26,38] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1627,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1627,Z1627⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [6,18,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R Z3260 u128 128),(zp false [27,53,57] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z999,(zp true [14,26,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1875,(zp false [30,53] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (R (zp true [11,19] [32] 0 1 (by decide)) u12 12) u76 76) u84 84),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u90 Z1284 90),(zp true [26,55,62] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2066,(zp false [3,27,53] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2830,(zp false [18,20,51] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z357 8),(zp true [31,62] [32] 0 1 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1507,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1507,Z1507⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,23,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,24,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z741,(R (R (zp true [11,31,37] [] 0 0 (by decide)) u12 12) u76 76),Z741,Z741⟩,⟨(R (R Z1677 u94 94) u128 128),(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2485 u128 128),(R (R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3412,(R (R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z1093 u86 86),(zp true [14,35,62] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [53,63] [46] 0 1 (by decide)) u64 64) u128 128),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2651,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),Z2651,Z2651⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [11,38] [16] 0 0 (by decide)) u12 12) u76 76),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [28,47,55] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2099 u72 72),(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2864 u64 64),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [47,55] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1576,(zp false [5,27] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3099 u128 128),(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z813,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u12 12) u76 76),Z813,Z813⟩,⟨Z1775,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1775,Z1775⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3506,(zp false [39,53,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨(R u22 Z1111 22),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1966,(zp false [3,6,20] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z194,(R (R (zp true [11,62] [16] 1 0 (by decide)) u12 12) u76 76),Z194,Z194⟩,⟨Z1391,(zp true [31,37,62] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2204,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,⟨(R Z2890 u128 128),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u12 12) u76 76),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u87 Z1606 87),(zp false [6,54] [46] 0 1 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2328 109),(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z936,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u12 12) u76 76),Z936,Z936⟩,⟨bk107.1.2.1.1.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u87 Z1185 87),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1993,(zp false [3,17,20] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 61 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u22 (R u8 Z1217 8) 22),(zp true [26,35,59] [] 0 0 (by decide)),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2054,(zp false [3,20,53] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2815,(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z305 8),(zp true [26,59] [32] 0 1 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1464 u76 76) u84 84),(zp true [37,47,62] [] 0 0 (by decide)),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,18,27] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u90 Z2988 90),(zp false [20,33,51] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 Z708 78),(R (R (zp true [11,26,59] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(zp false [17,18] [46] 0 1 (by decide)),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3317,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1003,(zp true [14,28,31] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1882,(R (R (zp false [33,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1882,Z1882⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 37 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [11,26] [32] 0 1 (by decide)) u12 12) u76 76),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1293,(zp true [28,31,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2076,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨Z2834,(zp false [18,23,27] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z365 8),(zp true [35,47] [32] 0 1 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1514 u94 94),(R (R (zp false [3,63] [40] 0 0 (by decide)) u64 64) u128 128),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,23,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3047,(zp false [23,27,51] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [18,51] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3463,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u22 Z1099 22),(zp true [14,47,55] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2662,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [11,41] [32] 0 1 (by decide)) u12 12) u76 76),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [28,55,62] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2869,(zp false [18,39,51] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),(zp true [55,62] [32] 0 1 (by decide)),(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨Z1584,(zp false [5,57] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3103 u128 128),(zp false [23,39,51] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,38,41] [] 0 0 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1781,(zp false [23,33] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨Z2522,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3528,(zp false [51,53,57] [] 0 0 (by decide)),Z3528,Z3528⟩⟩,⟨⟨(R u22 Z1115 22),(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1976,(zp false [3,6,53] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨bk113.2.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1407,(zp true [31,38,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [20,24,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z618,(R (R (R (zp true [11,19,35] [] 0 0 (by decide)) u12 12) u76 76) u84 84),Z618,Z618⟩,⟨Z1610,(zp false [9,23] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [5,53,57] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R (zp false [24,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u87 Z980 87),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1840,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1840,Z1840⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 31 4 (by decide))⟩,⟨⟨(R u87 Z1189 87),(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2006,(zp false [3,17,51] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2772,(zp false [17,23,53] [] 0 0 (by decide)),Z2772,Z2772⟩,(zb 56 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 59 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u87 Z1195 87),(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2026,(zp false [3,18,27] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [17,27,53] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,55] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1412,(zp true [35,37,55] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2942,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R (zp true [11,19,55] [] 0 0 (by decide)) u12 12) u76 76) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1615 87),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R Z3232 u64 64),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z992,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z992,Z992⟩,⟨Z1858,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1858,Z1858⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 62 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(zp true [26,38,62] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2059 8),(zp false [3,23,39] [] 0 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2820 87),(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z342 87),(zp true [28,62] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1477,(zp true [41,55,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,20,27] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z719 78),(R (R (zp true [11,28,38] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1657,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1657,Z1657⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3326,(R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z1008,(zp true [14,31,37] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1887,(zp false [51,53] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2642,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z2642,Z2642⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [11,31] [16] 1 0 (by decide)) u12 12) u76 76),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u90 Z1341 90),(zp true [28,37,62] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2083,(R (R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2083,Z2083⟩,⟨Z2846,(zp false [18,23,57] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z376 8),(zp true [37,55] [32] 0 1 (by decide)),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u22 Z1521 22),(zp false [5,17] [40] 1 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3075 u64 64),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z772,(R (R (zp true [11,35,41] [] 0 0 (by decide)) u12 12) u76 76),Z772,Z772⟩,⟨Z1754,(zp false [20,27] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3489,(R (R (zp false [30,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u22 Z1104 22),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1949,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1949,Z1949⟩,⟨Z2675,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2675,Z2675⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (zp true [11,55] [32] 0 0 (by decide)) u12 12) u76 76),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1365,(zp true [31,35,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2155,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨Z2878,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (zp true [11,14,35] [] 0 0 (by decide)) u12 12) u76 76),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1599,(zp false [6,18] [46] 0 1 (by decide)),Z1599,Z1599⟩,⟨bk109.2.1.1.1.2,(zp false [5,30,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u62 bk45.2.2.2.1.2.1 62),(zp false [23,51,54] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.2.1 62),(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u12 12) u76 76),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk43.1.1.2.2.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3561,(R (R (zp false [53,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z3561,Z3561⟩⟩,⟨⟨(R u87 Z1178 87),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1985,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1985,Z1985⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u87 Z1200 87),(zp true [26,28,55] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2046,(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),Z2046,Z2046⟩,⟨Z2793,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2793,Z2793⟩⟩,⟨⟨(R u8 Z251 8),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1422,(zp true [35,41,47] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u62 Z2957 62),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u12 12) u76 76),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1621,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1621,Z1621⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [6,17,53] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3248,(zp false [27,39,53] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨Z996,(zp true [14,26,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1869,(R (R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94) u128 128),Z1869,Z1869⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [11,14] [16] 1 0 (by decide)) u12 12) u76 76),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1279 u26 26),(zp true [26,47,55] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2063,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u128 128),Z2063,Z2063⟩,⟨Z2827,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z348 u72 72),(zp true [31,47] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1504,(zp false [3,17] [46] 0 1 (by decide)),Z1504,Z1504⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [20,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R (zp true [11,28,59] [] 0 0 (by decide)) u12 12) u76 76),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R (R Z1673 u94 94) u128 128),(zp false [17,53] [40] 1 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R Z2482 u128 128),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3392,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z1068 u23 23),(zp true [14,35,41] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨bk45.1.1.2.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2648,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z2648,Z2648⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [11,35] [32] 0 1 (by decide)) u12 12) u76 76),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u90 Z1348 90),(zp true [28,38,62] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2092,(zp false [3,39,51] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2853,(zp false [18,27,51] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [41,55] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1572,(zp false [5,23] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,27,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3092,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z776,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u12 12) u76 76),Z776,Z776⟩,⟨Z1769,(zp false [20,53] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3501,(zp false [39,51,53] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨(R u22 Z1108 22),(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1962,(zp false [3,5,57] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2679 u84 84),(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (zp true [11,59] [32] 0 0 (by decide)) u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1383,(zp true [31,37,38] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2201,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u128 128),Z2201,Z2201⟩,⟨(R Z2887 u128 128),(zp false [20,23,30] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u12 12) u76 76),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u87 Z1603 87),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u12 12) u76 76),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨bk107.1.1.2.2.1.1,(zp false [23,57] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 27 1 (by decide))⟩,⟨⟨(R u87 Z1182 87),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1990,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1990,Z1990⟩,⟨Z2731,(zp false [17,20,51] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 55 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 7 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u22 Z1214 22),(zp true [26,31,62] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2050,(zp false [3,20,33] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2809 u23 23),(R (R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z291 78),(zp true [26,41] [32] 0 1 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1443 90),(zp true [37,38,47] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u90 Z2976 90),(zp false [20,30,53] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z698 78),(R (R (zp true [11,26,41] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1630,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1630,Z1630⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3261 u128 128),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1000,(zp true [14,26,47] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1876,(R (R (zp false [30,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [11,26] [16] 0 0 (by decide)) u12 12) u76 76),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u90 Z1286 90),(zp true [28,31,37] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u8 Z2067 8),(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2831 87),(zp false [18,20,53] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z359 8),(zp true [35,37] [16] 0 0 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1509,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1509,Z1509⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [18,20] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2486 u128 128),(zp false [6,30,39] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3418,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u22 Z1096 22),(zp true [14,38,47] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [54,63] [46] 0 1 (by decide)) u64 64) u128 128),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2652,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z2652,Z2652⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [11,38] [16] 1 0 (by decide)) u12 12) u76 76),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [28,47,59] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2100 u72 72),(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2865 u64 64),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z455,(zp true [47,59] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1578,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1578,Z1578⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3100 u128 128),(zp false [23,33,39] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z819 78),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1778,(R (R (zp false [20,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1778,Z1778⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3519,(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3519,Z3519⟩⟩,⟨⟨(R u22 Z1112 22),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1967,(zp false [3,6,23] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [11,62] [32] 0 0 (by decide)) u12 12) u76 76),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1392,(zp true [31,38,47] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2205,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,⟨(R Z2891 u128 128),(zp false [20,23,57] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [11,19,26] [] 0 0 (by decide)) u12 12) u76 76) u84 84),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u87 Z1607 87),(R (R (zp false [6,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2329,(zp false [5,51,53] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R Z3153 u126 126),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z959 u23 23),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1833,(zp false [24,53] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.2.2.2.1,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨(R u87 Z1186 87),(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1994,(zp false [3,17,23] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R u22 Z2750 22),(zp false [17,23,30] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(zb 55 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(zb 61 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1218 8),(zp true [26,37,47] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2055,(R (R (zp false [3,20,63] [] 0 0 (by decide)) u64 64) u128 128),Z2055,Z2055⟩,⟨Z2816,(zp false [17,39,51] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z309 8),(zp true [28,35] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1466,(zp true [38,41,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u90 Z2992 90),(R (R (zp false [20,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z710 78),(R (R (zp true [11,26,62] [] 0 0 (by decide)) u12 12) u76 76),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(zp false [17,20] [40] 1 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [6,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3319,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z1004,(zp true [14,28,35] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1883,(zp false [39,53] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨Z2626,(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2626,Z2626⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [11,28] [16] 0 0 (by decide)) u12 12) u76 76),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1306,(zp true [28,35,55] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2077,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2077,Z2077⟩,⟨Z2840,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z366 8),(zp true [35,55] [32] 0 1 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1515 u94 94),(R (R (zp false [3,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3052,(zp false [23,27,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z750,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u12 12) u76 76),Z750,Z750⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [18,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3464,(R (R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u22 Z1100 22),(zp true [14,47,62] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨bk109.1.2.1.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2665,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2665,Z2665⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (zp true [11,47] [16] 1 0 (by decide)) u12 12) u76 76),Z139,Z139⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [28,59,62] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,6,17] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2870,(zp false [18,39,53] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u76 76) u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1585,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1585,Z1585⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3104 u128 128),(zp false [23,39,53] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u12 12) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1782,(zp false [23,33] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.2,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3555,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z3555,Z3555⟩⟩,⟨⟨(R u22 Z1118 22),(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z1979,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),Z1979,Z1979⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1408,(zp true [31,41,47] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2916,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (R (R (zp true [11,19,37] [] 0 0 (by decide)) u12 12) u76 76) u84 84),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1611,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1611,Z1611⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R (zp false [24,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R u87 Z981 87),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1849,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1849,Z1849⟩,⟨bk113.1.2.2.2.2.2,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨(R u87 Z1190 87),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(zp false [3,17,53] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2781 u126 126),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(zb 57 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
