import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s36831 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326269) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 1135012670757371968) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282128667113555558440) (lf 1153025967338799112) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110511187370117) (lf 3195245) (lf 110511187370117) (lf 110511187370117)) (node (lf 1958059) (lf 7527136352371890192400) (lf 1958059) (lf 1958059)) (node (lf 123709085573325) (lf 8855337980866691924032) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 140748226986004) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9346855575561) (lf 900809545872900120) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228325399) (lf 7822320290746845429784) (lf 4228325399) (lf 4228325399)) (node (lf 5973385241) (lf 122604673761288) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 140750642249784) (lf 17114783987) (lf 17114783987))) (node (node (lf 1253401) (lf 123156845821987) (lf 1253401) (lf 1253401)) (node (lf 55531042054213) (lf 8855392005370522796062) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890896033) (lf 950373881590972452) (lf 123709890896033) (lf 123709890896033)) (lf 17248952513))) (node (node (node (lf 872488965) (lf 3375433) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 1008919577772163150) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255299691) (lf 87970325921804) (lf 8255299691) (lf 8255299691))) (node (node (lf 5033287691) (lf 3178869) (lf 5033287691) (lf 5033287691)) (node (lf 1417385) (lf 9298167898639304491024) (lf 1417385) (lf 1417385)) (node (lf 123709085524113) (lf 9298113881832055013440) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792527921232) (lf 1071947981517602854) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 88520417976457) (lf 107213927727134) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953542169) (lf 9372026936926361485336) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 950367282910494732) (lf 1810643) (lf 1810643)) (node (lf 16980599027) (lf 1153055660864077932) (lf 16980599027) (lf 16980599027))) (node (node (lf 87971199090824) (lf 927848737702264884) (lf 87971199090824) (lf 87971199090824)) (node (lf 8412634141899923931268) (lf 1080958479844114472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 116012436029496) (lf 1876163) (lf 1876163)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3539279) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 7084261372214724771856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100949364644900102929465414) (lf 7600923348458071916596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 8707800028486463782924) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174817425) (lf 7527028270378879615000) (lf 16174817425) (lf 16174817425)) (node (lf 1744981) (lf 9372081006510169096264) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 1071964474192019524) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7748434236364146507923) (lf 1134996726899245086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 173731159212084) (lf 954857689606422558) (lf 173731159212084) (lf 173731159212084)) (node (lf 6510321749) (lf 950352989795991572) (lf 6510321749) (lf 6510321749)) (lf 1153060609606910172)) (node (node (lf 10551960982613777399830) (lf 927847081589628992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 9371810772940340330536) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 140753327775852) (lf 7852630117) (lf 7852630117)) (lf 3473689))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 927836090902626320) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434569) (lf 8855364995867386429492) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167084) (lf 936826793187803150) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113809185431691) (lf 878307490117713936) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864341) (lf 7084360455804573614104) (lf 64325255864341) (lf 64325255864341)) (node (lf 974919) (lf 9298167936022699835476) (lf 974919) (lf 974919)) (node (lf 16980549861) (lf 9002812838871671652388) (lf 16980549861) (lf 16980549861))) (node (node (lf 954846693886673028) (lf 1134999473396146216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 7600923336363444011038) (lf 1581121) (lf 1581121)) (node (lf 1135030266232471756) (lf 122609506451536) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9445881518900173848766)) (node (node (lf 123708011454623) (lf 1144021520621748288) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035209) (lf 9372080988917983051816) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 882793497022201864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 10773348927599102173218) (lf 1008922877850550356) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59928820162629) (lf 954873083708735560) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 8707800026287440527368) (lf 16175145189) (lf 16175145189))) (node (node (lf 110512261177481) (lf 3162479) (lf 110512261177481) (lf 110512261177481)) (node (lf 1564815) (lf 8855301925681393827856) (lf 1564815) (lf 1564815)) (node (lf 132505178595529) (lf 7822338327135587500096) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718443) (lf 140747420925972) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389073414974177288) (lf 954870333587488792) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228276263) (lf 9298077831044803428376) (lf 4228276263) (lf 4228276263)) (node (lf 761931) (lf 936823495659749384) (lf 761931) (lf 761931)) (node (lf 17249001705) (lf 140753326932024) (lf 17249001705) (lf 17249001705))) (node (node (lf 10330573028832560988180) (lf 131952939393136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115941660810297348) (lf 9298167906335885885470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714698912) (lf 950352991003951142) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162371))) (node (node (node (lf 1409392645) (lf 3490121) (lf 1409392645) (lf 1409392645)) (node (lf 1035920284480454790) (lf 774702708455309328) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 1008922876307046484) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 1062937482385784844) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 1581225) (lf 6198817661073102192664) (lf 1581225) (lf 1581225)) (node (lf 8265082710607389065360) (lf 9371954901322555981888) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419363537) (lf 104464342564920) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 114909770817677) (lf 878300893987373086) (lf 114909770817677) (lf 114909770817677)) (node (lf 12819259563) (lf 7084306415907579953182) (lf 12819259563) (lf 12819259563)) (node (lf 1827027) (lf 140746884276236) (lf 1827027) (lf 1827027)) (lf 17114816747)) (node (node (lf 221195) (lf 1080962877555081268) (lf 221195) (lf 221195)) (node (lf 5302198343) (lf 7822230227550390878248) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 1004417078864248894) (lf 1990891) (lf 1990891)) (lf 3244301))) (node (node (node (lf 7231862348606289805445) (lf 3473749) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637749925) (lf 8855148803294062952464) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 9298023803242437673012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 1153051256375050252) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891648401546) (lf 112163272884259) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308936883) (lf 9297915701458217795608) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 8855392030659290234956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 1071971071261786192) (lf 2007157) (lf 2007157))) (node (node (lf 5704458261) (lf 94569275613224) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956063) (lf 1144008873956327454) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 1098994317488193556) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902529118)) (node (node (lf 88521357582479) (lf 1008911880586788928) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259970569) (lf 8265060171711282511912) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 7231754255613330292744) (lf 7852564517) (lf 7852564517)) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234445) (lf 1135001673762045968) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434513) (lf 9298113875234985246772) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 1153035863346249742) (lf 1957999) (lf 1957999))) (node (node (lf 10671497359) (lf 954870333050617872) (lf 10671497359) (lf 10671497359)) (node (lf 99517816152213) (lf 8264952076524132401176) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 9372081013107238862932) (lf 1728711) (lf 1728711)) (node (lf 16443547829) (lf 140748494667812) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 107214464712756) (lf 1237015) (lf 1237015)) (node (lf 17248559295) (lf 9298023791147809767454) (lf 17248559295) (lf 17248559295)) (node (lf 778271) (lf 129757338665068) (lf 778271) (lf 778271)) (lf 141304359002337)) (node (node (lf 123708011454609) (lf 1008916280780783688) (lf 123708011454609) (lf 123708011454609)) (node (lf 1044949476249747592) (lf 927840490828185652) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927751) (lf 1071944681372106760) (lf 7449927751) (lf 7449927751)) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 1080987068958376032) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551661581) (lf 1144024268058640456) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 1153049057083326472) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454313395251101828) (lf 3441009) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819193999) (lf 7822338300747308433424) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595473) (lf 9371864829330008408128) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040911055) (lf 8707800032884510294036) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 1080971123154092056) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512781245633052694) (lf 8265096191712208519192) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 680011) (lf 140746615840776) (lf 680011) (lf 680011)) (node (lf 16510779624) (lf 1153035866567475262) (lf 16510779624) (lf 16510779624))) (node (node (lf 88520954929301) (lf 139649520787582) (lf 88520954929301) (lf 88520954929301)) (node (lf 112713432342661) (lf 9372080983420424912926) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 950357389318963242) (lf 876645) (lf 876645)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 7822104113566684741648) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707800064226900869260) (lf 1080987067414872160) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772246187) (lf 1153012773467504652) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 1974465) (lf 7526983234382605828120) (lf 1974465) (lf 1974465)) (node (lf 8855446076609772716176) (lf 7600977402648716738632) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17248952557) (lf 134151156957240) (lf 17248952557) (lf 17248952557))) (node (node (lf 14026940553) (lf 918841536971112478) (lf 14026940553) (lf 14026940553)) (node (lf 137451705614490) (lf 8855193846986918133790) (lf 137451705614490) (lf 137451705614490)) (node (lf 1728715) (lf 122606285078542) (lf 1728715) (lf 1728715)) (lf 2072701)) (node (node (lf 1269907) (lf 1144013272338382900) (lf 1269907) (lf 1269907)) (node (lf 13893181639) (lf 9371756729744811786280) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 1062965523690389572) (lf 1990819) (lf 1990819)) (lf 3440913))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 7084306408210998558736) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 9298059832039456702516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 1153002877996924942) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 17043571204107) (lf 734173610343907344) (lf 17043571204107) (lf 17043571204107)) (node (lf 3557187621) (lf 900814493675225112) (lf 3557187621) (lf 3557187621)) (node (lf 990909030104334484) (lf 9298167931624653324364) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 64328208916533) (lf 1071986464424575084) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 99516071190675) (lf 900827139132686376) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114341567) (lf 7600869293167915466782) (lf 17114341567) (lf 17114341567)) (node (lf 761933) (lf 122606687879206) (lf 761933) (lf 761933)) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843104910) (lf 1080969474624847936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 8265096200508301541416) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 720657313366704136) (lf 15638241477) (lf 15638241477)) (lf 3408159))) (node (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611185293) (lf 7527082309176361648144) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192781) (lf 9371954894725486215220) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 765699907515662356) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113810124955787) (lf 1144021517400522768) (lf 113810124955787) (lf 113810124955787)) (node (lf 99517749035156) (lf 7379562404179991855128) (lf 99517749035156) (lf 99517749035156)) (node (lf 2023647) (lf 9372081028500401651824) (lf 2023647) (lf 2023647)) (node (lf 139104664330421) (lf 1153055656032239652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253975) (lf 107215270019136) (lf 253975) (lf 253975)) (node (lf 565315) (lf 9371846796239801221150) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 134155385176180) (lf 1826975) (lf 1826975)) (lf 141304358772929)) (node (node (lf 1008911880453079184) (lf 927853686511222860) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7181279307) (lf 1135006073687605300) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 1153011673687425032) (lf 16577798375) (lf 16577798375)) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 1135039055815114787) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947084) (lf 1080976072298594380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 1152999579327774732) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 16040583335) (lf 8855391997673941401616) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353741) (lf 9298086860234290741312) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 90170691354660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697059465) (lf 878294296917508126) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639449) (lf 8855446045267516456984) (lf 3825639449) (lf 3825639449)) (node (lf 614427) (lf 122606285062156) (lf 614427) (lf 614427)) (node (lf 8523849851) (lf 1153051260133146692) (lf 8523849851) (lf 8523849851))) (node (node (lf 720660063086346376) (lf 864790088998453300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377247941) (lf 918828893258481704) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 1062965521945559082) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 9371630615761105649680) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 1144046258291196016) (lf 1695823) (lf 1695823)) (node (lf 62129722662989) (lf 7674728317161321299980) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953428113) (lf 9297870665461944008728) (lf 12953428113) (lf 12953428113)) (node (lf 1745107) (lf 7822347338732888768584) (lf 1745107) (lf 1745107)) (node (lf 17248952529) (lf 1071961175657136190) (lf 17248952529) (lf 17248952529))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 10134659219) (lf 10134659219)) (node (lf 532533) (lf 864785697058848798) (lf 532533) (lf 532533)) (node (lf 1663131) (lf 1004407180038225934) (lf 1663131) (lf 1663131)) (lf 141304224719085)) (node (node (lf 172045) (lf 918839888039215168) (lf 172045) (lf 172045)) (node (lf 13893165191) (lf 7822284270745919422504) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 1062965524495695952) (lf 7315726437) (lf 7315726437)) (lf 3391763))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 1342130965958639626) (lf 810742500590780432) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750412365) (lf 8855355988668131672116) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 936836692953399310) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789811215) (lf 94568939913232) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639445) (lf 1008900884732313624) (lf 3825639445) (lf 3825639445)) (node (lf 974937) (lf 9298113889528636407886) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 140753864228980) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235077) (lf 1008898686447255592) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564831) (lf 9297969747952281223198) (lf 1564831) (lf 1564831)) (node (lf 16980386013) (lf 122608298491966) (lf 16980386013) (lf 16980386013)) (lf 141304358887615)) (node (node (lf 106113677910169) (lf 1135012670153392192) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912455614601) (lf 8855446054063609479208) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 8781316786604770230280) (lf 15906676901) (lf 15906676901)) (lf 3522847))) (node (node (node (lf 110511187370119) (lf 3178857) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062944631225090188) (lf 8855247882485865283600) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 7527172407557188288576) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 1044923084413141012) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 94568939978776) (lf 13892706439) (lf 13892706439)) (node (lf 4228325427) (lf 8265006119719660945432) (lf 4228325427) (lf 4228325427)) (node (lf 2023575) (lf 122606285029384) (lf 2023575) (lf 2023575)) (node (lf 1040503) (lf 8781587019075087368230) (lf 1040503) (lf 1040503))) (node (node (lf 10268893319) (lf 113261241720910) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 9371864810638310735902) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1004393987374891044) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304224686305)) (node (node (lf 319523) (lf 1080976073842098252) (lf 319523) (lf 319523)) (node (lf 15772262603) (lf 927847087897952320) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 7674647250169005228040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178809))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 1144019870012129344) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 7674728314962298044424) (lf 16175145191) (lf 16175145191))) (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (node (lf 1564839) (lf 7600923328666862616592) (lf 1564839) (lf 1564839)) (node (lf 132505178595533) (lf 9298059838636526469184) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 1153011674492731412) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361898505) (lf 900827138058944536) (lf 44531361898505) (lf 44531361898505)) (node (lf 7986470969) (lf 9298059816646293913624) (lf 7986470969) (lf 7986470969)) (node (lf 6510288969) (lf 1004407179635572744) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 1062963868517138488) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759285257) (lf 123156846370912) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734143692805) (lf 9298113863140357341214) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345474209) (lf 1044957720103157796) (lf 141302345474209) (lf 141302345474209)) (lf 17248821441))) (node (node (node (lf 1409359877) (lf 3408201) (lf 1409359877) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 1144052854756982908) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724033677) (lf 1080977171810222158) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960491) (lf 855771899526365196) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033517067) (lf 3195253) (lf 5033517067) (lf 5033517067)) (node (lf 1581229) (lf 9371954874934276915216) (lf 1581229) (lf 1581229)) (node (lf 132505178546321) (lf 9371900858127027437632) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 140748629737510) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731940489) (lf 810734797835231262) (lf 9731940489) (lf 9731940489)) (node (lf 31339638497305) (lf 9372080980121890029592) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 950373879980359692) (lf 1810635) (lf 1810635)) (lf 16980599019)) (node (node (lf 1269787) (lf 954870335466537012) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 1135001675372658728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 127558314950712) (lf 1876131) (lf 1876131)) (lf 3293449))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 11342766245) (lf 7600770206279531741200) (lf 11342766245) (lf 11342766245)) (node (lf 100948774286038799349235726) (lf 7822284277342989189172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 8781587004781436207116) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080969475229286544) (lf 7822176175558769311768) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 64327135043605) (lf 7822347340931912024140) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 140750643003460) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 1134993975838007326) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1008900885134966814) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 116008409301012) (lf 6510321741) (lf 6510321741)) (lf 1139548161054703836)) (node (node (lf 10551960982613777399822) (lf 927848738507571264) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874309) (lf 7822320299542938452008) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 140753461166163) (lf 7315693637) (lf 7315693637)) (lf 3490073))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 1400971) (lf 954857688666898448) (lf 1400971) (lf 1400971)) (node (lf 44535523123217) (lf 9298086853637220974644) (lf 44535523123217) (lf 44535523123217)) (node (lf 8855504637150434525356) (lf 1153029266276384782) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87420906365063) (lf 900827137522073616) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557072917) (lf 7527082313574408159256) (lf 3557072917) (lf 3557072917)) (node (lf 581655) (lf 9371954912317672259668) (lf 581655) (lf 581655)) (node (lf 16980549845) (lf 1153019372147982372) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250813074) (lf 1135014319756378152) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362592313) (lf 7822284265248361283614) (lf 4362592313) (lf 4362592313)) (node (lf 794719) (lf 127557510103144) (lf 794719) (lf 794719)) (lf 9408965512754617893054)) (node (node (lf 106113677861009) (lf 918844288233209928) (lf 106113677861009) (lf 106113677861009)) (node (lf 1044949476249747652) (lf 864790096044884020) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1892455) (lf 936836692550746120) (lf 1892455) (lf 1892455)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1080980471888609364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 1008916279237279816) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 8781587002582412951560) (lf 15638241481) (lf 15638241481))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 1958079) (lf 9298023783451228373008) (lf 1958079) (lf 1958079)) (node (lf 114912858284177) (lf 8265060184905422045248) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040943823) (lf 1153025968144105492) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225023080250851340) (lf 1008895936929988632) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4228276247) (lf 9371864807339775852568) (lf 4228276247) (lf 4228276247)) (node (lf 1007709) (lf 1004417075240370184) (lf 1007709) (lf 1007709)) (node (lf 17248985321) (lf 1153029269497610302) (lf 17248985321) (lf 17248985321))) (node (node (lf 84628054252196339615170568) (lf 131954482970736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97926681115943859833552900) (lf 9371954882630858309662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564941984) (lf 122606687027238) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 3539273) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 6641512492847125954576) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 1080980470345105492) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 1071944681640542220) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 1384593) (lf 774706007527112728) (lf 1384593) (lf 1384593)) (node (lf 8855378520966094717072) (lf 9298239982621621616704) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 114359947362360) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940557) (lf 864780749256523806) (lf 14026940557) (lf 14026940557)) (node (lf 12013887643) (lf 7527028273677414498334) (lf 12013887643) (lf 12013887643)) (node (lf 1827019) (lf 140751649472524) (lf 1827019) (lf 1827019)) (lf 2089211)) (node (node (lf 10671579283) (lf 1080971125033140276) (lf 10671579283) (lf 10671579283)) (node (lf 6912811079) (lf 8264952085320225423400) (lf 6912811079) (lf 6912811079)) (node (lf 1925315) (lf 1044957721847988286) (lf 1925315) (lf 1925315)) (lf 3244303))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 9297870661063897497616) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 9371810779537410097204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307900154029) (lf 1153052355886694412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891447050372) (lf 138551552344099) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089970077883973778) (lf 9371702677753190219800) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726246480931749908) (lf 9298113888429124780108) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329415253) (lf 1098992669026058320) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801155093) (lf 107213927809064) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341855) (lf 7084360459103108497438) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 116009483894820) (lf 8389369941) (lf 8389369941)) (lf 14093884496544902398014)) (node (node (lf 105014166282383) (lf 1008911876090257472) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874249) (lf 9298077839840896450600) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 7674476113383164837896) (lf 6778560549) (lf 6778560549)) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218155) (lf 1144008873016803344) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 9371900851529957670964) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 1153052356020912142) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113810124972175) (lf 1008913528579162128) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322573477) (lf 8855247886883911794712) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023635) (lf 9298240000213807661152) (lf 2023635) (lf 2023635)) (node (lf 16443416757) (lf 1153025969217847332) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080579607) (lf 105564659515427) (lf 2080579607) (lf 2080579607)) (node (lf 17248559265) (lf 9371810767442782191646) (lf 17248559265) (lf 17248559265)) (node (lf 1843423) (lf 130856044986478) (lf 1843423) (lf 1843423)) (lf 17249067249)) (node (node (lf 864779649745617040) (lf 1080973874818842696) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1044949476249731208) (lf 954862088592457780) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449927719) (lf 1098966279136378888) (lf 7449927719) (lf 7449927719)) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 1135030262339436640) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939109294114947140) (lf 927853684967718988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145129) (lf 1153051256106614792) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583339) (lf 7822347307946563190800) (lf 16040583339) (lf 16040583339)) (node (lf 123709085556937) (lf 7822347334334842257472) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 8781587009179482718228) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731956877) (lf 1135014318682636312) (lf 9731956877) (lf 9731956877)) (node (lf 11437512784544570589206) (lf 8855392002071987912728) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1007699) (lf 140752454746120) (lf 1007699) (lf 1007699)) (node (lf 17181884648) (lf 1153049060707205182) (lf 17181884648) (lf 17181884648))) (node (node (lf 84122774184073) (lf 139651064365182) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377215173) (lf 810742502201393192) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 116009885696042) (lf 876647) (lf 876647)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3440973) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 8264825971336519286800) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 1135030262943416416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 140746884055052) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957195) (lf 3416479) (lf 1140957195) (lf 1140957195)) (node (lf 1974417) (lf 7822131139562495524888) (lf 1974417) (lf 1974417)) (node (lf 696403) (lf 7822338331533634011208) (lf 696403) (lf 696403)) (node (lf 16175177937) (lf 17181179960) (lf 16175177937) (lf 16175177937))) (node (node (lf 14027071633) (lf 927848736225869854) (lf 14027071633) (lf 14027071633)) (node (lf 137451705548954) (lf 9297915704756752678942) (lf 137451705548954) (lf 137451705548954)) (node (lf 2056403) (lf 1004392886386851854) (lf 2056403) (lf 2056403)) (lf 8389615733)) (node (node (lf 1269899) (lf 1144021519816441908) (lf 1269899) (lf 1269899)) (node (lf 15503794375) (lf 7379562412976084877352) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 1098994320709419076) (lf 1597603) (lf 1597603)) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3473751) (lf 4765048839) (lf 4765048839)) (node (lf 163830118498314) (lf 7822176171160722800656) (lf 163830118498314) (lf 163830118498314)) (node (lf 8781650092016033906830) (lf 9371846808334429126708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 747685508603494414) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43431850270731) (lf 711647910458277904) (lf 43431850270731) (lf 43431850270731)) (node (lf 3557187605) (lf 918828892184739864) (lf 3557187605) (lf 3557187605)) (node (lf 1098999269653364884) (lf 9371954907919625748556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936101522781798452) (lf 1099008062188847212) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117108257235091) (lf 918841537642201128) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575583) (lf 7822230222052832739358) (lf 12953575583) (lf 12953575583)) (node (lf 1024093) (lf 116009886548010) (lf 1024093) (lf 1024093)) (lf 141304358985975)) (node (node (lf 8191210140627843072142) (lf 1080969471201927232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485861384) (lf 8855392010868080934952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 666607515399782408) (lf 15638241445) (lf 15638241445)) (lf 3440927))) (node (node (node (lf 79791760605869319544422404) (lf 3228003) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906218149) (lf 7600869285471334072336) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395921) (lf 9298239976024551850036) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438291535) (lf 87970862792724) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13892706443) (lf 734173610880778264) (lf 13892706443) (lf 13892706443)) (node (lf 134152566751396) (lf 7527136356769936703512) (lf 134152566751396) (lf 134152566751396)) (node (lf 1826967) (lf 630578720192692232) (lf 1826967) (lf 1826967)) (node (lf 134705544077493) (lf 936839987327336486) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 188423) (lf 109962706092067) (lf 188423) (lf 188423)) (node (lf 614467) (lf 7822338308443889827870) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 17181179987) (lf 1843297) (lf 1843297)) (lf 17249050865)) (node (node (lf 8265006124671624741008) (lf 954875282128011340) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5302214667) (lf 1144013272942362676) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 7674593206973476683784) (lf 15638257863) (lf 15638257863)) (lf 3260715)))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 1135039058432458864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114897932) (lf 1135019267827138636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 720657313635139596) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 16040386703) (lf 9298113855443775946768) (lf 16040386703) (lf 16040386703)) (node (lf 123709085556881) (lf 9371873836529263165504) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 936838893184614436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715087) (lf 94568603475998) (lf 10805715087) (lf 10805715087)) (node (lf 4362543145) (lf 9298167903037351002136) (lf 4362543145) (lf 4362543145)) (node (lf 1007643) (lf 950352989259120652) (lf 1007643) (lf 1007643)) (node (lf 8523833459) (lf 1153051260938453072) (lf 8523833459) (lf 8523833459))) (node (node (lf 87971199107220) (lf 878307492533633076) (lf 87971199107220) (lf 87971199107220)) (node (lf 117111747289221) (lf 927836092513239080) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1071972721200316458) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 6198817656675055681552) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806791) (lf 1144052855360962684) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727060930637) (lf 8707745985290935238668) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174817453) (lf 9371657641756916432920) (lf 16174817453) (lf 16174817453)) (node (lf 1728707) (lf 8855392028460266979400) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 140750240350270) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403094675) (lf 1008913529518686238) (lf 10403094675) (lf 10403094675)) (node (lf 8389140533) (lf 900814494077878302) (lf 8389140533) (lf 8389140533)) (node (lf 2056347) (lf 116009215361044) (lf 2056347) (lf 2056347)) (lf 9445872513900345131228)) (node (node (lf 1279072873453092876) (lf 918841539252813888) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8486430125394151096454) (lf 8265006128515753967656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 140751650029648) (lf 7852597349) (lf 7852597349)) (lf 3375385))) (node (node (node (lf 13355786375) (lf 3440987) (lf 13355786375) (lf 13355786375)) (node (lf 1342130965958639626) (lf 864785696119324688) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434573) (lf 9298077846437966217268) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 1071944681774759950) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961376916589078724614) (lf 107213927612432) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7852204085) (lf 1080958478770372632) (lf 7852204085) (lf 7852204085)) (node (lf 729111) (lf 9298167932724164952142) (lf 729111) (lf 729111)) (node (lf 16443662517) (lf 7674593222366639472676) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136316053) (lf 1008913530189774888) (lf 117110136316053) (lf 117110136316053)) (node (lf 2089151) (lf 9371756724247253647390) (lf 2089151) (lf 2089151)) (node (lf 14832804045) (lf 116011631378500) (lf 14832804045) (lf 14832804045)) (lf 9445881521099734106334)) (node (node (lf 123705863954585) (lf 1135012667535679552) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035269) (lf 9298167911833444024360) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1153002877594271752) (lf 16443547845) (lf 16443547845)) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 3211625) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400999) (lf 9297969740255699828752) (lf 1400999) (lf 1400999)) (node (lf 62127843385361) (lf 7600959383852160712768) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735783) (lf 1062937482922655764) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13892837519) (lf 107213927677976) (lf 13892837519) (lf 13892837519)) (node (lf 3825623079) (lf 8855301930079440338968) (lf 3825623079) (lf 3825623079)) (node (lf 1108007568218308758) (lf 1004392885984198664) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023667) (lf 1098976173398360114) (lf 2023667) (lf 2023667))) (node (node (lf 10671546515) (lf 113262785298510) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 7822347315643144585246) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 950352990869733412) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304224686273)) (node (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 13758980235) (lf 954868685662224448) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 936823494652919816) (lf 1908841) (lf 1908841)) (lf 3178813))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 1135020368882270286) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 918844286689706056) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257865) (lf 1153029265873731592) (lf 15638257865) (lf 15638257865))) (node (node (lf 92919001391241) (lf 3309933) (lf 92919001391241) (lf 92919001391241)) (node (lf 1368207) (lf 7822284257551779889168) (lf 1368207) (lf 1368207)) (node (lf 114912858316945) (lf 9371846814931498893376) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194319) (lf 1153019371074240532) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 918841536568459288) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825524759) (lf 8265060162915189489688) (lf 3825524759) (lf 3825524759)) (node (lf 6510288921) (lf 936823494854443016) (lf 6510288921) (lf 6510288921)) (node (lf 17249001717) (lf 1071971067906097208) (lf 17249001717) (lf 17249001717))) (node (node (lf 10330428896601853558792) (lf 123156845822019) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 55531042086981) (lf 9371900839435329765406) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345375905) (lf 1071972720797663268) (lf 141302345375905) (lf 141302345375905)) (lf 141303419248833))) (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 1144052856904466556) (lf 11342766215) (lf 11342766215)) (node (lf 130306155323533) (lf 1135020367338766414) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 882793497290637324) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 1417361) (lf 9372026932528314974224) (lf 1417361) (lf 1417361)) (node (lf 132506252353681) (lf 8855446067257749012544) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 936842191719497770) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697043081) (lf 810737553727979550) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953443865) (lf 774711505487986718) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 1062965519932293132) (lf 2056413) (lf 2056413)) (lf 2072827)) (node (node (lf 253979) (lf 1008905283517022260) (lf 253979) (lf 253979)) (node (lf 8412670172895966150788) (lf 1144008874627416104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 134154579509304) (lf 1925351) (lf 1925351)) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 15637749927) (lf 7822131135164449013776) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465358) (lf 8265006135112823734324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 1153035863212032012) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 8264898033328603856920) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 9298086866831360507980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 1044949473497514064) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704425491) (lf 1135014319085289502) (lf 5704425491) (lf 5704425491)) (node (lf 4362592287) (lf 1080958479173025822) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 936830091924209684) (lf 8389402717) (lf 8389402717)) (lf 1153060609204256988)) (node (node (lf 10551960982613777367054) (lf 954868685058244672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 9298059825442386935848) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 720652915320127496) (lf 7315693605) (lf 7315693605)) (lf 3522841))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 13745036271623) (lf 13745036271623)) (node (lf 1925291) (lf 1008900884195442704) (lf 1925291) (lf 1925291)) (node (lf 62128917192783) (lf 8265096207105371308084) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 8707800029585975410702) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9731956871) (lf 918841536031588368) (lf 9731956871) (lf 9731956871)) (node (lf 7852171301) (lf 7600869289869380583448) (lf 7852171301) (lf 7852171301)) (node (lf 974871) (lf 9298239993616737894484) (lf 974871) (lf 974871)) (node (lf 16980549813) (lf 936838887815708708) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087049461892) (lf 1144021519011135528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926223028280) (lf 8265006123018195828766) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 127558315409512) (lf 778319) (lf 778319)) (lf 17249067261)) (node (node (lf 123705863905425) (lf 927851487487967304) (lf 123705863905425) (lf 123705863905425)) (node (lf 936859236700815496) (lf 900818893063913524) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449944167) (lf 1044923083607834632) (lf 7449944167) (lf 7449944167)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 1135023667417153620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928820162573) (lf 1080973873275338824) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 9002947931467330224136) (lf 15638241449) (lf 15638241449))) (node (node (lf 6198790635083801870468) (lf 3375473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1958031) (lf 9371810759746200797200) (lf 1958031) (lf 1958031)) (node (lf 132506252353743) (lf 8855355995265201438784) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 7674728321559367811092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225023080250851336) (lf 1008913529116033048) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7986470951) (lf 7822347312344609701912) (lf 7986470951) (lf 7986470951)) (node (lf 761883) (lf 1044957718224109576) (lf 761883) (lf 761883)) (node (lf 140753999134952) (lf 8560226103384309628990) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10330573028832560988168) (lf 138550009159804) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747322053) (lf 9298239963929923944478) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564843680) (lf 1044957720237375526) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 7084234350616960499728) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132676) (lf 1135023665873649748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 140748226920460) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 1974441) (lf 6641539518842936737816) (lf 1974441) (lf 1974441)) (node (lf 8855446076609906966672) (lf 9372026958916594040896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177961) (lf 129753110380600) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715081) (lf 878307491057238046) (lf 10805715081) (lf 10805715081)) (node (lf 104465551409306) (lf 7822176178857304195102) (lf 104465551409306) (lf 104465551409306)) (node (lf 2056415) (lf 87970460360718) (lf 2056415) (lf 2056415)) (lf 2056435)) (node (node (lf 10671579275) (lf 1135006073083625524) (lf 10671579275) (lf 10671579275)) (node (lf 5302181895) (lf 8855247895680004816936) (lf 5302181895) (lf 5302181895)) (node (lf 1925283) (lf 140752455188542) (lf 1925283) (lf 1925283)) (lf 3375377))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 15637749897) (lf 9371657637358869921808) (lf 15637749897) (lf 15637749897)) (node (lf 8191291231262545068174) (lf 7822320306140008218676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 1153055654421626892) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891648401540) (lf 878285499884830736) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 810742501127651352) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 9371900864724097204300) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 140751448309840) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5704425477) (lf 864783498371137576) (lf 5704425477) (lf 5704425477)) (node (lf 1581247) (lf 7379508364282998194206) (lf 1581247) (lf 1581247)) (node (lf 761941) (lf 122606553661476) (lf 761941) (lf 761941)) (lf 14093884496544365527102)) (node (node (lf 8191075032088930599054) (lf 1008913531800387648) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877828) (lf 7822347321140702724136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 1152998479547695112) (lf 15906709733) (lf 15906709733)) (lf 3522845))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119232770189) (lf 7084360451406527102992) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 8855446060660679245876) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574823) (lf 738678309751390228) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13892722831) (lf 1080971122617221136) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573461) (lf 9297969744653746339864) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728663) (lf 9372026976508780085344) (lf 1728663) (lf 1728663)) (node (lf 139104664461525) (lf 8560226089090658467876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 204823) (lf 105564660326464) (lf 204823) (lf 204823)) (node (lf 140750441922720) (lf 7822320294045380313118) (lf 140750441922720) (lf 140750441922720)) (node (lf 1827023) (lf 130856850292846) (lf 1827023) (lf 1827023)) (lf 17249067233)) (node (node (lf 1008894837821472912) (lf 1135017070347386952) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663051) (lf 1008905284121002036) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 140748226887688) (lf 6912794663) (lf 6912794663)) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 1135030264486920288) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344237589254090412032012) (lf 954875282731991116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789159081) (lf 1153055654153191432) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040419471) (lf 9298086833846011674640) (lf 16040419471) (lf 16040419471)) (node (lf 132505178579145) (lf 8265069192104676802624) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 1153051256911921172) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520417992841) (lf 1144003925751349272) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362543157) (lf 9298113859841822457880) (lf 4362543157) (lf 4362543157)) (node (lf 679963) (lf 950340894631034892) (lf 679963) (lf 679963)) (node (lf 17181868264) (lf 1153052359242137662) (lf 17181868264) (lf 17181868264))) (node (node (lf 88520954929289) (lf 864790088797028387) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111478853765) (lf 864785697729937448) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 950367284923760682) (lf 942187) (lf 942187)) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 8855121781696298680336) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 1144037462198173792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 7674701295563557027852) (lf 1941613) (lf 1941613))) (node (node (lf 1140957189) (lf 3441021) (lf 1140957189) (lf 1140957189)) (node (lf 11611218065) (lf 8264852997332330070040) (lf 11611218065) (lf 11611218065)) (node (lf 942163) (lf 8265060189303468556360) (lf 942163) (lf 942163)) (node (lf 17248952553) (lf 936853186835775550) (lf 17248952553) (lf 17248952553))) (node (node (lf 7674566190327676371080) (lf 954852741804097566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137450900242586) (lf 9371702681051725103134) (lf 137450900242586) (lf 137450900242586)) (node (lf 1728667) (lf 950352989393338382) (lf 1728667) (lf 1728667)) (lf 8389566573)) (node (node (lf 221205) (lf 900825489529700416) (lf 221205) (lf 221205)) (node (lf 13490512007) (lf 7527136365566029725736) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 140751649931332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 163834346430498) (lf 8264898028930557345808) (lf 163834346430498) (lf 163834346430498)) (node (lf 1712209) (lf 7600977391653600460852) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 801728704132038670) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 17043571204103) (lf 878288798419763216) (lf 17043571204103) (lf 17043571204103)) (node (lf 7852171315) (lf 927836091439497240) (lf 7852171315) (lf 7852171315)) (node (lf 1098995421161226388) (lf 9372081008709192351820) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936101521842143284) (lf 140753327358060) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117110136283283) (lf 927848736896958504) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114341567) (lf 8264952079822667284510) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 122606956314666) (lf 15101305045) (lf 15101305045)) (lf 141304358985967)) (node (node (lf 8191210140077751713934) (lf 1080971125838446656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147973) (lf 9298113868637915480104) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 7231790284410349322248) (lf 16443613413) (lf 16443613413)) (lf 3473695))) (node (node (node (lf 84122371432583) (lf 3309923) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218125) (lf 7822230214356251344912) (lf 15906218125) (lf 15906218125)) (node (lf 62127843418129) (lf 9372026952319524274228) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584176538450182222) (lf 855771900063236116) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671480967) (lf 878288798956634136) (lf 10671480967) (lf 10671480967)) (node (lf 134152566751380) (lf 7600923333064909127704) (lf 134152566751380) (lf 134152566751380)) (node (lf 2023623) (lf 1004380791356112904) (lf 2023623) (lf 2023623)) (node (lf 9298262528114529304756) (lf 140748628885542) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10268893331) (lf 112161730093132) (lf 10268893331) (lf 10268893331)) (node (lf 1614019) (lf 8265060166213724373022) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 17181597856) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249050849)) (node (node (lf 1008911880453030032) (lf 954875284275494988) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99740291179273090748661770) (lf 900825490133680192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 1153012773199069192) (lf 15638257831) (lf 15638257831)) (lf 3359031)))) (node (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1135039055815114819) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886871749) (lf 1144026467081896012) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 7231790286609372577804) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3424627) (lf 2885787659) (lf 2885787659)) (node (lf 16040583311) (lf 9371900831738748370960) (lf 16040583311) (lf 16040583311)) (node (lf 132505178579089) (lf 8265096213702441074752) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792662171728) (lf 140748495519780) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 114909770817679) (lf 94568940027934) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362543129) (lf 9371954879332323426328) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 122604942196748) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833451) (lf 1153052360450097232) (lf 8523833451) (lf 8523833451))) (node (node (lf 84122707067016) (lf 918833285130780707) (lf 84122707067016) (lf 84122707067016)) (node (lf 8412670172896167502018) (lf 954857690277511208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1098994318964588586) (lf 1925349) (lf 1925349)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 3440975) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 774706006990241808) (lf 57727112224777) (lf 57727112224777)) (node (lf 43435743043599) (lf 7379562419573154644020) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429734148749317144652) (lf 1153029266142167052) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174817449) (lf 774711505085333528) (lf 16174817449) (lf 16174817449)) (node (lf 1990867) (lf 9298113886230101524552) (lf 1990867) (lf 1990867)) (node (lf 8255348851) (lf 936856485370658884) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 12013707411) (lf 12013707411)) (node (lf 1024065) (lf 918828892587393054) (lf 1024065) (lf 1024065)) (node (lf 9224371956932425629850) (lf 122606285127700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1153060609606975724)) (node (node (lf 1302559) (lf 927847081589604387) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 8855301938875533361192) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 140753059438696) (lf 7047258181) (lf 7047258181)) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 1417387) (lf 900814493138354192) (lf 1417387) (lf 1417387)) (node (lf 44535523155985) (lf 9371864822732938641460) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127393965) (lf 140748226936846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87420906365067) (lf 878300893047848976) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 1135001674298916888) (lf 31339638464533) (lf 31339638464533)) (node (lf 974931) (lf 9372081009808703979598) (lf 974931) (lf 974931)) (node (lf 139104664576213) (lf 1153012775078117412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 1080971124227833896) (lf 117110136283269) (lf 117110136283269)) (node (lf 17114325151) (lf 7379562407478526738462) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 122608701145156) (lf 16980353237) (lf 16980353237)) (lf 9445881521099733975230)) (node (node (lf 106113677910161) (lf 1135014321366990912) (lf 106113677910161) (lf 106113677910161)) (node (lf 114912455598217) (lf 9371954888128416448552) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 738678308946083848) (lf 16443547813) (lf 16443547813)) (lf 3227941))) (node (node (node (lf 110510650499205) (lf 3309929) (lf 110510650499205) (lf 110510650499205)) (node (lf 1564843) (lf 9371756716550672252944) (lf 1564843) (lf 1564843)) (node (lf 62128917192721) (lf 7822320312737077985344) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058063) (lf 1071944682177413140) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600770206283894702214) (lf 864780748853870616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825623063) (lf 9298023787849274884120) (lf 3825623063) (lf 3825623063)) (node (lf 6510288981) (lf 1004393985495842824) (lf 6510288981) (lf 6510288981)) (node (lf 2089207) (lf 1153055656971763762) (lf 2089207) (lf 2089207))) (node (node (lf 10671546503) (lf 116559776604244) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 9298086841542593069086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 122606552809508) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304224555201)) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 1008911881190768704) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 140746615619592) (lf 62129453998121) (lf 62129453998121)) (lf 3244349))))) (node (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 10773132748219717271556) (lf 1144027568137027662) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 42336231399437) (lf 927851485944463432) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 8560226073697495678984) (lf 15638257833) (lf 15638257833))) (node (node (lf 110511187435657) (lf 3342701) (lf 110511187435657) (lf 110511187435657)) (node (lf 1958055) (lf 8265006115321614434320) (lf 1958055) (lf 1958055)) (node (lf 123709085573321) (lf 7600977398250670227520) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 855765297222058004) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1224988445433233416) (lf 927848735823216664) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7986421799) (lf 8855355973274968883224) (lf 7986421799) (lf 7986421799)) (node (lf 5973286937) (lf 950373879711924232) (lf 5973286937) (lf 5973286937)) (node (lf 16577896681) (lf 140751447654456) (lf 16577896681) (lf 16577896681))) (node (node (lf 10330573011789929414664) (lf 123158389948512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 8855446048566051340318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 140752454975524) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9482770506746634698944))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 15503515783) (lf 5829855753602429288464) (lf 15503515783) (lf 15503515783)) (node (lf 130306960629957) (lf 1144027566593523790) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 936836692819181580) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 1974445) (lf 9372080975723843518480) (lf 1974445) (lf 1974445)) (node (lf 8855446076609906966728) (lf 9298167925027583557696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194345) (lf 140748898172970) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 810734798842003486) (lf 10805715085) (lf 10805715085)) (node (lf 11511056563710483300376) (lf 6641584558137745408030) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810587) (lf 1098994316951322636) (lf 1810587) (lf 1810587)) (lf 17114816755)) (node (node (lf 221203) (lf 1008913530995081268) (lf 221203) (lf 221203)) (node (lf 1630279) (lf 7084360464600666636328) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 17181696056) (lf 1892547) (lf 1892547)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 11342749833) (lf 8264852992934283558928) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929432590) (lf 8855301945472603127860) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639757) (lf 1153049057351761932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918813498284261508) (lf 107215269134371) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 8855193843688383250456) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 8265096220299510841420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 1062963872007028816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3556974613) (lf 1144021518340046878) (lf 3556974613) (lf 3556974613)) (node (lf 8523358271) (lf 1135001674701570078) (lf 8523358271) (lf 8523358271)) (node (lf 794717) (lf 1062965520469164052) (lf 794717) (lf 794717)) (lf 2089087)) (node (node (lf 86441664369572064459407374) (lf 954870336271843392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57730333745221) (lf 7822338313941447966760) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 630578718380752904) (lf 7852564549) (lf 7852564549)) (lf 3375389))) (node (node (node (lf 13745036271621) (lf 3473761) (lf 13745036271621) (lf 13745036271621)) (node (lf 11611234469) (lf 1080958478233501712) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412305) (lf 8855392017465150701620) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007367613317292) (lf 8781587005880947834894) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113809185431687) (lf 954852740864573456) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852171285) (lf 7822230218754297856024) (lf 7852171285) (lf 7852171285)) (node (lf 103367511432038938879508502) (lf 9372026969911710318676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 1098968476816965668) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087250813060) (lf 98967590559796) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575585) (lf 8855301933377975222302) (lf 12953575585) (lf 12953575585)) (node (lf 1040479) (lf 129756533358700) (lf 1040479) (lf 1040479)) (lf 141304359002353)) (node (node (lf 123708011454617) (lf 954873085252239432) (lf 123708011454617) (lf 123708011454617)) (node (lf 1044945627757707400) (lf 918833291573428276) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047274535) (lf 1062937482117349384) (lf 7047274535) (lf 7047274535)) (lf 3211559)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 1144030866671910996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625468997) (lf 1135017068803883080) (lf 59929625468997) (lf 59929625468997)) (node (lf 128108474212521) (lf 1153035862943596552) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379382255801213173892) (lf 3408241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819194023) (lf 7822320286348798918672) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573265) (lf 9298077853035035983936) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718439) (lf 8781532965983954173972) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023080250834952) (lf 1080953530968047640) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11437512784544570687510) (lf 9298086838244058185752) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 778315) (lf 1071972718918615048) (lf 778315) (lf 778315)) (node (lf 17181884660) (lf 8781587032269226901566) (lf 17181884660) (lf 17181884660))) (node (node (lf 10330573028832560971784) (lf 138551552737404) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 125907840344261) (lf 9372026940224896368670) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 140752454991910) (lf 843877) (lf 843877)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 7526956208386795044880) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 1144030865128407124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 1153011673955860492) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581201) (lf 7084261376612771282968) (lf 1581201) (lf 1581201)) (node (lf 8855446076609906933904) (lf 9372081002112122585152) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347153) (lf 130852622024760) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114909770817673) (lf 900827138461597726) (lf 114909770817673) (lf 114909770817673)) (node (lf 137451705614506) (lf 8264898036627138740254) (lf 137451705614506) (lf 137451705614506)) (node (lf 1826971) (lf 116009215311886) (lf 1826971) (lf 1826971)) (lf 2056427)) (node (node (lf 1302683) (lf 1135014320561684532) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 9297969753449839362088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 950373883738456132) (lf 1990851) (lf 1990851)) (lf 3408145))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 774711504548462608) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125297806) (lf 8855337974269622157364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 8781316789903305113614) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 711647908310794256) (lf 1171471) (lf 1171471)) (node (lf 3825639475) (lf 864785696656195608) (lf 3825639475) (lf 3825639475)) (node (lf 1098999269653364932) (lf 8855446073854818779212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329169461) (lf 1062977066146562152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704687637) (lf 878307491728326696) (lf 5704687637) (lf 5704687637)) (node (lf 12953575583) (lf 7527082316872943042590) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 116009618112550) (lf 8389369933) (lf 8389369933)) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104918) (lf 1080969471201902627) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135164195684672269221896) (lf 9298086847040151207976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 7674485120582419595272) (lf 16443580645) (lf 16443580645)) (lf 3359007))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125925) (lf 7379508356586416799760) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388905489) (lf 9298167918430513791028) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574799) (lf 747685509006147604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671480971) (lf 1135014318145765392) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 9371756720948718764056) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827015) (lf 9372081019704308629600) (lf 1827015) (lf 1827015)) (node (lf 139104664461493) (lf 1153052357497307172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 188435) (lf 105564659540032) (lf 188435) (lf 188435)) (node (lf 1597507) (lf 9298059819944828796958) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 134154579869812) (lf 2089183) (lf 2089183)) (lf 17249067201)) (node (node (lf 1008911880453079192) (lf 1144024269602144328) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302231115) (lf 1080962878159061044) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 7674584199774221926408) (lf 16040927463) (lf 16040927463)) (lf 3195179)))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 1144037463741677664) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827885064449117683724) (lf 1008918478260535372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638012073) (lf 720654015100207116) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454317793767399556) (lf 3506545) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819161231) (lf 8265096187314162008080) (lf 12819161231) (lf 12819161231)) (node (lf 114912724066449) (lf 8855365002464456196160) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974385) (lf 1153052356423565332) (lf 1974385) (lf 1974385))) (node (node (lf 9731956873) (lf 1144021517937393688) (lf 9731956873) (lf 9731956873)) (node (lf 3825639465) (lf 9371900836136794882072) (lf 3825639465) (lf 3825639465)) (node (lf 1007691) (lf 116009215295500) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 1153035866970128452) (lf 2056315) (lf 2056315))) (node (node (lf 88520954912905) (lf 864790095440904244) (lf 88520954912905) (lf 88520954912905)) (node (lf 125907571875973) (lf 900814494748966952) (lf 125907571875973) (lf 125907571875973)) (node (lf 942115) (lf 1044951123436044330) (lf 942115) (lf 942115)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 9297843639466133225488) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 1135039059036438640) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930661) (lf 1153025967607234572) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5167521805) (lf 3506557) (lf 5167521805) (lf 5167521805)) (node (lf 16174653609) (lf 8855148807692109463576) (lf 16174653609) (lf 16174653609)) (node (lf 679955) (lf 8855355999663247949896) (lf 679955) (lf 679955)) (node (lf 16175145169) (lf 1044939577892864062) (lf 16175145169) (lf 16175145169))) (node (node (lf 82814444134824463330082835) (lf 954870333990141982) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1126004372394033306) (lf 810742501530304542) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056395) (lf 122605076414478) (lf 2056395) (lf 2056395)) (lf 14020088513050675347548)) (node (node (lf 221197) (lf 900827140743299136) (lf 221197) (lf 221197)) (node (lf 15503843527) (lf 7600923341861002149928) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 1044951125986181200) (lf 1876069) (lf 1876069)) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 1342130965958639626) (lf 9297915697060171284496) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535523156041) (lf 7822338320538517733428) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 87970460139534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43431850270727) (lf 878294295977984016) (lf 43431850270727) (lf 43431850270727)) (node (lf 3825639461) (lf 954857689203769368) (lf 3825639461) (lf 3825639461)) (node (lf 729159) (lf 8855392031758801862734) (lf 729159) (lf 729159)) (node (lf 16980549875) (lf 140753461575790) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516071190661) (lf 954870334661230632) (lf 99516071190661) (lf 99516071190661)) (node (lf 140200686117023) (lf 8855247890182446678046) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 14966587448) (lf 15101305037) (lf 15101305037)) (lf 141304358953199)) (node (node (lf 88521357598865) (lf 1135012667535654947) (lf 88521357598865) (lf 88521357598865)) (node (lf 110514274869385) (lf 9371900844932887904296) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 7674512142180183867400) (lf 15906676933) (lf 15906676933)) (lf 3490079))) (node (node (node (lf 92919001325703) (lf 3342691) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 8264952072126085890064) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 9372080995515052818484) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 936836693356052500) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113810124955783) (lf 878294296514854936) (lf 113810124955783) (lf 113810124955783)) (node (lf 134152566636692) (lf 7822284261949826400280) (lf 134152566636692) (lf 134152566636692)) (node (lf 1630359) (lf 116009215262728) (lf 1630359) (lf 1630359)) (node (lf 2023543) (lf 1153029267886997542) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 112163273670732) (lf 10671562903) (lf 10671562903)) (node (lf 1630403) (lf 9298077834343338311710) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 17181696160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249050817)) (node (node (lf 303139) (lf 1008918479804039244) (lf 303139) (lf 303139)) (node (lf 13893214411) (lf 918839888643194944) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 7674611221371986198536) (lf 16040911047) (lf 16040911047)) (lf 3424567)))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1135039060579942512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 954876382243618894) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 1153002877862707212) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885804043) (lf 3506547) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176328683662) (lf 8855446040869469945872) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353737) (lf 8855392024062220468288) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662138960) (lf 936839992696242214) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14026940559) (lf 94568603738142) (lf 14026940559) (lf 14026940559)) (node (lf 3825541145) (lf 9298239960631389061144) (lf 3825541145) (lf 3825541145)) (node (lf 1827037) (lf 1004407179904008204) (lf 1827037) (lf 1827037)) (node (lf 17114833147) (lf 1153052362329145452) (lf 17114833147) (lf 17114833147))) (node (node (lf 87971199107208) (lf 918833290969448500) (lf 87971199107208) (lf 87971199107208)) (node (lf 7822338331541218279556) (lf 1008900885806055464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 122608297689144) (lf 1990885) (lf 1990885)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 6641539514444890226704) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197523471) (lf 7527136372163099492404) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429788191944845590604) (lf 8560226075896518934540) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174620817) (lf 7084306412609045069848) (lf 16174620817) (lf 16174620817)) (node (lf 1728659) (lf 9298167929425630068808) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 1062957274937262148) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 1134993975837745182) (lf 12013756563) (lf 12013756563)) (node (lf 1024053) (lf 927836091842150430) (lf 1024053) (lf 1024053)) (node (lf 1810525) (lf 950349691261059092) (lf 1810525) (lf 1810525)) (lf 1153060609606975708)) (node (node (lf 10551960965571011592206) (lf 927847087293972544) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259987013) (lf 9298023796645367906344) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1099008065611399276) (lf 7047258149) (lf 7047258149)) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 918828891647868944) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412361) (lf 7822347327737772490804) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 7674584203072756809742) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 1144008873553674264) (lf 64325255864357) (lf 64325255864357)) (node (lf 778263) (lf 8855446078252865290324) (lf 778263) (lf 778263)) (node (lf 139104664576181) (lf 801730897383931940) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810731505810817156) (lf 1134999473395925027) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114325151) (lf 7527136360068471586846) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 116012436684880) (lf 16980353229) (lf 16980353229)) (lf 9445881521099197104318)) (node (node (lf 123705863954577) (lf 1144019869408149568) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595131529) (lf 9298239969427482083368) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 87970057486344) (lf 15369543845) (lf 15369543845)) (lf 3260709))) (node (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400975) (lf 7379562399781945344016) (lf 1400975) (lf 1400975)) (node (lf 114912858317001) (lf 8265042170506912530496) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194343) (lf 1098966279941685268) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 878307490654584856) (lf 1187857) (lf 1187857)) (node (lf 4228325415) (lf 9371810764144247308312) (lf 4228325415) (lf 4228325415)) (node (lf 5973385289) (lf 950352988990685192) (lf 5973385289) (lf 5973385289)) (node (lf 2023655) (lf 140750239547448) (lf 2023655) (lf 2023655))) (node (node (lf 711652314142883974) (lf 116561320181844) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 55530505183301) (lf 8265096195010743402526) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345474257) (lf 1004407181514620964) (lf 141302345474257) (lf 141302345474257)) (lf 17248952545)) (node (node (lf 1368227) (lf 954876381639639118) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 1080969475228827712) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040680) (lf 7674701293364533772296) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p36831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18641de83e507120ddc2608f3b0de90e2e1b880991bde1f6c015820b045621fc409861f0f3210441c58697070e38341de8f118b9e1862322c09904f217d40ff80991bde1914383c2e51c1919162e88375059a02646f786c30c8916de16680991bde16dc2e285c90b9638247068e030d860dd4322cf3b0dea133478843d58bea07fc04c8def03ee341c685820f040e16dc2e285c90b9608ac7048e0d1c061b0c1ba85b50c8a186438383d500ba08a27d4c2f91bf53e963ed80991bde00ac2df820b047637ea7bec0451ef93e8e3618f249f4318943304f9f836606c400e4f99869a0cb23d3c8ad0f4d34262af873e9a0b07ec129478d8fe21e347cc48a58c46382a3c4c7890005228e0d88330852307e4111830900a237fc1488dce9113229c441488786ea10ae21583a48f37109c20e853c8e8b1e6c3e2473d8e7a14943a2487986ea0e9243bc5ef0c311fa640c879d911622923ccc61f03f602742088f9f0c791e5e3cb88868f2322ac3f2478f83fa011c2ef821c871717041b8802d08220e2c367863e8f1b1e3c3f4478b8b321e5c43b46bd8c3e095233ac65f0b2b189c314853c878f0b6c6fd430583fa1774361821f00120b2a055c8790bfd02666fd80ab1bae0b6404c42198fce22b43f74099843202640fd8304813302ac6eb8fa30432090c7ce8e03078e383426185c703fa1654003809904361764704827b1bee187c12d87ed0f16228439a86d48b2b02ac7d1821904863e7470183c71c1a07f42ca803f043617647048dd70986171c01883710e6a1b54452879110320e2c6f18403024e031a2cac0ab1f410f1e10c82430156375c7d181fd0bba3eaa182c27b1bed08660558dd71f520c1470685dd1be63e8c6fd81fd043e0bac10c4307855a0ac45ca43059be602ac7d181fd060a381c12485d3043600fc7d043059f4637ec17f8dff03f2179c11a83050e621cd47048e0f0bb21ac4330861b0c5637dc1448dcf013e3e643f3878d0fde095a182cdfb046a179c2dd80ab1bae165430083bd11461b54450878b0fca37ec2dd80ab1bae08d42f385950c020ef445186d5114a1e4440c85ff060e0c1417f86c91f4a103c1e38e02881f0dd402385df07410f1e0558dd7077a228c7d18dfb046a16ec3648d091a0a341c1b8837b00620f1c1df838b09ce213c428879d0f32218441e88bf09aa19d4704840f0aea30b47078775185119d6444886f0d2e179c2dd81f91a121764331861b0c4a18ac2cc8e0b1bee1af47cc874b0cea0fbc2214faf8512373a7d2c0ab1bae100c7d28e0306e200c41c54fa58156341c1ba80470bbe3eb41d148a38982130c701888186ea011c2ef83a28b2b16ec0558dd710f61e3444088a30daa1b4c26084c30b2a380c1ba80470bbe0e942018fa50c7e38227d2c42b1f493eb62ad84d29f57086c7d4c03f1f4b06e46e54fa19f42372a21bc8ab0fd90966315866281573e8c6fd81fd008602ac70485d90436087c12182e91be6086617d8df8815737ec05582e91bf20bec6f982f9050637fa055c2591b96010c7d181fd043e08642ef8635055603140668015015605942ad842c84b310dc12c8df700863e8c6fd82e91bf23e947d48f9c9f4b37e405886351f4637ec0fe8e03086210447d2821b1f53090c17d8df29f4b3e8c6fd85d30426381c5cc823504f637ca12cc09d04b210de05880431f4637ec0fe821f0bbe17747018e0d08223e92218c4370a4610c27d2c6350e6a0b6c5f88be70abe10da7d1c1fd04e2372c7d18fa51c06177c7d482a104393ea61398e0904e2372c1338df7013a3e8412cc2cd0c3e07ec17482ef1bf238342e087350d7e09643f6878b11421b4a7d2c2711b96099c6fb809d04e6382430f81fb0b8610447d282590fda1e2c43f863f03721cd46eb82ef1c193e9e45388169f4b09c46e582731c1210442e182671bee3e8c04e861f03f607f4150821d0bba383439a863f1f3f3e7c43f4fa380863e860dc8dd69f3f1e2c3f682589f3b07f402385df04353e6e45387dc90e71e3c43985988ccf15542c446658cca16743334f9983f601441114f978f5a3e5645d87ce9f27139c3e988a910a13e466f78f1185c6375a783cf0706c63c42413c895104d3e3e2b584a10b113e362b584b909f53e2e2b5877f0b153e262b5848107ee11327c3c56d1ead0f561ea84fa9f0b0cd47c1c72f0e5a16d27c0cf4303aa3dfe0d6801c9efb0dd426685db074918be317862d0a793d9e7b387869ef7218c7bcc8b310893dde0d680ae9eeb153426381bb1ee7211c7b8c8a90f953dbe2a381bb0aee3db63e488b310c53dae1f784149ed30ffc2294f6789f614f47b2c6ff0df61c8c2da4f638ade13ec3a9853c9ec3056c0ce44df89ca137c3a54f5f8ada0ec41fb847f08993d763928f5b84ba0cca7acc56b090e3d5e1d884509eab0ec42b5848708993d4e395875e9ea315ac24985570b0d3d3e39287429e9b0fdc2164f4b852a0cca7a4c7cf11761eea7a3c74b1e8b1f5c318c86b11850cbe318853c865b0cbc29d832c9e8705ec0d581d49e83191c32b85b49e7f11d405b810a9e7b15a40d28f329e77192432c85b49e7306bc0e74f3789ea3cd604583e69e670d147974f318ac613f42a085789e5f05c40e04f2d8ac611f4282857c9e5711cc794c5050ae9029e05380ab0a793c9e0fd82549e4b04f4165420b83ee082a791c03d018d) (ReplayFast.packedGroup 6 0x1ac1d48cf3031a400627387bb1176213a7ffc2c506613ff6402880d117621ac3e78869038214342bc4ffb8eea3ed45cf850b1f5d0a5e14b88b89ff315c41ac8f389fef15c47fac35905253fce238846b174218445cb4fcb9f961f3a7f8c7290e4e16d2065c01501953f8625e87270d8d026604c8351172902667f080989fdf15bc395835d0ec53eb625c8fac9fdb0e9c27d4feb8972134a7f4c38d099d3f9e25c84ce9fcb21ac43440998c621bf4386856f067a2e8c395873f0e7a1d6c2af86250d4602627a4cf4903113f8e2e88f189fc31d941474fdf8ade0d7c04bc6830ec1025604a8005012d3f762b7835f0eb93f6e2ac873e8f8718243e14f2b8a7e15642af8b9f1e562e627ecc4db0af13e8e34987628c6318c47d18b949faf1b643738fd58d121a3c2da4fd38db61ba42da4fd18d061d6a7e7c76b0dfa15bc36b86e10e3e3f3a318c63106a22e927e7c75b1f9b19dc33d85b48fdf159c3f74fcb917621823f7c57910c222ec3e788b90fdd3ece2b58e0c972706b406e81cc8c6318c45ca8fb317261b9414748a58a0212cc4524fb38c620ce45ca4dfb90d221ac4064d0b8c221c4a683c34d06d918c63188b251f662e7425985670d9215340d28d0b1a0e2e7c2b583290f0637ec5d1858b0e32155c5cc836d06863cbc3e787d1117622cc3e3884310b206ec2658fc9880e1472683c631164a3ecc5ce8d07029e2e4c3728fc517453f1e4308fb7917622e2683cfb31a0e2e72685c631164a3ecc5ce86c91f6e342c5d14fb78ace3edc5cf8fc58e323cc47e1c861117622e47da4fb7834a1534259856b03d237ec0f38a4f157a14040b584c9108a211c45988a90fa21ef43e581bf1f82061a685c631164a06947d98b9d0a9a12cc2b386c90dca2e4c0a78d0b173e07a40f38a4f157a14040b584c9108a211c45988a90fa21ef43e581bf1f6e3f0608081ba9a171b945c9814f1a0f153425986c91a1518c67d98b9d09661b243188fa3172a07840ec8b9f157a150427e81491a0d3efe3928fbb8abe19443a04fa3867a2e8c37283391725372e2b386f9068e1d2a318c5711f662e743648fa30c622e8c372832917262e7c0a78dca9f7306bc2b88f39066205ec16546319f7215c41498abd1f762e5437c81af03a21c647d98b9d01f62e6c1b685670f061e045cf8ba11e6219bc43486310e913ef64308f309f770c741a38ea89f730d3c19e8b949f6f063416c81869f6b159c37c834b0e953ece3718ba30dd60cfc5c94faf8a0a15e27d4cb97071a2e62706c5551c193e8e2a5854117462e7c7c8c56b06513c9e1d883e89c1f22cc4584e0d8f06162a704c0b700d63712703c6651bff02dc31d8e289bf71e0c2a684b30286052455e81e70b16066c0d0858d0aae13e4031845517321c4c2fd83e1172e13fc1be84c507a637e64228df79166208a6f9c8a9108d37be2a68dcb8966342e27e8d0789923dec79848a589920624445c84511661ef23f7c1c109ca1d2a3f6c35b0eb90d4639586fd0ade1dbc1a8875c8fcf211445987d08fcb05dc0cd47c38dfa15bc30185b50e5219dc3ad470781b20432333c4b90dce18bc2da45938dae1b842da459190d61f5a1c5c8b30f910ca62ac87750b150c26031810c85bb1f3c14bc8bb10090a4e0bb8f38852315ac333428f867a2e8a12fc55d09a5095637e82538dd61c3a104c55b071a1342066c25f0b69032643587c281331734331405d813237fc02e8fa91bf10266064805d1bf202646f781f7041237cc1478299052e37dc7058dcf0b1e1fc445387dd0199082602e8df9013237bc16882091bee02641848dee841301746fc82931c1617ac14887e511561f6c02e8df9013237bc066c2d107150176066805d1bf602646f783291bee0b5c383838a819b0174064cdfb013237bc11682831be5017e0648007019901762c88dff04a637ec10180991bde341c685820906c62e5417f823b1be6381c2fa822900be017427d87091c1d08266ff8dfb04120bfc6f942098456164c6fb8dfb040602646f781f7048a381c2df82871c16188c12a87f1114e1f7410482cd05ba0b7c6eb8fa31c19164e7c88dfa8b23378c1b58e0e88571bf438842539bf6094c7c88df684a737ec04c8def05ae094c6f9822d1e4e0c261e38fae84a737ec04c8def05ae07dc215823b1c0e0a141418dcf1bfe027c1b182530fda22ac3fd83090682372c13a8e090e6a383c3858e0c885737ec04c8def05ae0e2c3ed88ab0fda0a1c215458f8c46095a1c5c0991bde07dc1c543c780a207dc1e382230b1e164c10488a504ad0f1e0fb87e50fce22ac45687db0fde08242c88256871708241c582070b8a38341e38e088fff222c3ff4fb18e3e1cfa12bc09f04ad3eae2aa84d29f4b185c3884f9184f609f46f98f2785fe37fa452c4370fb5206e42f881a8f331e443ed47078fb622ac3f680991bde07dc14588a504a9191630f863e8b6f0ed400e44cd86e2130c1c4442b9c160f563118f26878f175404c8def003e00cc017802b1c06375c6e58375099a10aa1c5c1f70b920b9410443098fb602646f7802b03ee0e2c6f9830907aa081a184c38b1be637fc1668099078e38341848df904061b0c7928f9087ab08b46fd438b90261f6c12880991bde00ac0588dff03fe3e9470385f51f5237e41ea82cd0b6e082c3228e03071638243838e0304561b0c35685cd06e2)) (q (ReplayFast.packedGroup 6 0x21847989023067223ec56b8acd0dc6157482c84d29ff706bc79cc5711e723fec0ea506f8e4a06bc199857102ee09fc0ea506d86722962828c2c720a1418e40283648faf14048044317897215743eb40dd82ee15c40eb81cd033e066c06e9062846f026459c823706b20c5c18f8ace862f1c940d783330ae205dc0ea80ad066225b44b88099062e2f8c37282c701ea0074835c157033a00e417b50678c9a1904805423786b206bc04c8bfd0ae2151c2b38237159e05b4282906703ea296c0e8806901f606345fc87bf08ce22a44328f28a0cf05b42b8856701d2075427690130286051c0a48be317f61b9412f42378df21c940d78331058a02642b885470ace05dc14981d503ae033c52d80fb17f2119c2bd886111761fd441c82370622138c22384430cde0fbc83342378a8e159c233857b10da20443db886910d6225c0678237021602dc5fb906517fe19bc34f50698dca40aa833cbff17ee41963b98fbaa0c7054403d506186722fca11bc0cf046e0434233905f81f62fe282ec4b90fad3d1e2b38f469ee3154405b87bf1ee206ea82dc6c90e7d41660ae81550039415e05b81baa0ab0fdc29e505385ee3e7426a5051833a055c00e4ba38ac6151438c8ba29e8f3d1c0e0504f8a4a149c198504d83820b7616e8364a097021c0cf407b80f601d400e504989660df4262504786fa3daa822c8bb0fe9410e344903ca0830ea481fc8bb109e139a81ec7010e0616d26fdcdfb06c940ee28d8fb4a07315ac24f8586901f20444075037918220fe44a883ea06b18ec819c0b7083140c6035818ca05f1bc4816c55d0e7d40260a481889fe7017c7a5c0b71c593cae2b4834b1fe5383605b8e28974b0fdc2254ba38e963f1c2bc4ba19e963fba5cfc77d15792e662b8835d1e712c963b48abd8ab2162a3ebc15b09a515d628184770ae918c625e853c860f11e4147c06b00b9026604c8ba50ace0a3c5cc8307173e078459281a506963cbc3eb886b118618c45d18a4f8e323ed24a4c5570932161a318c099174a159c5cc8631051e0c1c5cf878303c22c940d2834b1e5e1f3c45d886103d2293c4a48abd1e56400a5cbc609172e16d2183c307051e0dac5cc4b9b8a660cca183c5731732252418381ed055e0a3a183c6310a8e252455e828f06c202645d285670ae23ebc43088bb11721c3c27c86f71c1a2e8c38c874b0e920d0c0d781d501f62e6c337830717413f2627181869c1b13e42b8834f035e1c940ea8b9d84fe0cca5ccc949157a0a3c04c8ba50ace402459281a5205a2e7c2b587831c1a162c1948b9d0a7e155c5d184b3029214045cc871906963cbc3e787d1117622cc3e3884310b206ec7e484c6a05b252455e9009164a05ac0d28099174a159c2a38faf10c222ec3e7834b038140a62fd8710a04f01ac0c35009851e18c48048b9f0f063aa4387500992922af41478099174a159c2a38faf10c222ec45c90090f021ddc5d08ba30e3215c42b386f90e961d241a1866f173606bc07d81d0a0130a3c803c35306d93f0e1be8ebc972f1904391873a92930a3c04c8ba50ace25243c187810eee2e7c5d08ba30a8e1c645cb81d903c62c94527847d1f8615ea5cbc099174a0a3c4a4877717461c642b39007164a06941a58b96a00f0a3c0bb8b958ae22e524a4c099174a159c8038b25069606944a48ba31fe71c645cbd0091e5d25268038b25034a18c404c8ba506961c5414785671e5e1f3c45d88611292079c0f18b9f149e151c4a58b970c222e8423e857a9297140c23c8576929302645d28567200e2c940d286310e1e0d2c2788f2f0f9e22ec44686fb0e2a17c42fd894912960ca45cf873d0c6a3d043568b9917423fcc35050078c621c3c14781d91d5313c427c8b95869e3ce2147cb95200e3aa48149027157a0c740b6828f01322e942b386310eea2e7c809814302922e74815c4b904bd40a604c8ba5172a0d1c37c8ea9200e159c5928f3d0f9e1f5c45d886b10c2230c7da874f0a161c645d187750ee62e7c0f88ba10af619bc23b847117362e5c5cc80ed1ebd409e04c8ba5068e1be40ed81d702ee2e7c5278547067a2e8c3b98ba1035e15c42b3847d0af6218445d88b90e9e19bc5cd8359204b03ec0ea50238a8e3eba7fdc0e903e93f66402880d117621ac3e788691fb207027d4c5270a761d0a754d007172a02645d28567068e3ea455e831d1d520d645928f3d0f9e1f5c19e88bb10d62e8c43088c31ff53ea68038b9501322e942b386311fee2c9479e87cf0fae22ec435886111863ed4285871917461dd43b98b9f17423cc42bd8b9d08ee11c425c8fa89f5712e47d550219f5e05ac43681c10fb320443ec501f8aae126c2c45007972a18c480f9007173d407e80f8b9501322e942b99023157a07bc1a3831d2041408e5ca828f0c621c3c2758547172a1c5404c8ba50ace408c5928f3d0f9e22ec4308f310af215ec5ce85031fe63ea62ae8fa9099d408e318870f0df61c542f8901f03ae25244a5873d0b9a16d432082c2a0430d6477f501f972a0a3c5ca8eb3203e0c7455e501f8c621c5438784f90be2067c39e85cd0d5a0b0c80ec0870c31406e29d873ea0330b9477150178fa6405618787f791521fda809c5470a0a3ebc0c4901190ca403e45487bea01b1b3c452500b8dfe1bec2da50099e8a3ed2803c33d174640162ac90038e4a1cfa679c0b70a0e) (q (ReplayFast.packedGroup 6 0xfb4092910110ff05dc0eb819d14b6213e031810e824b2fd45ff8477034235dc7668e2d024a43521d5c3ab18061f7637e876b21f90eae5fe8099015a2fd456784ff1802154c2b1857910da20443db88651152209443188b31162211443088bb1172226c42b884f0d2e25ac4b787190fba0eac36482932202158c75842938e32158c7e286f916721d2c2b8829287571c6427f84b30aa613242628737036a0e041be851d0c3a18f443f88ab10de1be43a582f906021b0427383ab0b311f760568c010e322ff45fa84ff0aa6158c2bc886d10221edc43288a9104a218445d88b90fba1b2444191010ac62fd404c8eb18ae205dc0eb81af14b611e40368ba50bf61c4437b874b06860754067810c974b13fc1e883d3074e13841d4837d0e922fe45fb866909062e92441c7190ac6355c7e286f916721d2c149c34305251f760568c010e322ff404c84ff0aa6158c2bc886d10221edc43188b31162211443088bb10ae1a5c259896b12da13242628737067e06d40dc8143029a0e041be8be30a3a187431e8883114e1f741078eb12206296c0f8847900da04242b88177035e033c1ac81d4a207075c880cfc516713ac67588e2103423a643748035043543fe37e87c38e1e1c4c36d87c2a1fb15bc3f6c72b0fd943ee364870e9bf337e41e650238ac6408a87cc16902d62e6459c50f7a11a116c5fc50f58ba20e72879c177173143c62b18578a1df3dac5fc50ed8aae120421650eb8ad6076c14950e98ad205ac0e0502d8dc640b214bc29706c9439e39187210b69439645488248d471dcc3518714a0cf1b9483347c58f8a0f3c408882a8f9b20443e650818ab2420280dc5272035438e0378a5c9fa31d9c38f8fd0a1c315ac2ac87790b15437e45d856711721d2a55ec56b15793f462b78fd0a1bb0c8c5f150db8ee61c7c2b786fd1fa14366372870ea1af11f4281806d0bfa0f44086869f074e0ea4067866909f62fe42988452a1ab2ffc52d847d0ae62fd4257850300da17f41e8810d0d3e0e9c067866908a51fbe3f784db09b23d1a869c143029e41bc5fd50d18dca1c523fac7f514b5433e05b8e26a19b03ac5fc4f578c6a1d02194c57101f63d5a16ec4b3098d08de2b8855903b6162a056c0ad037a0b742b58559046e1dd419481eb0266161a865c339159943262678fe90726198a863c56b0b16161c862c4a503d541b60a488a4846f0b742b5832903ca08dc056906d058543062f98618a0db15642b587750b0e0ca40f2818f091a126483690c1218722ec3e78f3ca1831eb419c8be917ce036483d504d8ad2413285fc88d0d3d42ee41288a90f6108de16e85590ad602b40de809921762b3c0b587750652063c0f5858717c61284252832317ea2ffc28385fd217e423c11b50bf959e15ac2c5858703d61154250848f17ea2fe403790bd87520f4285dc2dd0ab215ac05680990eea0ca42c381e514b60b0c22a85692072123424c8bf517f22fdc03680d907520fbc05b8109088642e641c87aca16f40e416150578aa2415a448c8a9112142d60f28f8ea14b0d1484e42dd815a42940d2856901320c6c799834505b942ce0fe82f2a16309ec19950af8e2617cc27d50ad8ade1bf43ad86a30e1942ae3b290a98dfa1c3a833c77320cd42960568bfd034a15a439290a511761f3c85150a7810e0b0a852c54710c215e42bd8f310a062fec5fa86e30aba3fa48168bf70ee611c45ff50a38ad242547978c030686097a850c55f0aba2fdc1be8bfaa13f11c423b846517ee2fd47af8bf88d670bcc35982f48f27000c42f8792a13b151c0d290218ad2408218bc6f1062d426e0b58188a1330ce45f746a38d461cf284bca6b016e307284ac56906963cba82dc72520b5424e2da82c90d8d4246259814309911fd65fb805f016e11cc71346b38086086a056c0ad0ab21acc59c8775031e1fd2847c8270f8142360768f54a11721ac425508990221eda359c56b0652077c39286b30585421e80787b08d6715643ba856b0b0e1acc3a050858f7620e645d8838831f1c94372873e830b063c26d8184a107077c52d50818ef240e27fac56b03b63fd283fcfb7111941be25c906ea0fb119c2a3856307de41ec3d687b31176225441c88670886135c2bb4fe989723fa283dc0b708ba042a104c4b90411224e44a8892a0ef13e438750698abe194439d46038dfe180c38643bb89f61c3430883baa0a305b480940ad815a3fee392835b04bd134e392835d04bd0c961c984ce84bf15bc3b286fd0eb908de0c48143028e05245f1906917f502b611b8b491806026461a80ad15be0c942a3856302da134c1ac8ffb09da404c0a1814904be30ba269c6c90dca1b8c5f98c2f028e2292056cc0302ee06bc2b885470ac626444c9872506b20a4c0ea83310666075c06780ad14d603d407d8c2708ce15ec43688110f6e043419c806320a22fca11bc099046e134c5a1856706360d1c2a39077168a0d94406886b10d215ec798857508e22d0459d8b3d20f312e4371855d1fd141de490891d0ee60ce459b90758dca419e39e90670e1d41be371825e8feb0ce459b44d38e4a06bc1ac8331058a0264269831b068e1be48378ad902da0c3c3fa88bb100a0d1c839c09920e30c6c1b244d381320c6c269430986120672269c725035e0cc416282030666159c83782631ff605a4276817d068e1be418787f51176) (ReplayFast.packedGroup 6 0x15bc37e87ec899f155425c870b0e12133c7c685d1218106d62b88b92824b02b4600809917f604940da83a517fe1f2456785790eda300c3db8585108d212e031837b07c9211e38c85670a020c7c0b686f920121eec45d88b9149e1d2459c86690cde0ca45fc4817863e05b4452457997f61f2456780ad024a06d41d28c01013215e416181df1672069440b86c90e1e1bf4422cf2b1805205e0b581490aa60c7c45248118c6a10c23e7ced318011f2609281b5074a22443dbc0ad024a06d41d28bff180218f45fb8665058618ec7c784a10a4643dc76343a592e21dfc3088949093e1c5438984f507c60fa42ed803b074918f62b58557092616222bcc125036a131c2b5858d09420b0a263c56b0efe127c2c641b597f602645fe81b5159e0524149c563063e41420dac0ad18022fec0928bfd09fa158c2a9896d12e215e443088bb0f9e0a4c2638143029e2f8c0da856f0dfa18f43db86c90e2218143058ff10f922ce40f881a5010e06740b484ed03820d0c3b1868921251f260eb82c28f6f04945fe8563015a30045fd84fd0aa615e414984c7028618f45ff886d10221edc43188b3108a12cc262837b0f9207c4043819d09ee04cc1f247c98286075c52d847d037221fa31ed0a7034106d6263814317fe2ff427e8c010aa6158c2bc886d10221edc601861d028606e40da8f2b1672075c43f847d14b518760cd81772201131e5ff8bfd09fa30042a985630af221a4435889710c622cc4228861117622e43e784b309921b2444186fd0e2217ec2028b3921e6075c7f78a5b0cd211f434f44058e5615bc2b181a502e23cbc0df83430e6a033c3b1909f1d610a4e5fe80ad18022fec09284fd0aa6158c2bc8863116622c442288611176215c1de896d12de25c434b86110526131c0a1814f17c61f243b58c030e321014364871109f213ac27886f7033a2e8c043808100f20d0c0f88f81035e03bc00e82c7028110160a684fd0ac612cc2a984c50e6e06d42e1851d080a18741c3863d1112205a3e4c4c7029e2f8c0a1861109fa154c2b1857910da20443db886311662114259896d12e21c4c38a90ff09f213c427a86f70d92300c7e2819d1746131459c8063010e020403c834306f6296c7c083e30372033c22a8108898f184427e85530ac615e443688110f6e218c459884510c222ec45c84b312da25c426484c70d920dec38a87110ed613e427884f50dee300c1f383e31746293c0318087010201e422a849506862ce452d8f8117ee0eae06780b702110a4e0928611015a30045fd82930286066c27c81770e262ce47e283aa8527049430880ad18022fec27e85530ac615e443188b3108a218445d88b90966132436482930e2a0eae3b58c02824b2fec5fa84ff096602b46008553013204944238acf029201bc1d58bff0bfa212c45b88b30f92211442c84c706f60df45fb85571bee1db42c28c030ace1c647d781a51672077c1614faf8a3a06ec1f680b1085d37de2ab856b0b0e126c16148b790461ef40c384e302d60f4459c847b2105212e04c8bf517fe17f42b58bfb180225c46fb8bf7203e0b0a1d5c77f12920eac1be8bf6875701bc27f84b3098e211445987bd0755211e5fd812517ea02b46008099108e212c448c1e50585212e5fd809917ea02b46008125108e2ffc2fe856b09fe25c445b884b1f5e1db460188911bef100c31d837d0cca3b3c87a8ebe90972fd46008bfb108e2ffc45b85fd09fe12cc2a98df70eda300c38c884b0992050c0cd8177204b2ce47f1c1a51e5522465fb8557203e162452d848100da2fe41d4866f07a21a7c412c891104920de43588369f5f30043648bff0ad62fd42c590fb0e2a155c37f8bf70cca186431d837d1fc522de2b5845508da16242ab8bf6909717f42b58845109622cc4358823116e1cdc31d8bf70aae407c2c48a5b090201b485e8bf89da70cfc5f14df797fe15ac5fa8bfb180225c42c5855717ee199431d837d1d9e3b4c75f85cf0739211e2a9877f1bee079452d806d12922fdc02f837d08de02dc42388a910663dac722848d17f1211e27f84b3104a211c1e984c50bf63e8e3648714929315ac4a44df78efe15ac27f8f8b0b1a155c22a84a5091a2fdc52d8bf906fa01b405b87bf87523dac1e78df7106104965fa8bfd024a026403781490ac602b460085531f5e219445487bf07570c7c0c24125815a30045fa8bfd159e0eac5ff855309fe43c443688110f6e2194454882510d221ac44b8861117622e43e78477013217f42b18125110615bc37e872b21aa3e8c81250d78cd21cd434d50d58e5615bc8799025967206940b881c106861cd43b18eb18cd21a6a441cc0117fa2ffc2b18c030f0e1c6487d84f909e21bdc3a5874906860d2c3378b3917f206bc8124125815a30045fa8bfd159e0eac5ff855309fe43c443188b310da20443db886511522094422886111761f3c23b80990bfa158c25984c90286053c5f181250dfa1cac75888829f4705dc0eb90d714b53ac637e856f028625b44b881b9036a21fc59c817103820d0c3b186890d1e3f4c17b87111137174c30c48838e5615bc0d0819b21e6018c0b48b3907a206940e083a906863e8c5fc41259802154c5fa84ff17fa2ffc87888631166211425984c9028621b440887b710ca22a4412886910d6225c43088bb10ae11dc2b18c030f0e1c640dc81b50a3a)))) (q (q (ReplayFast.packedGroup 6 0x2fd404c806f015a30042a9811508aa133c71fc4a517fa252e18f8f2e899f04540978acf07762fd4283809900de02b46008553024a2ffc2fe84cf10460dec86088a788aa156c24d889517fa403c432901e904711541e9882321ca20b4432857717fa126c2478fae899f02645ff85fd08aa2b3c283806f015a30042a9858517fa407c43290e507a2138c18f8f28822b2b3c1dd8bf5024a02b46008115099e229c4568bfd03de117c2358bf917ee03ac1fb844f0cd21a046018719204621847db88a8914f133c08a8acf07762fd40568c010ed61dfc6018bfd03de1c64811845f08d621845fc8bf71f6e03ac1fb844f0cd222a2267cacf07762fd404c812d099d22567f3889509a1227e3758be290eb0e9c27083a90e922fe43348450899f01bc02e411581322b3c1dd8bf500de04945ff8875022a0484267846108da11dc5fc8bf717fa3e242ad83f700b643bc21744cf877602645678bf500de21d40908125099e22b45fe88a71c89133e1dd8099159e2fd40378875024a02b444f870b099e024c01b803b09a9133e38484b900ae016c26784fb0ade1e1a44fc09907762fd45ff85fd159e01bc43a81211c7e02b4600894b113e2ff27b3c037007613427b1c05b09f5252e56788a7013121d65fa8bff024a02b402e846108da2fe443a8bf691570e647f348758ab60fdc093811b086610bc22783991f410eee0568c010aa62b3c1dd887508aa128c24b84a117fe2fdc3328bfd0c76407c4338893026222ac45dc5fb0d4122ae6f380991d9e08fc756487587762b3c1598874913b08247f4889582861bac86e818490eb04941488bfd015a30042a98bff2046218c433882d112621d444a8bff08e2427c5fb81110cc122565ff8c01112a2fdc332863b1d8d2256091866090eb0a445fe889510ea3b3244ac47108ca2fdc5fc838d07620f9243ac0991bc621d487a8894877702b4600855301322b3c1dd84550946122c24b84a117fe2fe45fb8bfd07de18ec80f8863105a229c20c43bb824a02b444e88ad03de15c4455812d0c2212e4600897107d2420c27b84f507660ed41dd88b38dd63b4a455c125113a22b40f78bfd015a30045ff88ab201204843308bf70cca429a456c5550b0d22ae5ff80ad1802154c0928acf17fa07bc804902310c6219c416889310ea17ec350863b024e19845fb489d85662272454c6f90e91229e0dc8292913b04b444e46618ab60e347f48431085e17541fc8660913b22740568c01113f1db40ef9025180522765ff80ad1802154c0928acf17fa07bc804902310c6219c416889310ea17ec44ac70b1fd22fdc31d86a090eb0fac841837b071a3eba438cf631ecd199e36c86668f871dac3e1486f8aca424a435c4b92191133e3bf84ce90bf158c809485d8ac63ff242dc5631fb121662b88f8090a712cc7ba46bd8ac63dba12bc563129507e60fc82568afb07ec35e41c38ad2070a1c4c5630af9088e0fc822284b707ec12d438786e20e1a107c371071107de0fb820e8887159422144c989661322262c4b30989132e25984ca8af7158c2bd474b8ace1d2a0e3c569038d06fe2b481be838b15a40e2474d8ace1d323a4c5670e911d462b387508893159422444478aca111a220c565088111162b28444841b07dc106420783ee081a428c86b10a11ee643587b88f6b21ac3da482990d620a23d0c8a70f4120d64568852902b22b440a4831912a20d23d9c8950f651b0645486c0903b22a440e47eb91521faa40fc8b3103d04de4598136905b22cc4184803917620b23cac8030f290ebe42f83ae8f47217c3d14599915616623c4c8ab0f111b0644e86c090af227c360459990de166242ac8750b31214e43885988a3b216c28e485190ba1472416c8570a39207e42c851c89cf214c273481d90a2139a3dcc85509cd0fd641683f4875f20741d74795903e0eba09bc7b9026d000e3ca80028aeb158c2ba50f782e207062b481c0a03f14142bbc5630aed3fa62ad8fe88e9f159c3a74f338ad23cca192c55d06493f862b5901e964b15bc5924b9f8ad62e7a2c7c1fb0b1d0c1617583049ea715bc7a94f698ada3da210fc1fd043d08760fe821c873b0dd41ce43a386ea0e8a363c4bd0d8d050625f8140843707f410d422983fe08a22c5c56b0b1516262b585888b0f15ac2c344d18972134226ac4b909a910061bc8400873f0dd41cf43a186ea0e82226c56d089916362b5858c889f15b4227444b8ada112a228c56d08a1114e2b684528ec715bc3b1475b8ade1d6a3afc56f0ebd0b2e10182ca9e4b080c79241d38ae2074a0e6c5710399073e2b881ce83a315c40e8475d8ade1d723b0c56f0ec1097e38f825e8e031c047f04f438ae23d0a87ac5fb047a0fac7ce8e9aa1df00ec04950cd800e03f25cbc70f0e2a180c37d8b9683ab15c40ea40978ade0d0c04b50c197ee199431d8e12a16f11c4853c63b1e35424e0df85190885420e1d8848b07d1414e33290518c763b52804c465219a427a7d7cbf717f218ec1f784129e5f05b4794c5050ac606348088f289d630fdc2194df78c221c325c9c035011922e622a8495091243bc5fb48b1825e0252448c49707c90c9625c86ed06492226320903c90ff04942aa90b690d315b41d884fa908f1b2438847b7824a12e43db8be30dd6056c82947ed8336068427c80630e221f262fd83d28f6f02b419f8c008af3) (ReplayFast.packedGroup 6 0x2fd403584550a0e211c2468bf909322fdc05b87bf06f60df45fd8fe722cf1bac3e75165828613428b1c5370869453642383a5113a127c0fa51438076023a89ec6e707263f9a7eec71f1fb922de8a187d6908f211c8a683a5227a16142c08115116e2fec83786e31fce011438a91538c2e18341d048b7913a296c4238bf7227a02dc2a8914d074a16142c0856b159e052445b871309d645843e581bb03461c948a95161959e14046f98fa3099122de89e8acf0292140444e8a5b108e2fdc05b8bff074a115408a85fb0c2e2fd4035837d229622da423d14d074a44f42c28581108e2fec8adc6e31fce3516210873c908f2b3c89e9115074a124c5fa848117f20ea42b28507113a296c03584b31a8a1bdc0b688469a8b44f42a68acf222a0e942498bf5113a296c03585851a8a2ffa8acc0d910dd453660083a5227a16145ff889d14b645345fb866500be453e31d9158a29b456c5fa913d074a12045fc83a9159e141c44e8a5b00d630042c2858117fe11548a78bfb0f9e1bac1298fe70dee1bf41bd8c03079e1c64337914ca29f456c5fa913d074a12045fc83a90aca2b3c88a8c010aa6141c44e8a5b00d616145ff84b3229e300c38c866f1a8a1bdc3a488bf02da20726a2c5070e1e1c4c36485fb1a8a13228a7d13d229e0e942c286fd22bf0d7c8aec72b0eb9456e1d2913d09262fdc6008bff0c7619942c2889d14b6017c8acc0b71c91455e41f87d4a26f15c489b91558e4a14f289bc4ed226d454e3a0873f0a7a17543148662a1231b2484851518e321d228a7c89d03d50e9689e9123074945363a48fb71041452e2a8838b105a06ec28c84148c1f183c43c51498a2e1d228a3c51b0e9540ee13183328107020c1ca83e48cc33e547db84cfa07642521d2c89d14b644f4267866117ee02dc02f91470aaa160c722846f074a2fd28a3d13d223e133a423d001030d19862ab911e899f44f444e8a5b159e2ffc0f58661099e2fd4035847b108e01726a2cf79116d211e2ab8c01159e44542c3876d18061c645678bf50a0e227452d806b02da1be442381871a8a1eec01b8fb7011e1d2c02b80550686417e0d781d490eb00dc04748478ace141c0b686f9030e1eec7db903f0752417c43a466197fe296c5fb847517fe300452d8bf700be199405b863b1c81133e600889d022a2b3c7a891150eda300c4238bfb099e19841048fe9018a1bac8a2c01502bd211e2a98115159e140425985670c2e05b437c884700c6061c3dd87bd207e3de41d382dd06f60f8a423c4b30c2e211c1f48843074e40fa8a1c7451189133e0418395099d450601a842ea27f1f4c41e886e911f20b4447869ca2430d2c8908fb4a27b22740fa513ba0de1b8c0a18fe7030e0dec27183cea273033c89bc35903a944d630190e70e7d44ce1d38446a25f1bdc37e912ea2631c54388876b0dee44be5d18c02a2531b24894512d87f610ba41ac3a9088517fe2ff883510f5211e26783e906f613d442384c4a25700ec1cf512986f61312893c3f90a7944963bf858ca247156488e5121918616440e2511f8efe161a88ec7750b0d446e0b581a5037d44662a390f1034a445e4308f95037d02260448617210544560a48bfb0ab63b3a889c2dd22233de443190f0a21f0df416e8413221b20c4424510b8cde134c601510985ba3de443185769bf315241be8df905b9214642888c2a20f05ec00e51058e321d2a881c63b0d3944062ed83a0a1ff05b40c350f58cd243be1fb844aa1bb14642214f7b8aee3dec26450d782f60502864c40f05ed430631a873c9c7f15440a487d706fa38fa853cf7905b9428e3c98854a13f0ebc42a50938ba20e82812c6990881404e4458186a0130634807886507113ff638f875a9fb30fbc2204faf8a8e407a7d0c7151fce3fac3068f2e9f03428c84a871f18053dd67f38feb02ba0e827b7c6eb0dc61f3a797c04507413b3e0a18147113e3faa71fc88b05b9377e30b8ddd87ce13d438848a7a1ae3fba44ec2ab022922563378440899f185c1f543bb8ba20e7208ac125022a296c1dd84cf08aa0a445fe84790fea11f42338bf5071a2ffc5fc861110470ec41f144cf87760264567811514b601a40568c010aa604942678823113a2fd404a889517ee017c05b8dc4912b141c2ad849909062ff45fc901f07522194872900f079e0dec44a489d94b601a424f849517fa2fdc80f887f816e21b4844810e899f0eec04c8acf022a296c03480ad1802154c09282911bc62ff404a901f0fea404444e43bb822a04940fa84cf08aa0eea267c125022a07d42aa8099159e296c03480ad1802154c267858510fe2fd42838823093212345fb8bf9016e1efc1bd8dde9047045416144cf824a04541ddc8ad0efe0b0a08ac0ad1802154c04c8acf07762fd403784cf08aa38fc2678115159e0eec5fa8507013201bc0568c010aa604945ff85fd10460dec4538bf70cca18ec7678ddd17fa15542c5870b1fcd37760568acf013230042a983bb17ea01bc26784551295133e08a83bb17ea02b4600812505222ff4267846b17ee156c6ee8ddf91663f9a6eec115024a0a445fe83bb17ea133c22f8bf908d62fdc1fb847717fe0264567806f1f3a0e6c6ef8ddd1bd9377e049805500b611326eecddd1bbe08ec35a8de4899f0454092829117fa026456783bb17ea01bc0568c010aa6252a08acacf0776)) (q (ReplayFast.packedGroup 6 0x15d44308f951f1604948cc8b3902ee067c03b8037232a03ec0e681ad02760072885c6690cde300c87dc7650e3e435637e875a9f172ffc5fd85410aea21847ca81072332220e3f28b388c3b2ffc5fe8bfb0a821ec45fa857510c63de44308fb7080a13f4083861d167205dc0cd8143099243cc441461d97fa1ec45fa8bff08ee10146008bfb0a8215d443088631ef213f44538a5b020e219c4498f950ac644bc30e814309923e2c87d85fb21aa1e1a30ec1a509fa44bc083819b0c3a05a460190f722321cac1a180d90ec61a4c5fc48a785560492202cbfb0f622fd45fe84fd17fe11dc2a0857710c63de48c6814305ba0df45fb8107032e219c44988611f2a101485091991672075c45383f701f606bc89b48a797fa2fd45ff8477095e2fe402e910b07921a7a202cbfb17fa15043d88bf517fe11dc27e857710c63de48c681430992219c44988611f6e3e546008f8b0bf6220c37e8405114e2ce271cc0b71c7146360838125233602140f8807700fe06548c6896d12e2465c8cacbfd0f622fd45ff847717f613f42a0857710c220e44b6897117f20ea48858447019e46528cdd18d17fa1ec45fa8bff17f6041c8cd80ff03e205dc0ce519d81f607528cdc47709fa15042bb88611f2a041c52d81d7167246660d28f80a31f13dc0ce518d824a041c4b68971231a0654042807f00ee07c48c78bf9232f03ec8cac35910b1464e37c9104a31f2ff45ff8c010f622fd423b8bfb09fa15042bb88611f6e20e44b689710752463c60191918e3222a633788a8a31f1bf41ae8fef10b219a40678446a31b041c0ce918d02ee03fc0f8518d820e30045fd8bfd09fa296c0eb8b39034a0cfc5f18bff0f622fd423b85410aee219c44988611f2a25b44b8912f033a05a40e083431f8a300c39587630cd21a3c3448fd32252462e2fd869ea31318342da486f87520364437517d87ee114a8bdc5df10f145ce27b817707d2128c0f8512f8dfa44bc1a58c02a2df13e40cf5161907e219a89dc177033d44562718442a1f311647ec47b197fa2fec09281070116150427e861721e2218c7bc87b10286132416e90478d920dec6ef486f82e221ba45dc63511753f263378447088a138c7d7c519037d3e2e36491289d9f0dec16e48479f6e20e438c866f0e92138422347b1908e06721d2c68f0d12164a08ac6250cc5041e1d281070f6204548708c00959f02dc1be87be822b1ec408383a5022a2fec44ec2910aaa1ae42c541158aa63b3c5fa8acf02921ec4083889d14b60e9408a86131f1644943bf855708aa12348b08bf717f220cc05b90469d9f1ec408383a5098d1ec608383a5113a296c5ff87b108f611d45fa863d17ed1ec608383a51f221ec23fac38b03751ec65ff8107074a30043d885570c7a2fd43fa8bfb052212045fc83a9074a041c2c58acf0a0e227452d806b1d9e1db48ba8c0316721c647d781870f7620e47db81af22f93ebe0b68ace8feb2b3c25983a5020e18f45fa85070aae16242c584810eda2fe460183a90f9319bc38c87b8820f041c5fd87f50f9204543b986130dc61c523fac7f51801227e03381088feb2b3c44e8a5b17fa1f24282917b1f5e2194807889f17ea01ac87f8acf113a296c5fe8bf500d6041c5fd87c9022a184c7d7886d21120e9488a81471d9e2fdc3fa805f17c6148c05b84a90dd638b408487110d52033c45cc4f508a5227e567889d14b62ff43e4850522f63ebc432900f10c620b40838bfb11723f245fb8e0706f60cfc44f90f89173041c5fd87c917fa151c1d2889d14b62b3c0a19115028e2fdc3fa8be3016e1bac45c837b09a91f260838bfb0f921574567889d14b62ff45ff847d1f5e219443185050dc63b3c7f3837b1c0e2fdc7f48bf500d644ea703c0b722951f26567889d14b62ff45ff847d18021ec47e48bf500d6041c5fd855b0a8e141470387c906f63f9a7e4c10717f63fa4703c10711662fea3d8cc0117fe227452d83a517ee017c703410797fa3f248b78acf0292151c44e8a5b074a04543b9861322c21ec44328faf04ae11542338bf50fea2fe4328855f07623d7c1fb843307d2033c0588063020d45be5678bfd0a0a05242a3889d14b62ffc23e8faf10c63de416e837b09921b24432900f21f22fd403590fea1f32b3c08a8ddf00c643fa7e4cacf02922ff42a3850518023f248bd8faf10c63de426490f9035e45bc59c50f9a2de45cc59c4fc9959e05245fe85470a0a227452d83a5022a2ffc23e8faf10c621947bc90e5201e1324364914d17ea01ac0c38fc921f217ec3c39160a30f14dc3a1518586f610528c1c83f11821d3a89dd0e5201e44ea8c0c6690e9145fe36484c8a2fb0ea433784470e9a033c1a181d08f73159c0b686f90f72230c3a4517b88aa227452d847908e6119c5fa8bf717f20ec41fb91798d0a112a8bbc441206e1d228bac16b01b2061c807913e8f932ff42bb8865225243943e45173874a045436486130e2a1dfc5fe91310e220d0c8b8c4f9039d45be08a86c90c261c543bf876b17fa45b67e28c02a027404c2645169a1ca0f3a7e4c3d307a2130c7e4514d8c2e44a638a87110dfa1e1a423c4f709f20f9c8948710874b227452d8acf074a1154423914d17ea01ac283916903ea160424c848d17ee2fe405b85510f7e0dec1be8bfb22d71b8c7f35169874a227460081f50b02154c5678a5b229a) (q (ReplayFast.packedGroup 6 0x2ffc08380ab03ca296c7f68bf700be02dc70f80ab049e2fec0a78be3221715640c74fed8156093c2ac81070b0e076c59c81a503ca296c7a8848117ea2fe406c8fec90df041c05581db1672079452d8f95107221ba7f6c3a9015615642c384552216111c42087d91f0121160558775049f093c8b388449edb176c1ce4f218c2a127c1f44bfd8c763922422c24f1802041c055812503b62ce40d28845015625b44b8876d0dfa1c4c303860d1fe21d6c19f8be30d123f4a127c107180202ac0ed8b39034a211408ec76d215102ce3b6884481570474055896d12e21edc059811d020e02ac5fe8c010a8a3c845fa850321e221847ca8fb7049e3d340cd4f619eda43c2790d16d180202cc08380ab01163d340d0496f82f20242459c0d91cb102ce05580b312e225b43db811c8c9b194432683a08f6f15743718b9687570294062424f820e05a427c8177049e2ce460181a503820d0c34182258e561d8a059cc0117fa15141128bf50a0643c44308fb7107245b408e8107015612e44b689710c2602cc601824f11661c4489884f10dfe44bc1a18b3903ae296c0d7847903aa033c07d8bf90752110c4b783ef17ee156c7f3853d07323e0a127c10702ee0eaa112d16d020e022c08e8615015645cc7b08ed283230ec4225411d820e02ac3db811d02b215743718fe71e4206441d085d71e9d06465ff8bfd020e02ac3db85471e422fd42ba886521ca11dc281811d0aba1b8c7f3837b015a05640a984b912da25c41cc824f16723dbc0c882249edf1c3c37d86ff1e8221c6873873a849f2ffc5fe85471e422fd42ba88611f2a466408e42258ae205dc0cf806300ee0f3c00e83a7035a0fec4384191820e02ac3db8159023a0c5c2ae86e31fce0e6410f8bff17fa151c7908bf50aea219487288611f2a11dc281837b015a12e40cb819123322ce42b882250bf61c247f683cc844b25b44b8824f06b2089414288589e43041c055811d0aba1b8c7f3837b0f6e02b45fe854702862ffc30b838d01161c445fb84f909ea11c40cf83e9026615ec52d8e959c0e218a3dbc0ab20de047608380ab18023d3408e42e18a2e106208ec1070f6e04745fe8bff180202ac8a68bf508ee44a45fb86650c763dbc7908e951e363c2438784b105c213e40428f6117c544a68cf8c00823b300408380ab023a3d360ad8ed2823b1e1c5fe8bff18021514083896d12e21edc8cb914d17ea140c23b857510c23e5441c811d0c3a06840cd8a5b00fe05a427b817702ea2ce400e91191e9a033c5fc86931ed104765ff8bfd180215148a68bf50aea219c449886521ca218c41684770a0602ac8d08bf70c763dbc7f584d52252148c1bd85fb0836104c1e6869b016e0fbc1d3866914b62fe4229811d0895468660080ab233f22cc7d6514d820e1edc0558f6f2299466e7f2857aa32f01dc0bc819c9113193444451958df61b1a8c6c041073d44de27c819a974b184c86847b18bb60e8a202c3a91fb102ae20287b117fa02ac5d29137180145662a084fd08d60df4884513981ce007289bc14317ea2fec2a084fd226e1b2437084c91ef2218c2bb845f08d62fe45fb86510abe179402283a2a26f1dcc09291118c261c525d2c14317f6150427e8ba521a7444426450a18746175c2194ba597f61b2409286131e621c4443184f91ef22e925cbc773172d2e965fd8541028613f426486c9020e25b44b886cf17c604940a881570c261c44898912f06862ce40d788a783aa1fb607780f5003902ae5fd87b117ea229c5fb837d17fa150427e846b0aee218c7bc84c50d92219487280ab0fda041a453c4050f622fd45fe90a1114e10145fe8bfb0a8213f42bb88631ef244dc2648ba50dca434c5f15137914e10143648ba58abe19443b987250e75229e05584050f622fd45fe8bfb0a8213f460088a717ee11ac1be857710c2218c7db8f79174a1312453c4050f622fd45fe88a7214311e452d82bf0249229e05584050f622ff45fd8c0117ea041c4538a5b110613f42a0857710c220e47ca8fc502e2300c3b58ecd09062fe47a6c3a922b12e96083896d12e21b3c5f1819b0f8605dc60183ab949e2ce2055c4050f622fd45fe8bfb0a8213f4798886310ca3de4872913714b611e41d580aa92df041c0bb83ed0a7244e422143bfa2c61d0a1d5c1070ee60efc1d5837b06fa42845fb86510bca2fe41d483d100c601b404c861312d7067427c87128bcb120c7a643ab8ee60f4c1d5806d0c2602621dfc7730bf643445f18fa321a613221d5d0d117c6434c16e40ab98022ff43d88bf5080a44dc52d847917f63cc4436908910ca43944318f7910c23edc2a084fd020e25b44b8916d0456184c0f88177033a018c03b807f0166300c055918d06b22fdc1d5885881671dac37e8712815715c423c8f3110ca43944308fb70d2e158c38c8ba50e320e041c1810702ee11e4798886d211221847db88630a8213f4259856312de25b44b58971077e0d6442c80cf021202cc8ca86c90e221bdc81f874902e605bc2f28789015546567bc81b909911f0e37e87c2a31b13141e786c9074e13841d4871117f21bf424183f70896300c3349150a2db1edc083513797f63cc44308f95020e075c59c91372332300289bc33f17c613f44b68971225e1f0c8b64f8b9f9615da30ec08503411016083861d080a2ff43d88bf517fe2fec2a0896d12e2) (ReplayFast.packedGroup 6 0x51c18c885e930b1ddc37289848f2b1e4c3ca4bff807e03124b9c5cd0e7922d618c8bf2822b1ddc38a873d0b9a1cf438f86fd0e7e1d6c2af8114914b021400186870a9a22d44b98ad9029205b481a86c90dca2ffc45250358d2e1ddc4c249738eee153434b8f3110c63de481a84c9028605240a78acd0dca0bdc39e85d912e540d63bb86970d9226164b9873d1303173438a49738e4a06bc1a7900306661cf42af8258916b0abc0f6485786a230d2346c3f705f303ec2294003a2ce02140018b4103ba30a45318ad72046218c41688611f6e30b423e855306a206bc1a78c2f0e321be43a486690cde307c07d81d509ee114c1f683f7206a3052001d167010a000c56c8add1556077417c8a288c6f0cfc56642f99e62218c41688611f6e153423e8351035e0d3c56f87190df21d24334866f15aa03ec0ea84f708a60fb41fb903515a5019631d8418804f0cfc5f64003a2ce1a1c0428003168630cc0ee8a6502da26144c081490a9a12cc3438351035e0d3c61a85670e321be4013868d0d92132480988431be6422c03580651f6e40fc45a874b0e921cdc17c866d0cd619bc31b8857213d009e34380268d1b0c7c04c8a6502da12cc34687bb1086061c03587bf18151a3637c85670d2e3edc81f8749074e19a43378c2101f611440ea845309f20fdc38886170961009e37c871902da062445287bb0d923edc3a4866f184203ec0ea84f90d19000e0a4854d010a408c43188651ef2403c26486c922e6000c534816d0526217c0c3809900d61efc6074003810a0d442a681492046218c7bc84c90d960b741c588610ac612cc00181bb0e6a1ccc4018407004d1e563358854804f05242a6902310c63de416e802d0992171c1b886c910ce224c432900f10c2158c259816d0526217c0c380990f7e45b423e806b0d3a30444b983870cda19ac2cc8812800706a40d3851b0292153481188631ef20b741b884c90d92219480788611f6e158c259816d0526217c0c38099004e1efc8b6806b00ca30444b980030df21d2481f866d0cde1e528b6ca6b22da29728b9c54d0292408c4318f7909921b2416e8865201e21842b184b303ba05b442f8187052602641a887bf16922cec8b6c6f9078240fa8b3c1bd03da456e1578084a29b455c223513186322292856c5230b0d42a63bd86e521521cf27e7c77b0e3e3f3c856512f86320622894cf31222b19844304b9380b22e4a854c6ad0e293fb601d88789f5f0de429e4f8180da04327abc86d211204327a6c6c920913c662a085769da71a042254ecf9f963cc2601cf450e9d300638f86fd0eb642ac38987410dc21b5c2f78be297ff0c645f64bfb86a22b7a5fcc4f903a91c9e3ae876116721c4c39487270bde173c2da4bf7830e01ac60744cf917e133a5facc2f099e2d025f1c6250b692ce63b790a8957b1a4c6124a5b90aa206c1c34a4f87ee0a34225497181b23ebc222488384ca0cca428c0d90211211606c8c268f9f03640df47bf80c6060c7678dde8d1b0dac38746878d0e2b5c2828c288d0f140427e8ad88c1f01a44a5440f8d1a1a1c2da424f8bae0e82092c75b0eba19a41a1840f088d041e00e81ad01e20732055c1a52129021612780ab1f22021460081071e9a0492192c1a503810496055824f1f221f3c0558085016715543758fea810b093c05580b3157a300476980850156093c08380b30b16155c5fb8abd180216345fd8157024a12942508bff0cca2fd41cf863b06fa3c62092c0ab049e162c2ab8bf71fe6296a042c0ab049e02cc2c58557010902ce12780ab1f2202cc5fb824f020e30041928b3902ee183c7698125020e05dc5fd85491106067c0da81ad00c6022c52d81cd17ea02dc23780f109fe0df43df8bf88c1f066c083432598023b4c5fd80b31802214409280ab020e055c1928bf90c1e2fd41cf8bf71802093c05588450efe2ffa422c37d0d2e18ec3328ebe8c1f121c04583b107ca183c1f44325834a2fdc1f78549096602ac192884492db036441a44c5898a443420d486f8a923dac88684c4906f20dc46148518166093c042cbf717f6041c09281a1010a022c03f8a5b00be2fd41cf80b706fa3892192c5690e32214452740b3849e02ac7c8824f020e300419280b3167205dc4378ed31107041c4b6897102a2055c00e812500ee067a437c10702ee093c0d680ef039902ce60080ab034a02ca422c76d1805103e42087d903850c966008bfb049e041c441824f015618f45fa85570b1212045fc83a90aca13fc25980ab0eda300c0b88a4f0df2207445f42df903e106438b8f56849f0c94055810703ca296c7c08bf7016e017c422824f10de0c5c5f185591c661b8c7f38e4d081e0b7c71743258156041c0f28a5b1f022fdc05b855100be21bc42288ad08aa093c18b8be30ab2076c59c81a5064a121c5fc80d907de3fb40a181bb0f8e3e5441c90cda22a06fa7f6c4d11c3e0e5410f82e31c5d3e0643780ab108a22b4127855922b53dbe1dc80f91f1121be055824f0ab2041c0ed8b3903ca296c5fd886f21021de45fa89490b0e2fdc02f848d016e0df45fc8e3d01b20e7c70c8005219921be7f68143020e02ac5fd854d03b62ce40d281e514b621144378bf7016e06ec3e38f951f02093a437c0ab049e15642c384550a9a25b44b88f5109022fd45fc84ff10de210c26486c90e7a195c7b74fed908a))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc20c88370e9147767f391dd1fd5478679d8740a3bf3fac7f3813d23bb01140af51db8a4a149c1994c038696300c05551d9895e082425648599e86475c0ea88590a720ee422651d789ee05f422691d587fe00728a7c451089e13dc29c81d4a08702dc71b4f7f807a010426840e5839e074c0e8817d1efd037e06f80e50039019623a806487e31d74821875e875f11e48a7404f8a220fbc1f8903f10aa013c1d751d38a0a43c28e8c7350831469e0ee91a6a39f14dc21651cd835e07428e5c4f707cd472676790f681cf0ee4073844c9f771dec7dd4fcb9f96407a8e3c6f91745073e0d5817b039d1b3e3678deea1a7150486950d78356435a8e2c4fd0a8e1f447ca838b1ef221840dd82dd081615da8e1c2d5061d47062af90c18cba1d0235ec4fd0a9a11cc05b85770d7a218c28c882d1ef2106486084c890fb1e8c43e51bf82da2fd28dec16d10bd46ee01a80c6a3730fbc22251b784ba0cb28dac725066146ce29b875ea36319bc3a751af83620b2a887c6c50595441e0be9106912b11b41f783a91129409623683ef204a443a8d6c0e903a146ae05b8e1aa353052428081a51e9146963b891a4a34f0d4c07481d2a34b162c8b8c5270a4a0d5c8b883570eb941062b29040a34712842c651a182923a02836c54d02da41b28cfc1a521d14666329873ca32f127c2c6517f81f60742425c3a7109545d61be8ec2908b052c42251738b52198a8b6d14d038d13162a4837d098944c61d491308e531ca43b151678086177410f46878d0e06227a4c16b1e9243a28a7c06b1e5144c60359174a25f142c8784fc78e9e3f1c2bb511d8be617c427d5019889a0a742254efd905a10624b9c5cf12e53bc677882d520313bc677e8ef0a1c71be484fd09f0aed437e0b68188a06b0df416e48458a9621127e7c09f1a093bf61688efc9e430d347ad4dc784ba0cd23dfc3b109120fa208ac47d0af5000e0428003022a1efa5fecf2b185d2fd60a3885e914b02dc71947bf856230aa15ec147225d04560018085022a078415e8adb15561efc56e8fcf114a2b7a567c0b706fa38f2452d08115a213fc2ac8569096605c405586f90fa620741d48ad5091a44723e1c6510bc91efe0b881a50ad21e142a684b312922b4c1a88adf0e320d2c05586f90fa21f4c2c8881f11860fb41f7875115aa19a4246844b074e0ec440e84ff15a10af6042811503c207a400190df057a1efa301d00f0fad0af684085590f0a14040f081e90a9a447c4a48455091a0af451e8b3b167a2cfc0358ace857b22942ac878503c2447c15e90350f9a1b243018715023a18243558991132621c23dfc0850f7e159c28081490a9a12cc3e186c90992210c5fa8a3d02da1be440b9013207e0264031806b074e3c8459d4bf58292153428084c90cc2210a3e1c7851292017c3e18a3d167a02dc38a86130c22026404a831f00d2371a3e1c78517e91efe3df90e30d922ff45a4891d12421f0a5fec7cd17f91efe0a4854d0f7e2d1c4228b368f7f05242a6816b06a21efc61d50e38f0a140438a8949023a184c3088c1d16920264608816b063e38fa86fc1e103d2299c5a287cd0d92437c61b85590efa400a86fc7cd0d92069408e8f2b1871427e86f88609f9f23e447d8fce82cf01a40c241638abe1944216400982ce00240b1500d81323f0603490e297f711cc05b86bc916b052442f4687a01e219479842bd969224744908fce822b000c04282bd022a0ac456d41158d0e0ac408a48578c220f8a422c16d0d9e44c208acc310292153479888631ef2132436482dd10ca403c4308567096605b437c829310be40fc0c3811501310af60428bfb00060af404247bf916a40345f942bd8f7e215c0a48293057a02623dfc351187104561e087bf1819000e0428003022a2b5c7e0877d0ab207845a081e914c625f44bf911d108a30bc05586f906961f4c2c8900f11861d3c0c7866f17d6307c0a38319090e06140358c089f8307845a08351185e06947958c2c822b021408a800298030c8c4c2c2a901311f360b581a50a0205242a690130992210c4268f950f9a3f040df411583c2261408a8aab18022b7c05585911186427a860c6c92181427e1a586f9034a05c43be85591e8e1d3c28b87170cde2b543a086350ab2153488e818f08aa121c2408acd15a22b4c0a7908b89fe443a600c985022a23ec47c8844822b078434b8115114a05243be85590a9a05b40c79003166e1b2489848a58a0205243be85590a9a069484a87d11ef245fc801411583c2045448e8921169221163be85591801045681a816b034a14040a4877d0ab215340f4911d022a229484b8c1d0376214c1be87c718223e542438845037d045612f811506861b243f3c1c10fce132281ac77d0ab207a446c88db180229aa4c2c1e1130a2aac0d28add1e562fea5fec35114d526160f081e9130a1404259878317ea2d1c38c8bfd0aae3d442c38b3b09022cfc33783a90f712ff651e8b470d2e199402f914f16792fd628081490a9a06945fa8bf783761f1c7ca909497eb06945fa816b016e3cac0558c1b0fa63d448078bf697eb3cac53449858a0205240f081e90d2e1e0c1a88c3b14d62d244528665212e017c5fe8c1c914b155c7a8858718221154240806b184e0ea48ba4003810a000c4528c290a8e2b5c343869721e221847ca8fb706a205b45fa898517d6) (ReplayFast.packedGroup 6 0x20e481245a588ea440a297c489104514b62aa84d089e702dc59e43698c0e46221b3c5ef0c5a16d2118c6eb05e9081611e8710825b142c28d9020824f01042eb8886824719fc33c85b4807f00fc1b3804a807f33ec01f8085248e00fc67d80850a5e14b41a1833304f6048c1b58d5705fe3542091cda705fe363a025ccfb010a00fe1b081271aee00fc02581271a32048c01f822b1aee0d841668cf91ad21acc122827d051233d2091c03f024e35dc1b08249024633e43598d68824700fc0938d7706c2012e15687e0807f049c6bb804b06c233ec686812d19f200fc1b081271aee33ec0258d0d025a1e8c67c84f3040a08c4091819b05da33f2096c52f0a5a1ac46ae82c30d660da45c9812c807f00fc2d24d0d99f60262681c20304020cd2680c6330b6933f6297852d09df13bc1984b93850642c2091c123172533d66988d511aaa0f1c6a647e1a47e48b23d1c6b524591ace27887390e2104b609681231b1635f41178d00824f0d84093804a846308c43598d83045a3632359c235047635e2118cd8b1b4608c46be4127824e48aa2d2c5dd043514ae01f91fc8787049c0f843698ba60afe01f821a825b048c1b48239045a33f2025c04b078604b469882891ab104b61b0922b0786012c67d811b025a34e469b8cf5057e35c469943c380960d84920922b02360d8c69b404b8786012c1b0852b19f635b491542bf8a5e14b4915812d057e0ba4277452b86c233ec115922b025a0afc29581fd05de0ba435985d31b4e344c11f8dbc8a57361c6d3451f8c261e1a11ec5d30479012e02583c2857f15ac2798571246108f612580390435012e02580cf06c214bc296823d057e13be13e8334857f48ac099812d0ad615c40f782030a5a13bc27884f30a3e0674176813d02ae1d0c3588711050601842e6852f0a5613bc13e82ab015e00742d3837507ca186211ec3610ade15ac3c38361056648aa102cd0d040a35f2025c04b1a3e0d8c68e404b86c248ac02592511b590816680823d1b45012e099812d01fe0b3415f8205005616946bf8da91b3e340c6d58d0d00960f2c10380710f461f826bfccfb06c634046d1823d1ad916961b0856f0ad61ad42d287869ae308e46b6c2ab013116961b08cfb1ac90afe099812d06c233ec29584ef09e2147c15f86b1247e1c442e68d6d04923e741f2842f0c3216943314d6d9afe0d8c6be42bf825a33ec9168cf9057e1ad404c8d6d1a1a35f26b6c56b09e615c4177923099f314b428f87431ad10f0e67c8d77019e0d8467d83c31acb0aac05643c399f614ac2b7856b0a3e1e1c6b28d5d1ad20f0c09a84330dd21bac7f64d6989e215bc2b587870d6a1c426b2c56f0ad61ae43c34d5d8ade15ac358878699f333e46b6828b1a3349046ac4cf99a320d8467d8d7119f23e741618d770787357468c852b09de147c35a86b10d7235941f18d69086a35841e18411180933e62b584f30ae2091c0cf8cf91aae04041b18a3d14ca42745144d7199f60b346a68d711aaa48f411582070fb61e44028827b1aa148f61b08099058609ec6a882311aee1ad46b24d719a9a00ac1b08cfb059a163c3f88f9b040e07dc11585bf0b8a35946b486ad058533ee15282a32456493c1448d31054a0a8c915924f051609f46aa8d6d0b1e0a9415182a7247a48b413a922b04e615ac2b787870dca0b343f88f9b1a3235c46a685c919f549461b18da6a49f14bc2968f5aa47b35dc151923ca49b0fbc38c9210844f169c113801ca49717d411452498c3e096a67dc02b03ed0da667d82331af10d9e1b383691aed491e6d6836b1ab13436686823f0472360a686cd0d047633ea6c3cd130472361a922cf450ea1490e2e68710a4830d8c6ab523f8ade15ac39c8786a47b15ac2b8923b854a07c2111c04d0445027e04f825aa45b14b42b7856b0a3e48b43c352398c46096a91bc0ff018d014602882228bd70a2c19942238bd6088a91ac64b0b6948ce0d28547037548c60ce81ee9e3313f478c522f86860cca916c6e50e8548ae2b5857103e148a637c84fd1745489e1748334840f00ac103420b804a082a8d6c353235948963bb90d8a44707947f052218752117c221521f88ca111290ec1e7033546b60ee91aca4371b0c16551ed806a04448f64cb188e2119423b8cb08327189432f409380ae064c049516b8aba45aa33ec67d076e112a90cc3df0ba200ec1d1485188ba21427b9c4c91ee6415a262c4ff0989485e2e685d50e194856281845f0aed479e28191e6a427140c1c4521188ca19bc907874909b213842bb91610881483e46088c3107e3f9422084d70aed460e33788950df2460a306c60d0e21483601d85d107be0e82905c62b0bb209bc331412f824204bc21752099126219a903c5d70bb61cf2902ce3105fe38da901c55f0cae1d02049c037012548060b688b4a3ff044c095844c802300140088160a3fb176410d4f7b89fa3dea8fdc0b7021d47e62408586a3ef079c5cf46bd829e1af2053c0a71efe0312583c03d02c928d62aa858a945f28bc239847d160d28be51a8471145d47d622285090aed47ce2a18576a3e3150c238857681ef03dc078801ca3df01048f6c0a5018d47ae021804709a1445688a90f0a3d30d0c84e4efd9dfa218a8f3c5450aed47963ea883f0fa615a406c83a9103a144422147f58fa202dc2a887f4a3c7145c220483787de)) (q (ReplayFast.packedGroup 6 0xc7c0c648558d961b3442a52ff90723e5406c90dd838a070c27190dca5fb11945494faf89763eba97dc47d071149969328860a5f34be453f847d19014be623c8477151147f610191fca5eb01e40ce528f81da1214918c3f7089d415632e87428cfb0fdc94784528c9f213c0ce464380c60672318c56d20a90e6e1cd84d08bcb15b41fb84830cfa179432786430c6145f633483a722f9402623c806b20113f2606c8fc892e303cc918487ba5ea25c240ac81510f525c62338970a5ef03644b892f589c6111a979c06d07a14bc61fb847f03210fc61ad83f0a5df0d3412c52ed80d60432318c5b51f0618c2975c50d0aed43361f780d921994ba60df89710a1a20e4430901ea3eb1f547ca883f10c247d2769c3f709063b4a8b4c45f22d2485296ac47725a93d862a38f6124654b9e2328c7aa5cb0edc27d4f459e8a071a971c4f7224201141f2522d88e248b281dcf9f20754b860a484c8a5bf052462152dd801600640af52db880e440a41ec46d112a19bc1f783a9107a45dc96cc51310394b5e23b847118f14b5622f8c96a5a7175c43c52d180860592967c37d13ed4b3619c8c7495d30ce457452cb8e2e1cfa964c4770711371e2938dc6a58f13448808feaa58b0ea49098861107243e294dc55f0182197494d52c3867231c20a0c1510281405e1629016a5830a9405652bf82e20d140e252bd82b24a42904d2090d3d4aee3788faaa5730ce457752b786722baa95ac20304020cb23aec5250eb94ace031814303414ac60dc8e2c81cf039c7cf52af867e312a1e7c3a908ae0f3a956c5d70baa3f9a955c33f18794aa601e8160908321043ec81bea30b0fbc8c252a78f1e10d284dc54521354a9602a801c90a702dc1be8852828306c40a050a1a14210ba951c07f02ae0682950c34502e24132450c49b052116662cc88a0a07740ec00e4f979f2e070a94fc35b25094a762d0801ca5370fdc2428432a53316fc0fb52978c7630e294ac55709321622408c0b110214a4e2e581f69113104c4448736a5230e547b38f7f23d60122202c45708094a3e274853ca51b12042c4528b89420a421ccc3991a6545a68b48864a51315148785287816e2a52942c25d23b549de1d49276a50742244265281890e320293bc0d907de49da93fc5d707391bbe045819c8dbf1bbc36f85b4a4fb121c2c35277838a455c93b4f6b88ba3daa93dc669044949e60319272a4ef1174221496d88de0fbc4b652758c7629a2939c3b1090e0f922dbc3770b6d096639283331eba0962938c7ad021945ce73385851cb51e9e7bf91728f3f1e9c3cf526f90120d9291ec3b124793e5e7cb810a9fa30a84042488986f61b2469947678e3e1d9c4448fd0a4db1bbc36f8fd4a4d71bb432c8742a4d3122c7c346a988a61aa42265267958601b451852659f6e1d3a8bdc04722f5498e0358deca4c3421c086525f8086087292ec14324b7084417b51739f564404296441b8b3e45ca20bc4170a12106a849c3db212518a62eb86290cbd496638b8332a4af0364221525580aa0232756d2551d590afe2ee8271057d495673d81831bcd494e13986648b53167c2d4865ea4a3483c3a7524f81da361a89cc6c90d810386070913884c3098419944cf8fa6133a923c3b908a5490638f8740a47f0ea4784523da1621144918c0f9003943b6034810e911322243a04489891243b2916c459192d48ae1be8f168e53064c394865ea3e711cc8f951fd83fa0bc284dd09b2022474a8fccf670331478e2438f269e130fbc06c81bf22ae110a781cf031d590b8628582e09e073c242c28f02a3ab2d2461380d914d546961bb84bb09f5462614382830ec5050616381750281459e276819aa2430fa41f291098ba221e2881c4b30a92207a1bfc46d0c720dfc20950ed8d0a0642858c0f31ed140d64a08945003940be04581a0a04b0d648e6502183a2149c2c54f7b890e162279ac63b16893876337845b0d3937e624785889b7b152481a4dad8a8e445215ec16d05792e960b8912084d713fc6fc42278c5609aa0ffc1ff044d1b062a08f7a896f1dcc5d24137896e04da25ac4b50d810fd61b983f49ab315bc6ac4dab8e32372a6d4c55723f1369e27e8541221135f60bb8d7c9b4707848d24d9f85de459a6c7c725205d1c0616487009b1b19bc8f1874c9b171c641a487ee9b0f114422783b923a9360e2ba847710ce224c3504d7f83ce28d26bec1d9172935e622f83a908812e4e239841b17263c626bbc1af0ae21c942af853c9ae31be43a54d69835e073203dc1d702ee067c0da807a9abb0fbc9104d5989760ddc37e84fa9aaf0d5412f4d558eee3546372873c9a9b14142808a089a73263c4c5c9770c76262a41bc45b106d34de1ba837921d934ce2aa8fe69a630de41bb848f01da113268fc7830aae162a443c497110d3476123821a9a330dd41bb83e69a2713940e04d0d893a058a67ec46f098933ee39287408c2b0dd41bb86151e691f9e2a687e699f302dc70e4cf58906058a4f8c9f108b211ac4f249f193e2117c4f1416386ea0de40b14b939062219a443c37506ee021c1f2485786ea0de42af8651086920961ba837710ad1f9e0a781a50fcd09ae13586628fc327a46ef895a8f471b9485546b393760df44e346b193fa27bc1be8a0e8cff118485e88250d4119e63b590d48c5b0ea42a8850706fa052416e8df91086) (q (ReplayFast.packedGroup 6 0x15347dc81870d921eec3e0903f104e1bdc85e85fb0e193bae3c18ed49dbf14040b581a5029e3d2416d87e69d1715749b3418b863e01a40c541ad835a07326e9c2e51dbd0b5616a82ce84c300747cf8260953b0ea423180d922d92a6e0eb90f29533157c32e8f4e952f16d47c186db0592465240ac0230b760f24261820f102a1802548c17703b635a2542c66f08d21c642d2888d14eb20e47db8fd914c713843a44a458c7630aa518c557251923a6238857a91cf3bfc16b82d91dd6497c74547e9951e2a1447488e70f06291453a8a9103ce28c40048147152e2a6c2ac872520061d0436b8a630c923cec37f871306d218143f44a97948a0cfc53a4a91948a29d47c8833f153529165478a850f06341c47388e9151e2a145488a9b06a22a740f08fe314892a4e3c2919695231e0c2ac8d550dca2f0c9b34a53951e2a141518a628e4f1dbc39347e994a61fa404a83231ba52a3e5488a9926d24db49bd8a97152643c42818a8f0ee61844868926695274dac54e88611f2a3edc3308dcb148a1c5c1ac937895234dac54e83470df24dc45188a9110c23edc330874f148a19bc0bb81af06b246745494a91a6da4dac54e83470df24dec54b857b0aea4bf422a8471151e0ec454890ef1ebe19a407d874f148a230c2c88f3ca6e34da49b6936b153a2a5c983937114894dae9b59368a6f34de4531536f835e4dba6a8c6530ee635429bdd36d0a8e2a5a9bcc25d06663cf40d78a44974306bc39586fd17414dae3d1936b14e94db69b69368a6ef1bf49bac76d21f94dce89385b4a6e306bc531936f86b23d72918c48124614db63ba8559031e499a7eec6fd1fb9435634490d4a6d70d4419c8a84a6d30cf454d5147a652218242ec80510ba216c7db84d9228d4d9e39f87150e1e17c4873536582f201e40cf4bf997f21d8a933c33914e945a6276819c9a03140c1d4916897871ba44c04a5b817e030c00e478d86e2296a0fcc78d03f12c0625d84bd0a6214cc68044cd8b8e133236ac6d50fd32f0c0378069151d1b569338b00813f187c04f44cd898613343f486d48cab1954218536389863b2a9b0c00f000e024278ac22d04193c3e8f791ed07c93ae67878eb90b0a3c5286fc31d21bd4d7e2508586a6bb07942c550318a0e40c22dbc5b7003a01e41f2517f86a645fa9adc34b230543363c2858c912b06ac0e644dd8c760fbc2a9866f0e32159c1d4889522ee20ec26e882d103e06dc20c4ee383ce162a742c8391f2a06948664449891e1122071c17903ae038c0e640bd810e156c1c68209092e4af41f281530b6e02f4896496f833625bc0d042d185a23a0c1698ee285a30b8c1688e84a6b30bb4792535787fa114a9aac86126a719bc9945117834a445c2bd5351834a47229a7c54724660e2c431857a9dfb153c1f784590c763bf42bd529d83be3e3a10ec1fd253a087299ac0390ba608728fcc15923f1469e0bb91a6a4bf0bbc92f4efb88ce479226dc4db09c60f42773c1af0e562e82770c1e700050b3e1678ee105ae3bea167c2cf05a23b9a994c8391f6e1112315c6810e3e19e2313c62b0c4e0cca976c71f0ab21da439f43138df20c4a411c47f104542e62a184730af5135e446889710723f942bd83890a12135c220507ba17241ea8f1c13b02bd36f630b808b23c5210623c92ec888b111c22284e1229111260758dbd03be148c293844d09ee07320e2c46725ee218499a8840838707140e184e309ca146428d8449206e1d42975c467265247d443092eaa69b03640d281bf0faa1ecc83d475b8e561d6a9a5c0ff25f231fc23d8ca4a6931574371900281bb1294892407b81ba06ac03d53478eda162a9a2c05f1c194d0e3378e5a89bf0d2426f53418e3e1d9434990d481f303e497346bb810212ba26fcfb71f2a137a328c4950c22194435d52eb838a070c26d92eaa5ef20e47ca92f6a3eb1f548fa933f907e135c22348418af60e242848840a3cb15142bd5157a5fe21848ab4df986d21c4a455c6e7115536f60ef8df88c531074314450f89fe36f2027c50f009d3dce2a68f72814f12e40534d8b8a8a362a8ebc46323c9404e0bd91d69c7f140471f4fb98a02404a45cd2b51f7118b622d862c8ec322e43b0533d8c0a1c32319c3f90c654cee03193398c2e0f9a99bc5fd021a0f440679181874e13848c08452a6070d243378d12a4af05c4981515781b2119c99283890a1a142426b81c322ae495a420c4db10814cd6286857a908303644208444a5fb15ec79892fca6674c4c19853318dfa4cbe349931e90f7036423393250af60d0c43087631f2a20e4334887aa65b11f4995c66126314ca623392fe89bf070c0e2851b09bd4c9e23c9212a64b119c2bd92ff10c132e628184fd19714c8e1d983e2a6431a44229531f86b60892897c6830cf1344e7ca8fb70e9a1d3c28d8d1290bb0d24402880d10ba3edc7f2912f09bd4c761db90b0a6371bfc389531990c215ea860c7250eee43025e1ca5300d62f0a98bd011030d4c561bc83750869419639290649f771c947dd5313897e12f416553118cce3eb22ccc5990da54c3e3a784e11b194c360318ddea6173d7c14692f0a5cf0fdc92352d5a5ce4b5464052e788ee4b9a980c06926014c2623e860ea1d33f942c891d30a1a43a2983c50502d60d2c37c9115025a14347a353058eee063a981c6f91e8d426e282909aa603) (ReplayFast.packedGroup 6 0x42362ac808520423d2c31e857f253a306c2aa853f0a464fe422d908d18494fe661681490a02306c34b86651d8e389c20893d5109a1d1486f529d9836017c534919788ea433a7a5c63d1836468c02f8f4b14d1408619e808496731e1459c4b9f867a2b7259cc4c7010a3e44568c33d186d1e16568863d16721e145cf8c1927661e0c250805f1e96299a5cfcb3920424a748cb8b9f0c7a017c53480b70f0638b294ed0210f0a18ec5cf863d0cca3baa8cbd3f92539408659c8da30c7a30749d98783090e304c3378ed706a60a34810478586c21e148cb4b39973e18f459c8add15a64ffc02f8a29016e38b43c28adb0cca4f9e31d93e696732e7c31e836127fa2ce45a48f350ee2500a59ccb9f06c250140b5940b173e18f459c87850ee2199460e929727cd2ce631e80ff00be28d471680b7183a30543e686c91671502e5cf863d06c230ec60d87710b1a500ca04c487280f4d3461253fd973e0d849fe94058f06500e31e9197234619945338a5f280349d476a53ff8f06468a9fecb9f0c7a03fc02f8f351fc6306c05b834b069a388a79ac0ff00be2d1c2798b3d1c5a1e143328f351c514fee7428c24a7eb0cfc5f35051a0ae306a568cad11f224fd452e8c0f20a22cec9fd8fb318114fee0d287cd0d922ce47958c10a0a34fd482893fb27664ea42ab84aaa7f7297494a8785219b3fcc6025051a0a2303424690cca0a3303c34b93b30f06120482853f98a4e46b29fbc66f0c763c7a9facf910f0603747f08c0f181a4146332905118094fce0b5934c980307846008b46a7e31b8c8b5871507b63e828a6c3a90cde03648a687cea79705ac9e553ef95ba30dc6168c0f0c5a30929c4c1a52712415a7f6c1eb06c2000a685d039093e184468585550e2a13d47f650278a0e409a9f6d3e32256068270bc0b71c2d3fb61f183e90bb63fb29f5c71502ba424a9f4c31d20d94a0e0a4806b0a1e4a0c8fd53e781fe4d1224cc8ad1f5634cc2e8804521260f6c24c8618a6b3184438984f50e2a0f8c1f486e30dc23fb2684c0b70df202ac0b8834b0fa21f4c1c587f724660b4c16c830e865f0cbc19b47c38abe1f0a361c6c326b1106e3908d09083544e623c9138a7cb0294791417f8026006c0bf91a48e4f1bf439353e3808a0e7a9f0c1e501b946ae0a391aaa32f465c81c855500051efe30887bea7bf141415e53dd8a0a4f6e0b69300a26b45ac371855d240e44d29e5c1711555183e239860e98030d8400181e118014c465f28beb1c7e2f9a97bc0d925ee49c293bca6b1822307493b8c26a18b28d486288aca4c301ac93090309f9b0ce45f84d1d8db23f3243ed01121bd180601c8d1c80e7180443e80728ca7194c67d410782ee4a8c9be819f033612ac03b8151020d147e375851ea1bb3e7426a4d138692344a222c7d9118a1f5441f80d90cde1112856c487215a064240cc6690e9d1e7641d87d121b91e269e5850e8da707d40f8817720bd18961a2831d235117de2b884b90e56156c29e83fb0dfa3fbc1cd93110bee165e88384fa888f1bf4855871f21f61d9436b87130e8218941b441c782e21be41a581c686e30ea42318446826f0dc42e38387102620643ce86d30b2e1afc09b8788a28f451c78c42418bfa09029ecc0fb18c545268a48d78a7af157c32e8cfaa7ab052416e53d38dca04729e8c1df270d4f3e1a4909ca79b07749c35265a4ca408a9e5c843107210129e4c76d278f1bf48ae53c583d24ea27bac5550dd634cc9c18f74a667157c98287251aee0d3c99951b38a9a4b823e2c5070dd64f047f3814306f61f123b0d1b30ec13dce0a485011ee5214605b8e850f5a21429e1c15d25214f063758faca77f06e408753bd806a023c9ddc00f018d4ee62ab8481085d4ede2a6814903754ed630b83e8a767078443ac7830b1900460088874a763018c1f253af83c22e7a3e2c7c503094eb62aa84b9073248c43188f890bee3e0a7b5c551016e3daa9d5c6fd0eda457a9cdc16927354ea63c1858aa74f41647f54d8b834a362a9d2c5590b0e1b8c8b5906f02b21c3c38a86ff212617442108870a74707947c853a182ae02040ce539f82ee075c6b4539d82ee4e6e1ac905ea7331b9454c430982ae0c229cbc7771a0d01fe03f819ca72b1bac82e5393865a0ccc9c8c1b124354e3e0a19056a71b3cec39e538b84ba4e029c4ce850f8d1c9e1aa8726874b0e9487d538781d24092937d00f24dd4e16978829d1ebd4e0e2e8870c877f157c32e83bea4bf177492f475d8dfa1d749a35381835e1cac1ae8332a0f70fbc83d8442a6ff194c3b98cfa8a770d7c07d87630a6e14ec22984f703a9147e387851f0e214df6045819ea6f705d40a8819aa6f335644f04c01955630043bb8d8ea6e31c941b0902d00054db6371873e98032cdc600936b86720212600cc0126d64d263bb9348a6d74dac59b4c0186c22cdc0a381810012000c6008e72a6d70cfc5a353698202061a97ec4ad1fd212ba45dc7771aaa22ec38a528da4ce0d1c1b28805101a3edc7f28dab251a0ce459b86e525fa2d04798900516854bf61a38365100a3edc6d5928d24ce0ce459b86e5101a3f9418b90051556408c5a150058eea4012946cb4724cf0694950519d8406080419b5195969a0df45a943cd88261a641e641c7a3ae071a8b6c6b3136d3ee60bc8f629c3302dc70c4eff8752159428384b30292)))) (q (q (ReplayFast.packedGroup 6 0x140c5f8857b118a056c3758c0f02824f0422a874f09aa306c334839508b248f461244898a8e1f7439586fd06b630dc3b18693184a0eae23282c38af6070e8618860812f070c37e876b012e070c3b586fd002230cc84e915f168d070e61d80111866032e18e83471bf6408a008c771091202140658a6903ca0042065c489010a1dc407f875f168e07ac065876d0efe30ec61b8683024a30940e18805058611ec6078dbd20e50b0e07f875f168e032c24480850eda30ec34181c30f8e1eb43b881eb034a1dfc61b8125184a16141618c1b00be02dc79f91fb20ae38d4067806302860a2c8c78450858703fc3af8b4701961224042876d18761a0c0e1888d0f5a1dc43bf8c3703d60ce45f88141024a30942c28583131e26341fb82c30cd21a2c348869d0d3e3f4c31a85fb0e2210b421984f500820eac7c442c3a46203e487780cf01e6043400e806302ae463a0e1c76d18761dfc07f8818824b11a40e140cb81fe1d7c5a381a5091202144528c0f019630941d4846301b20b0c60d8949186e070c61d86fd0e560492161c0d920f5032e4528c0f01fe12246d48c1b00be11bc05b8e45091a30dc3328e490c720b0c1158a5f1c961a647238245049209347188e2f1b9a032c1114a5f85161a0c71b48a581fe1d7c5a388a5184a121c85685870a460a347aa48a59ea2138c60d44898ee21e0c0f081e903ce2d1c7f68a6915ba4f2c4568abd114a122460748a588aa0694283902722621ef4612838b090241423b8ca5f14d222943b887830109297e01e80dd186e3f8460d846d077a297c3b68c3b0d06460c612848f052230b41be8ebd27c6463473b81b91c4d297e7f08c1b01ba00f41de8a350b1a30b4247837d27de4fb476148a581fe229461b877f0ee1229607f803d08f6297c3af8771168e1db40d28c3b0386309433084810f5a1f1c60d91fb20ae018c035814303422b723afc75f010a22940ed801195ba0c7400848a58ebe02143b8876d0efe30ec3418819100a2a4a3afca690f0607843af401180222d1c568900f10121a0c1b2401180221db461d81a502d60d248264011957a3f34759801103be2d1c0d2868323523d2461685070aaa4d7c6074011957a3a240c08a69114a155c7a88da90b0e303c612845500d60ea43e280111bf922965348c1b00be2292568cabd030a018c56881df14d201ac0348c0f0132185c19c8bf102da1f5c61686eb0e2a1c442c284f527692b4655e803d0a0e437a55ec143028e05245f880b318592a4e1b2835921d60c7456e4a5f94d216242ab8c1b00be433a40cc783010a30dc5348799184a19845a3820b0b0a076c56e8359063a0d944028fb70f32309407d914f0df220623cccfb7107219bc234930e8d070d0c9e48c3b0d061e0c3cc46838d060d0c9e48c3b14be0d2c5a34a5f86864f2461d877103c21e661a380848ee329a43afc58b0aae3fcc60d468386864f2461d8683270e2d1c1a4915a8d07077c0f48b47068a02122fbc5f7168e15cc0c08683260e30ea341c35103dd17de2b98181131e26340ee81af010a3ce4811816909f20d1c4308bf5116a217c61d883917e230b40a1931f0dd617dc33486930e02135460d8c251faa10141c98c0e8aff021437e93751866141498f8683186e1a4c61284651bf60e22244cf51090e501c60d435589f205dc5a3872b263e21ec55e410787c21c4201ec03d0f32041c31e8b3900be47dc54986650912297c5688c1d0ee2368c2c5858d167a1494243857f01b239741aa828d0ebd2b4605b8e2d1c521dc494b8c3a94bf199452f8a6b14ce1dc4a0044898c7a2ce48fb8a930cca122452f8a6724ea3baa244c63d23ee12246be8f34891318f459c805f23ee1222428c45d10a115fe3328c132042308a244ca930c7a3f8c60d8e2302e25022083c799007a02140838ad1164a3e4419e863d00be29a47a584891ef616246128455093e070c61b448994d218f460d80b70a4615fc7118e2708ba12246124b2595a206f404284a1010e4a3418d904b013213dc9da4ad195a22c940428f8f02ee0cf47c88b469f1f4df41614e23986e29a48cb8c1a95a30214840833d1fee2d1a083c799007a041c5688b259fee388a083c03d0f322b44042863d1f1e15648708b250b12264c4c88b49015a041c8304f8f8f3200f45688085211a021419e90f3168d2b46042863d15a23074592833d18352b46042863d1f1e1564263866515a2414c8d1876d211b0cf461d505394d6299c93a876d1da92b460428f8f0ab2131c291863d15a2121c1d8844d051a0642568c66515a2138c810d3e71849138e22e84e29f1f162c7bd90b50b1211543b68a6b184e138e06c934d09c641ea0e1c3490385388e85a855920422d1a5cfc82f08312ce6945863d0942021c0cf92e3034129760bb80e90399070e337844501b2070a3cccf91181e297404293a90f06155c602879920a6303252ecf91067a303a3ccc77f01ba4a548668a5c8f0b06bc5cc835d09f23b9c0e8403d807a3e4460787852041082e07d9024807b1e14042863d167200f45698b9f0ab22c947bd8f8f15be2b5402f8a290cde02dc715828b068e388a01ec63d0f0a021401e8f8f1f220cf402f8085183629a405b831d1c41032e3cc820a807b2ce43c2863d0ab240847a5857f253a155461681491836148c84691ff184a116c73b803d019605828ffc3b123fd) (q (ReplayFast.packedGroup 6 0x1fd60d287f5064922ee1a58a06916315747f348719cc2397c11c8dce90d3155c2c348318ab2161a404c76d0e19201e37288ba8f3b20c420a4767a26a0dd48b5473b803605921c2c385214507460d78725069e2e740e845f78cde29d22ccc4650cde451a25bc01108720d540ef8f9086ab00441aa8438888f05b443443559f220784042877503b6111c8408f512246121c25b85590b32021418e805f06aa38cc7ee909686ab0c741a3836502da0c74402880710123edc1c5882d201e372c3eb851b0bee16dc6158c1906aa45aa2fbcc1f18264e3c83744b780be02145148adb15a62b5405b8fdd15be0d1c3378e370516392a223cf9103c2076c3ba8559096e23ec47c80ad088e2b5c042818f159a002418a814f1d11111e89187750ab2111c9f844b79f22078404281db22461dd418e84b70bee02644588fc11bf917de8b583750dc6021489187750ab217dc12a8fa1222236a42238991131223642db89788bef45ac837804506ea1b8c89187750ab24b74223824f0e7912de7c881e1010a1dd42ac84b70b330ce40c78a58896f3e440f0816d010a0c743ba8559096e0ce40c79310896f3e440f08085063a448c22a8775129236a47ee84b7181a30442db8c06896f05b40358869068e30bc77f8c26888f45ac37188ab088e10843038870888f45ac37188ab08421c347b2873a887300442cc82df0efa47dc9b842df8bee16640088085131e03fc0f582df0eea02b479e83390fa23de421c4443816e131221cc5590b0e063c4b4896708864e946d48beb0a9a121c21c8be4888725a44b38be9088e04945f9443989fe1c940c7873f1e9a2f9a16fc775010a0d140b885590b0e115416f89491b523d446068c23034a3cf419c83a901b22a743ea87d917de19a441f88c5062e110c615851709fe372c8eb8c390dee3ff216fc5590b0e021421c9081091a0b7c04280ad067212dc5f44439810a0ce40c78bee85bf0d1422a92ff105e03643ce843901fe017c2b484ab0ece30140d28551016e0fbc69482de8ecf036495f87d9118a1f5441f8439068a05c407f83a912da110c4ba89770a2e372c3b39276931f004404285590672297c4c78a5894bf02142cc801114be07943ba833922162b3252fc0110bee26340428559067218945f5898f8eea063a4c6c5590e4a1dd49b648a58ab21de4863486980d6141c18e926f031917de2cc80110bee1d7a40cc76924811d7e04285590eea1d7c18a818f166d1d7e0428921123a4a345a483a5215517de00891f7180116de1a3879920c516667c880108aff1dd411b447fa3664f54118c5c70b3106fe29c842c802300446198231168e06fc56e930718760d440428345063a15fa118c231002230ca118c1bf15ba08c45f88319237d08c60df8add08fe16dc0ef81dd1866021418e8231187615fc0df8add08fe16dc0ee8085063a077c619823118760d742fb4231837e2b7418e816d2046217c0a188b5185a218482286f9068e0c3c16282308b6f4e1c23f44898dd6135223fc1bf15ba0044619850514d205b42a3902310c621947bc900f27ba026423f8c2d02924f549709027030e0dec364930d181d11fe0df8add002230cc534902310ca403c0b686eb08fe0c740428489181e409c0a18fad21921352244c1bf15ba004461990230dd629a4432900f27ba02641a781af10da42244c7898d0c2e3e947f4871509f213d460d878103aa11cc05b80cf0212018c07a80ef01f60fa482c91d888ff1bac0df8add186629a48118865201e4f7404c850502da402460786171fd21c5460d805f016e38841b581f486ab0dec7b541bf86aa2d1c0df8d7d010906fe0df801118663cc4436880f08fe30ec1a39071013221847db8dcb0a2e20e41aa8b4702ee263c4c6835920be033c07d8339184a2fc49108141181e1fb40ab86ee88ff0d545a3835d02ee06bc5d081d486ab06fc0088c331e6221847ca898f131a02ac79e8c3b0e4e02120dfc48914d200446198819168e11fc60d8473217221849fd8011186612245348819168e11fc60d90b910c206fc3308c3a837f20645a381a5091229a440c8b47002230cc23f8c1b217221847ca8c2d0ebe303c1d884b90d2605c42a1835510d2218c1c5898f131a06fc067845326ae148c81e90570726459223fc819168e30b43af8c0f034a004461985470412054c0ac81430ab60e342448a69131e26342db857b269e21840588f95114a11fc61285e582e21f3a2dbc48914d20044619898f131a115423e84670b6e30dc61281b30bc920666be8085185a20647e648a5a25a16da40cc0111866122453481770ebe303c0ad8209033a306c031847310fe42e23afc48914d2004461993270ebe2d1c6be8177002230cc2448a6910da422423c8819033a018c9b58bf1278229a48fd8c1a903302140ad8fcc8f7f056c26a475f802212240de875f103207c23afc8611f2a1d7c0088c33091229a42a3819b06aa02ac61d475f802230cc2a3850302b62fc419c808506a2445461d44898f7e2d1c0088c330a8e1224042875f10332184330835118751efe24491a701091dc66898fbc8ebf0044619898d1e6243c42bd8c2d0a06303c04380bd183611c422c8c370f7e3092244c011091230ca341c15b278112262448b470b0705dc0eb8ff88913151c4c7898d034a0d142448c3b0cc23cf48e4911506721be443087d9185a) (ReplayFast.packedGroup 6 0x21947db900f00ce06340b69301030e4cec4ae40678a0a052c233857308be26440c4873b0aee219480788631ef221847db85ab0b4e025c0fa83510d2a0d3c006801b108a05841de8379097635dc201837512ca19bc99480cf01ae034c82f816923222e845068e8f030e46cc9ef88a900ce146c09b49658a0a0dd45078149236605b414986c9030e4c344b24a939442372c4ea418988be0de425d8d770a0a052c2338573001a006c39d88450aee058443088651f6e403c0c4818d932214141ba837702922e84505816d27ba255c30b83e700c6063418e89c706a24644602418986ea0ddc1ac8ff91cea05a40c3818900c60f9c30b85a7002608a4443c2ff1cdd117e04b85730296003400d873b108a07b40b0888713222a4c49b814908be34f437e817e9527141423385730e7615dc4308f951525221e28284670aee21847ca800d003605842b981ed0026023c4438a9382d606943e74887925e24dc03588869323125441248878292374230ec66f2291117e4a3814b0b56169c34a8955127910f62fe90bc812f025c2b9873b087a052c22f861d034a28944b491c9068a27843bb93d7132518760d2834b1b5a198498391c90a0621844c888870c39117e04b81a50ae61cec21e814b1e560694549857b10c23e5479982af13c1025e2b9873b087a025c0a589470df2117c4968c0f183e0b0449e4c1f8cde45444618fe5204615d447a8887125d303e4a3814b06ea00342d5801b0b4e2514501916b0eee157c68693050d2a24f449481650cde15e60a78e9688bf1be42b9873b068e303c443892f0752140c22f9215174621844a288391f6e34346c6893c887b025c1a885790eca10f44a28c1b867a24b2607c8f5108a05b418e88b5126d0d8e84e816b06c521161ba800d0036156c7f3884514d10d8e1b188b494d3156c268443d812e1bf42b7817f0ae61cec1a8814b0af21dac21e857b10c23e5437e931f0cd2135c1ba8379110e3cf44ea89b7010a03046038527086a18d45344c0786b61cac2b7837909764a1429e443d88ca117c4ea89eb068a42744438910812f4e1c0a581d703ba025c395835d102e156c603843c981b0c7445a4c078ae61cec6038865201e303494f88fa981b141486f8149253e25fa21ed2850109025e04b81dd03ae15cc39d8379097635dc0a585ab0b4e1a543c38c0d11fe27744f089d5180e141438c84650cde21849088dc3265210f43dc4c0d86f212ec6bb81dd0ae61e1c0eb8c0d067a287c48984650cde408c78e8861092e20e47db89ed1af2145c6e54c0d86f212ec6bb849d867a289204bc375093a07740428375093a075c1bc84bb1aee0cf404b8912980f408c4c84c05828e2a744d94c0182d6036423391f525d12fd6395881706ba4a125f8ce971cfa2f9e2c28e929743050c0a48209141923de2ae8375001a006c47b84d0916711744594b4788ce119447648f791ee3f9a56ed1f122c21012504d2cf14110f362328f1910ca4394431882d0a82140c1d483ef06fa0f3496248f78de2057a32acadd11ed127624e80c10ca92ce60a48e50964b0dd41bb806300d64ce44db4add80d601a44a84ad1829616ac2d386970cde1a542568f1c957b1bac7f44a9d86ea050c0a48489141d2a4e22f846513de128c5104a698296117c334869c859f0b3c6e982db059d297e00680130c261844048819e940f022c30b8d18940b3e2c1924a0386ea003400d8017002624dc8b590348e77151c2a9854d126518761ba89e722d627b215cc1e306ea00342d585a70b4245ac3bb82b90cc6355439d861d226e068480e87129403036470b49e583be3f824e1c8d9138d26864dd81e911c9264690a857b1206115423288251221263e0bb8d5893130dd4505916b143d25ee24f882492f325247a889ea92eb239447689498efe2522251c4a3104925a61ba8a0f22d62892499c375126525563378e7c926728548b58a08920f1bf43b58fde91b30dd4006801b0a5a34cc422c6eb02bd052e46c814a8d0f1c9440b414b908a241c0a589c3140614143438a071266281494488611f6e36aa499c687140e2114483814b1386280c2829023279e2194499900f0e4a205c2ae8a011177052486f4687940621144838687126622ec50288f9a3d2097a343c72b102e0d743434845908a280c46cc14b138622ec50285590eea0ce40c789a09177052c19e89c2908b052c4e188bb126605dc6ac8a07068e211450084fd238e28149b7897a908b052c4e1837522d6211245dc14b13860dd40d28339068a26848e48a010f7f1bac3df4845867a281240bc571035e3eba343d1db04ba25ea1e0c24b2669052e1e088d9001a16bc00d85a10296280c3c181650d0e241c8fb921d0dea41da343c8d91402052c50183c11342211450293af12660d4445d8ede8297052c1a88a06829723641e089a10296241c500854109fa44546be89328297280427e814b02da0c64343436d8ede0d5c1b643c1878235f44998351140e2364500912914061e0c0f38d0687830d4450388d91402003400d890702c205241e08a030f0623e436481490a9a205c154895491f3241c17b8e89063e2554108897a878314040a485670a9a12cc1ba902321a6218443188650d923de480793d50df205b4149903f030e255403183c11bbe279246cc37511b21bac7f385250a4e3c844bd48d986ea45ac502833f1341))) (q (ReplayFast.packedGroup 6 0x169c256869513aa19bc721430180ce06340a5809708ce15cc00680170a8e031c18084ad061615ec430833b13f20d1c3cc433b88ce0d6405b83471c690c2e0068017018e119c2b989fd016e41f471380cf06b21b4a180c06706160634180936f13250c060338547012e052c233857b10c23edc18086f9068e1d3a180c30b029619c433980670a8e025c233857b10da203c4308fb70ee6003400b80c7068e372c838871b060223241ac904286031dcc34b80670676254c1ac861306010cee3b9869700ce0dd48b5814b012e119c2b9833b0c22184c25489512456255a19dc35906010c2e0338097031a05bc0a584670ae60dbc51288cb13f60fbc2a1857b10c2218c4368fb7105a203c17e86970df20d1c6e5874f20e21c6c38e867312c60d64309830b1d6e3c34254861503e90c2e2ff85bd0b72104a180c37506de3c2c78985bd0bfd0bf6512878715a2287a0c6c16f0296025c233857306ea0ddc37e890709a6263c7f784ad143e27ec48986690a0a2b7426b869f13da17ec1f141738c2e02320b7c7310b4216ac0b9865f0ae612b40a5809708ce05bc763898b05462fd43c38ecc82df15cc0b984ad0296025c233800d002e05bc1a880c7031a27e44fe836b15a1063623380b706d639120b7c16f0ae607d20c4c9f90f0e2b444fe416f8e6216842d581730cbe15cc25685450296025c2338375001a005c4c78d7d0f0e3c5c78d857b018e21847228fb7082205bc4dd4173856205cc153808482e7052c04b854508ce15ec4308fb7120e36ac09b416f9b5627f209bc2a71325025e472809711da0ac40a588e1026e23540b788ef1b161f74478416f88b20dd48b58a5303863c6209bc14b120e23c447084590a8615ec4308fb71b5623bc9b788da812f052c47284590ae616ac2d08697095a025c477865f0c76035c47883511d8e07c44c781f481af150c92640978296239422c857306ea45ac5298ffb11e22b4404b877711c1025e337877111b64dbc46a406782960dd404b806701ae235409b88ef22d6294c2a084fd02de23840b98b4711da15dc43093031ff623c20b9c55f001a005c42b937f018905be04b8375026e23bc8b58a530abe052c00685ab0b4e16841a88fbb0eee4c1480188f1168e23b434a93d711ba1b24337821f0d820b8c7774137812e04dc19e88e0826f025c06b88d506a23f8c47840d7812e052c1bc84bb1aee23bc06b88cd0a0a04dc470928910c23edc1a888f10e3222a415888ec826f0de425d8d7701ae233428288ef06ea4a24432900f02da437c18e814314d21f5c52940d791de0dd44c78d7d11e2238437c834706762e8c46e84fd0f7e294a033c14b08ce15cc03380d701b21cec0b8911681af15cc04b80d7026e05bc0a58467128e058c49e866f09ae05cc39d857b10c221b441c8fb7211206240c6892e83131a7c34e85fb0c6a3464031810f01624c5449085250a4e3c820b9c57303e105be1a881f082c715cc15881f0826f035c0a5846702de03640b9892f026e140c0c4893d02c625142a2857710c23edc3ee89471b560ac449641898a064bec43088391f6e06340c48946831b1be430e4173829605bc06c80d70026119c2d585a71322281c49e8919045206244a386950cde135c750869f046a3aba09bc14b02de036406b80970ae624bc25781370fba251a09bc5030df20ac44968347026e2e8c7df894482df052c0b781730ae61bf4395873b10f505ce0b78013012e005c06b80fd0296119c72c85730b4e05cc2578a070452394c8ab82ff1cad05ce72e84670f02455c1a5834513c105be0098097002e035c07e85af003606346ac894702de05cc52f819b1cae0c0417e81371caa1c5417682ca831b035c0b4817303130d441ad892d04be0cf44a241738026025c00b80fd1a5a052c2b289470df205bc4c8892f0752140c273903f107e2184910850904ad05be4a3814b0b56169c49e8695268504de4c88773125e251428191c681af025c0a58ff7131e0de425d8d771afa119c2b9873b0af6218441c8fb701ae28944ee83471b961e6428b8a1f132227b41ac9221019e1b4a06bcd7d02ee035c19e937881af263c6be84670ae61cec2bd88611f6e15c40bb91a50dee0dd438c874b0e920d0c33786d31526033c4c880d71b96271c534815b067e266a06bc46709fa12cc38c85730e7615ec4308fb70e9219cc338874b107221942b2836f1b96231c4db83a9244240fc1f9830b02de05cc06b8da71a02050c32140d787020e0c3c990a310aa12d2033c14b08ce025c2b983790976019c42289091e3221847db80d71aee244c09b81f506a2245c38c88a9031104de1bc84bb1aee244c78c88611f6e052c81280cf026e245c38c8dcb108e23fc0c4c2b1122104de0d78c0711f5035e0a58467108a242478c88611f2a23d4069c1a50bc9019e03385050296119c2b9873b0aee003442280970026023c1bc84bb08be35dc0698697095e035c14789e681af05b4432900f10c63de44308fb7029246cc81390df13da26dc3998351115227ba069c00d0026023c28284670ae61cec2bb8865201e218c7bc886102da14142b293df01a605244f38a0b13460ea40359031120e2a7418e86f9138e40fc3c08d1081a705b4980902721be27ac4f38951136e46cc30987811f45019e1bc84bb08be35dc282814b08ce15cc1ba837713221cec422857710c2) (q (ReplayFast.packedGroup 6 0xdbe3378469068e0d6475c433197ce3a5a180c33d144a070e2ac8686826f036c04b8f91026e12743b6835f0eb904de3a381371f22052c2d585a71fee070c34b86950602083c4894301801a004c54283010c7a023c337846906ea3b046f4820f12060d1c1e48799217d0c06482820f863a16da0e1cf91067a287c489877f129225ec18e816d146a27ec4f68e3f141904de7c8833d11dd036e04b814b0b56169c2d081370386083c0f08da30f064ebc9d486950aae197c06d88e511e223bc9fb88ec81b7003400b820f03c24ea42ab80c71f66070c00d80db13f2282c6be80b7122205840a48e1a81b7083c9d785a10b56070c0f093a90aae197c0068017018e368c18080db1bfe2892180c14b0cde4ebc2d085ab03c24ea42ab865f0b4e368c34a82a31a723b42107c20f1fee23fc0e189d5029600342d5801b0b4e23644e3816102920d649e489e10d2a2552107c8e10296070c4ea8469001a006c00b81db11fe23640b0816d138e052410783011ea2031c4dd80b71c3d0c064ea814b0b56169c3b6858513c21a543378e92841f23fc0a488e1001a004c4db808f00d63bfc2c28dd683870dd4006801700261dfc4a4897b018e0ac447089bb136e02dc0e181db11fe2364047806b0d6637220e1c8e1137602dc1ba8a350d66389209bc067026e27320c4c2b1142104de03382a3130d025e033809727a24f344e640db93fa368c4dd409b911a387204bd3870296019c04b809b03be075c48686f9068e0c740b680db067a24ca06dc7d71c7e1eec4f48fb70946035e8d88a1081370de425d938703be27dc6bb833d1429025e04b86fd00ce06bc9ba8c07130d025e03393d1142d019e0a58067012e035c09b854308b206240e1809b0946241c4f785030b06245c80f8c0510f9026e09b81c3035e052c22c854307de06f407f857306021bf42698fef0e56301c33488171a724b1426b85610af613044308863107220b48dc90f9082610641d6809b005a036c3d58fa7041e16f434d833d13110c060e18583122e0c740b68c0510bd070e0d781c3035e0d446038084838746b44f0418980ce025c06b8137029611642a183ef03861be492886f903861d1c22c85430cde0cc418081af270e0d640c4433183860cc428183a908b2150c2b28577213e218443285131072357440e80cf27350cc62c189110946240a180c505063a37ec2bb41c388b206bc9c383430e8e0d1c0c4c5430ae60dd40eb81dd0af623fc43188650a0a3ce47bc900f057a13e44cd8189138e45ac28f86eb129e13540a18292831314140a491b322b20a4c36489b71f4a253a0b1d329263104de09b814b08ca27c425189f8826f04dc4fe8bf512ed04de0d7814b026e27e425189e302c646b44dd41638a060ea42b2921310ca15cc2c1890502da1cec37c834725b2438a09bc14b0cde4f344dd8583120a1be41a3926481af025c033814b01ae04dc0b189f9031227f40e182af1375070e337846506ea4c0c3b8886113ea47948b589fa8313052c4fc846506a23fec4dd89fb02ff070c8f24163812e035c0bf81890dfa052c7fd931f0cd2063431d8162831b0a94008417f8312052c09b835113aa11642a1857b10da203c37e856f263e19a496289eb02fe281c4ae834520e106260a581370312288422c8543265506260a58137055e11642a1857b10c205bc98182a5132505be152808482c7116426b869c826f0a9449040d78566025e033814b012e05bc06b8163060204dc334814b08ce062437e876b22ba0d0c9758931128a46e48b08efa831319a40a58467038a24c44a289470e32062209bc467026e25141858a25056227741a49156826f063409b430b8dfa1dac3ad41378fba04da0c6c3010e322e940c6430181b2063615389208313150c1f7920f14ea1d2443084d90aed058e06b8013002e03f404b857302960dd41bb8163095218441f38063031203643988a031262119c43f8f1883131cc423381891262280c2a184fd0aee02dc4369089021106261ba916b08ce062442889f483133d5c78c416388ce20940c480d902c639620c4c73106ea003400b8931140624bc1be80c71c71035e0a5809708ce15cc1ba8377095a062439880d701b224c449e8a031ff60f3478c8947125e219c33783e31126462a06bc18901ae15cc2568013002e03f40a5809708ce16ac2d383011cd21d9434a8e670cde251c0c689fc860315cc49e89f9031b07c4459418981ae15cc2568013002e03f40a5809708ce16ac2d0865f03121bf4395818d1cca0c0449e89f90a8621ea180c46705fa455c0e2834324f50bf6498863b1289063623380d9126224f44a2931f0cd2135c2d241898b4216ac32f8573095a004c00b80fd0296119c0c482fd0f0e42dc73480d91279035e2b984ad0026005c07e814b012e06341a8830101b224c449e894701ae2512180c5a10b56197c2338e65054634e20c6c7770ae612b4009801701fa052c04b846706a2063406c893d15a2251a0c6c4671cd105be033814b02de06bc0c6830105620c2c39281af069e0cc42d7801b0b4209646aa82ca861728944fd8a1f07de150c90887171e420042180c067031a05bc0a5809708ce15cc1ba800d06ee005c18089bb13ba150c8b589c7018e13f405b857710c621b441690891ed61acc4db830b0c220f9c0318109019e0d6419dc6d320490c2e4f0814b0b56) (ReplayFast.packedGroup 6 0x37f41178ee885bf28bc5198b1908ea2c12114cb9909f23fba0e3c6930a75070e1af869301f61d8429d875317f106260ec913a829b153405a814d037505ce231913082970034009808f002e031c47f89bb11c238244db412f8292434a07ec55d0d0d035e14a938080cf03f41588066812f1e0c6bf88d880cf035c04b806701fa0d444a38783029600342d5801b0b4e004c49e86950cde04bc2ab8f51278a3b8c497808f11aa23d446c816100d624dc0a48dd8825f24f43c185ab0b4224c409787830e623e448fb85590386400c50181e911ea068c3648f7311a903f604b80d700ce052c2d585a701fa062434a894701fa24f43378375001a006c60d8945140645ac3ba910b125205942bc412f8cbe0bf478f40fd925a0cf44a281370ebd035e06b812f01fa06244f040fd825e035c033814b06a206940b8817301fa25244bd89fd05be27bc1d48f0911e207a406e417386a21e0c3988f9123ee1564801896903d2245c36487cd11e103f60b88351025e019c3c180970296003400d8017002605cc9e28ee301fa23c448b88d901b230140b08e5082e7289451083750b5616842aa855713fa197c31d934d11e207a48d186b11d7d04be06b8067029616ac2d385a100261d1c09785550aae071c3c182df02e60c0419881e70b020e0434a82a90c3208a438a86c906de19bc50588ed0f9a24421b7c00d0026023c7058f051df208cc1b743818562071a1b7c65511ad0cc6033812f0aae0c040b981c70f06163415884aa860305cc03381c70f0604bc2ab85550ab2149c2928747029616ac2d381e901ba1a5476b85a10b56197c1ba866f141627e44f58f2106fa34e475f417380ce071c3c1817303d2468a0b9c067025e15642d085ab0aae25ec32f87470b4e1a540e380970296003400b801301fa031c0b983010cde27e450088ec86030dd472d8ed11d8238ac06c841111c905ce1ba800d06ee004c0f3858102e50b7e3c18375001a0ddc00984550b1a07a40f382df02e70f8c0b983e485bf0b7c4d0846313c50b7e22e845711c5071e033812f0aae035c0a589bb038e116c22b89d512f626da0e3c0d700ce04bc2aa89c7096614fc0d2814b0aca15644ee87190aae26ec1f7851d1be6440c45e883b038e27543bf897b060226dc9f086b309fe4f5447f41c78cde3f642709150825f1d1c06b8067012e052c2d580170b4e004c0e382df0efe275434a866f025e03f447080d908d245ca097c12f066242d491189b726b626ea097c37506f20ddc22a845b08c216244dd812f136d0cc633789c311fe1304006801b029205845f842df838e035c033814b0b0e0b7c4e3833126ba1294250849b11fe27544db862d13750cc60e382df0603052c06b88e101b2004c04b801701fa019c1ba8301129225ec4db86b31cc50b7e06b82df00cd0c063a3814b0b56169c4ea86950cde39aa16fc3751a661bac4cd916b05830cfc4ee41c780ce025c0a5801700261e0c9e28ee30b0e03f446c8455038e1fa448481a502d60b044a48f51141645344f342c181b2003400b80c71c3227d20e3c00d00ce1e0c771801b11b205842c38455278a4ea43a380d7029616ac2d381c7119a052416089a112ea2524337869506610b069e287831dc623340a485010a9a06942b283ef05821f4405542c19ef2440c26487190d92400c47741c7801a019c3c18ee3003623640b0858708aa004c04b8017278a03f40a580d9038e031c70c80d9167224120e3c14b01b206943a380670b56169c4a48f510d2a0b0448184ff038d0b0606c8501029244c4727866f12f10ae60f58f90838715ac1bc84bb0ab24552097c12f07c906269bb806681af019c9bb8067012e052c19e80d7031228943ba8559031e0ce44d941899e7a1f6446283450df206243ba8559031e46c419c89aa831346c450f40d79e7a1f5441f836101ae0b7c09b88ef27c223644898625141904de2ac937e81af25ec4a480d70ab24dfc21c40d793f625b44f6406780ce035c50b835b00ce035c50b825f142a0d4419e89cc81af019c06b89cd029604dc3378188826f019c04b893b026e1c641a586f9248a02aa09bc06701ae273404b893b029624cc50a8777026e070c4d3814f02e20d2c4c393d7057227da0e1c777260a1b94912855f20ee27dc0b8834b0386050c15cc7f511d60b0415c41c3a26e06740f1806310a223aa09bc93b034a1cec2608375121a05ac6a68149026e070476f91a90fa21f4c4d38f79201e4c1437293d5030e157c0318a09063e1f8209bc34b1275036e234844481af019c04b893b029602ac3ec88c51b5628541a480ab0df20ce43ec89a7118a261c6a880d6812f019c06d8097067a28549b78986812f036c04b814b001a006c09b81db11b20584180836f03860e041c193ab14410e0e0068017129225ec063890706ea27f43588c0519f10e0648b89071221070e0ed836f11b20dd4006801703862444484877f129225ec0638905159e240a0e1c36f11b20c740b6838114161f5c3dd8fb71b56070c50f438182da0c7437c88d90aca003400b8013129225ec063808f070227d467989e6870305b418e86f90aca12cc28087d70f763edc81f8dab0752070c4f6436f91b22a3c46688ed12ea0c740b6897b1c7e238a180c13703b6236406d8097029616ac2d3869727561a54180866f06de2a3c46683470df20c740b688b70e9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331c3ee8cc9263e1a4c661846502fd04763d5811d19991eae0d283391e56315c26c8cca89770cf4665411d9e7a3e5440283450eda1bf44fa89f3067241c462b8bc7023a1c4c25d86db0c0e3fc486a83688f53332c3d1833918ad0a5e6e5831d052d14468bb85110f711e9e33787190a9e18ec1f78a75105e22bc44441e983d23eca3d2c50700de10f20ccc1db02ee06623d0c5570c611e7e10082031f311e4e19e8aec8ee34b7c57047678e4a0cd23b0c37706f2112c033475f858e228a248c37706f2019c24891788ebb317c22c8c568e43157439086dd0e7d0b4610182d112cd048e3428067024503963f680e4882f11b41be84168eb70fbc1e447038d1e1c0c98f47539cf639f434c8e788ea3155c2c446f788fa1a8229fc1710a7d03c60788f688d8f223434e46c1865a443c19946ad8d5a3a641718e728d5b0b5c16c8e6c8d4f157c82a469b8a72149c13892a68d2b05e497a46878e4a40ea33ec2c90d8d18be2ad8fe6881b05c491f43cb9ef212d21e2c44b089a19a40678f450ea10e7e0a48f710fad0cde1a390e2840b06740d0817703e1047e26187368237454483f869a822f1e0c6d441138e560cda082c6fd0ed637da05cc4eb0c5e402a038cd331e5e3eaa02cc48d224901360ed87e4805b170c0168386805317641398601084200a2010c4fb0cfa0f1408d84fb022e01c40108045033e0162010c4b9023e045c08985310a4210cc010802984e622047ce824907d10086142811b022e33dc014811b0a42044c08f8531086609fc017809d080603fc08280b9024e0ef46a7804d0236047c07f8d5f1a9608bc01040b9805209fc017809d0806002c1cf8d4f009a357c6a58d63045e0f2c010c0b90f3e0082082c4030052027405c87a5086e48e46b54071878a046c27d811f0226045c25c917b0d0e002c0388cf71abe352c2068d6704fe08140178285073e02746a781051ad501c627d83c504fe01c2343c4b92242049a038c0ff022e046c08f8113005e12e48bd837b0a4216240388279182e30542a384fd21e2218c0dc90a680e3027425c917b25a649fc102800b003e0ef4142839f01721ea43d287a1086e353c91c8d0f1b0a01341178070878b046c08f84fb078a357a205c09d020b08bc08243c589f60acc33e8113023e14c4290842f022e0f9408d858919ee356c1e2840b196e32d40768cb08cfb044c08d8d168cab1b5c36346518ba6092430c46438de63faa307c14f028e2bda2f3c0072289173e2e885cf1fcd179615180108b974bc462d45bb83b6162a25dc6fd023a173c38942d1a5ba0b42182d35f03d50bee19e84b6857f0d64453423d85b60b646f741838306183c6dc421b9a8e36fc2618db0842314c425c852122f622041ed8432805300ac0148d3e840b12e427492d324fe00ec1f4418388161792039c5c903ed016625c84bf02c100be0178d7b00b201cc10885350a6612f425f82cb066901660178d7b00e609cc6cc85350a6614846c982051b3a1d0c16d873500b22ebc913802f1af601cc13881831a3501660178d7b00e609cc6c9805919fe07f4119823f1b12365c2fa85d3050e2c02102c02f1af601cc1388d1b24be060e0dc8d4080e700bc6bd80731b3e35040c182bf0ca9060e0178d7b00e6090c6c48d9305f60c146c84073805e35ec2758d9d00e6060c1248710830700bc6bd804309d6086c2e9871080e7364c02c8cff1a82008c0178d7b097213b40c1819d040a08ac12182491b12365c02685e70b7620546ca8881077a01ca102c05919fe060c0178d7b03fa14cc29884b909d213ac7ce8d9509862b0c119823f1b12365c2e982850bea0a1c8c485cb1b36114c58b8b130cde2c3202cc0590512190a02cc02f1af6091c275823d24be08140178d7b048e08f492f8d9d1b2600e40fe85350a6614c425d84b9097e14841388273015e1d0c6cc801d05b61cd402c86511b12366468d8d93005e35ec29885211b2a10d42088c5b05d20bec6c8423d805e35ec6a0823d04e219560dc8d1a847b00bc6bd84eb0c0208f42eec5dd0e2119468bd888107ba10ca311c03b25a517361de80948b971ab43538b00873f17bc1cf402f805e364a1cfc4bd097617345f1402f805e3624141864280a313ac388402f85ae08b401787db0f220142093c53109721484850839e805f00bc11684b90b9617146ca8d99024e081c68d402f9e2a007c012802f19fe35043118d528c8714d45cd40518a6a14cc1998289051634d40288d9a814b00d425d84bf014a4a92311c4b9097e065c0b046158d7212c2307c4111b5d17962068db08b73085c13c45a589fe412226fc4df10c116060458f2685ab11bc70142cf85aa0b3a2bccc6906fa314210cc48103e1041631182230432096a010c021020a01c21cec39d1eda4e0a2b2c06b1c0915861a4885c899b00c426643f18e560fc22a4c35d1dcd14fe2a39116825f13f4097453b8ee61d9a0b9c50702e514ae2a1860e8a3f1dfc685451d8a024f52284c55f2181139e3b9865089b31dd488544d78dfa202225ac501236512a66988066894709dc295449d8ab622aa22fcd3700cd0dce67a8066809f0dcc02744458ace20f221cc4691f910fce2a18b92879b15b433e43c98a92422a1d6c50325910e6e2aa87a687071d2481b837087031bfc2fa871286df151c50243318c3e0274409843704b50c062ad839a85fb) (ReplayFast.packedGroup 6 0x1b4c3c1831889bb116c26e436b8f66043a191c55927890c6608e8a53016e01ac71693bd1bd9059e191816684f70ac436f827b1626205c13d8b110da6047423886df0f5615449958ab2844f35545e1822684f71b7c18c834f0e4a06bc19986d3023a4dbc8d6805f14a602dc1a7827f04f647341b592051c650c6615886d3023a0c641578a5308e607b4811886d21121b7c6ab87a9001223b23d4c5050f52408c4338893100d23b6369811d14a602dc15182a9021e017c03491ab17511ea65c08dad19cd0c6666f87a918ca051c0048b7f0dbe355c671834d06960c6474347a996fe1b7c6ab8ce30da60474330888d055e294c23a88068dbf1b7c35d87a911da06bc369811d235a294c29582a917a923b615887a9035e46b4475c2a314a61b4c08e83610cca291400193448f531ea446bcb1511ae2aca3d4c7a916fe33840d28f2b06a2338a471c5230a6e1cfa369c6d311c6347a472c5370a723c82471c6d303ce23761b082a30005235e1a88fe3162d23367f18ce291474dbc61446d3880601f435dc2a3185116b633783828a1303ac03342058a8e0452045c08b04090a562d6801c8227119c37c83470f3246c4337886111824cfc97d40898ede4f1a03ec11d00fa142404485731146044c4668ff70b060d643698a53019e03ec14a88d711ba232c03383590b0605dc0d7814104ba4ad49c088a70f0e055c78386bb033923761ac81af0e4a2e7246bc2950a8e324c46b938b010923365b1861d27322d02089c8a30ae623347fb858306b21b4c08988c90e050a5623e846719ad044e2a380cf01f6324c2c18a53193e11f446b835902ee06bc2b886fd263e19a414a857b022621849898839226613ea46bcc9f19464d542bd48cd8c1a2d8a465c33d002123269b788b29147151c2b9811d20ca228c30e81af02ee3fdc2c183590da6294c07d80670e060504464857b21e2119c65c89ff27420afa464c7dd0fca231e436880f067a0d1c8388bd511570a8400848a38ae627144e38b63194206bc0bb8ff70b060d643698a53019e03ec649846723ca21b484488a31886050418482be90fb1b2454c458199ae185c2c0485fa33620322eec5d30bb9022608e850910be21f445587dd068a0222455c3451156022619e80889157069415388ae90fb3fec2af906510fa1b949cc8f4f0cae191c2a3897d12fe30bc056900b222a3e942818c0890fb21f452982a5115522e619c8c6690fb151c19c887d18d522ae9b58bea90bf04740d288b911561bf498f86690d26324c0e2885e917322e47fd8ca29173151c37c91151806140c3348c7d09ce4bc464f866f192522ce19c8bea811306942a3885b037a339442e90711f2a2f54430857b022a15d42328a53197a022466c48af97fa0042455cca31e563282451c339067e3282284c07d0a120472448c33f002122262298066904b01b499b450986a214241518c2e8a1335f440482b10a12151c37c91151fc6300c2818ce50cd219bc65e92f119b114261a88d7d0abe1c947dd87770a12480c5a08c2f0eee063c8018547069a0abc52982a9104a21f69968c66904b0d2c47347e5867a33a2381c339067a31a230ec33d1705183619c8b528387000c740407d80fa18743f2882503850ace37e87628387047443e81af0ae6151c811886521ca403c44483591e720acc19e81af0ae60d6479c84f909ee27144e38ca30e06070c7f7890719261a2464f8fd30e023f54448860d1771224623293dd0f4a252c5298c7d00c6125c1c783e4856713dc8118865201e21847db86f91b561c643a4866905662ee41568c9f11521a34649461389f2184c38842b38cd24f74529928f192619bc1598c9e9113408c430887d035e32841ac887f19d21cac7ad801090ff0c747db904502da1be46e58347061e1c5c7ff487da04621847ca885d10fa21fc81188611f2a3cf47e8487d90fa21fe19e8b6290fb408c432900f10c23e5479e8bb927ba217e0b78a5290bb2e0c79e8ca090af114c41ec4f720bd20963f288250552408c432900f035e46b452993dd05460262412c7e50f5320948118865201e0d443d482a917ad1ea69ee87a8904b4c1c404c2a316811f9658a86df067a2bda36fc2a315ad187630e807d2046219480793df18d21b7c19e8c428dbf408c432900f27be0a8c5f5461d80fa2c5419f8ae680fb04743f28825107a419403e861d10121b7a422d36f185d202626986e5153230ba36fd02310c23e5479e8725170a24d449b8b410e06197454c825d24da18cc36f461da0ca01f465184d311f22d8a03ed02310da203c430930700fa0c741a3836480fb1be43928fb71072157c2b989c5138e327c5b181af06b23ce427684f702fa05ec6bb863120760fb464988090c3a033c63e833b072201f4448483da7322b5a412c7e5104a408c432900f10c23e549ef8c431e7a2d4c9b78bea904b205457b4817a6de2b5a40ac33915cd1f963f2811c901319bc90f47e9800622e23f2d39706c2142400147e1857a2d4a3d5cd57162d1ea61578a52823b305408e82a3191112ee12e834d23b60cb439287770e7e4e447ae411d897604745b9936f182905fe3088087210504763d48cc9023a331c0bf8ccd1b16332c4fa89f30672419c62b47a9823a331c0bf8ccd0a8e15841a486f920e219846d68c03178e2184281866f022a32cc661808914a505fe3d486fd023a)) (q (ReplayFast.packedGroup 6 0x19bc3cc86c692973fd45c88011120a22ee1508be08f4b2a9c7fa87a5149522ae84882f08f4b0d24330880520e200441508a568d7f120487745ed867229ea189c33b09660cf43d28cf1163e287450c856702da140437c86210f7640fc1a3831d208a0c4c2f693e9061e1afc3de8f791f6e153419c89631b951e9619e88ab0676063403f87a505f6252c23f9267063622ea4a5c34705061c5c6e588c5101e41c445dc2a1159122ae0c6833d067601fc3d28827868e188418e926e8f4b2c8c553862102da0c7445d87c11116209c3d9837b05f60ce463b81af144a288c591835904ba476c141832d0a6e0b1c45582a110a22f8421784550902124c66e87a5198122ae5918cd5054202dc23a90ed17c1214605f80c3220e229a184c55704f210d42198493110107e603193b480ff25bc19d833d061207e46758a1f14363cc44288347067221b44ab8c73101e06bc0bb814120e201fc5ef42319e62218c7bc84fd046107e60c6896f067a0c244be81f9129611f427e854d06724cac19b8b590e2e0a0c00841f992de0c2419d818d067a0d843c3897d03f211f44bf81f11d661534995831b11562cca4bfc97d0a9a11f400884fd066e0b7638b8282846337bc11882dc850706bc1ac8f5a83f30d843c383470df225fc0f88b891d763acc601828304fa0a2418d866b0cda3a8c75381f91cb925fe1a38a13142a05040d7817712fe2014838807f17b525fe3cc897b19b525f655084fd1e6236b41a386f910c2292c7db91b1152a25ee07d939c86130cec19e830912f30ce463b4309867633c40c68aa719de11f479888611f2a3cf45c8886d12de42245128a23028205dc0d7939d057e033c18449779e7a293203fc07f057d25d65c78b2106c633b24b7c18d067625d419e896f068e11fc0d2862523922c6a4bac36103ea1e1c19e896f06b20d1c75d496f964633bc6788aa71e5a4044310496d86362cca4b3c70f1e221c4a4a1c6f90ace02ac0b88f92927f33545918965198122ee591862517211d2e15282fa8c43140445d447f8df20d1c2b3854d096624fc4a18ab90a0205b49f488bb063a1eec3de8339208a3edc81f8f7906260c3c3a5874f0bda1afc310847e92cb05b418e8e3e92c71c7423f495d91da31c2428c1a5068a47244284957970e2e3c5c68347245125560d783591e71254e23d8f8092a317f41e9485389fe214a4a2c65b246909ae1d4845704d501fe0ab807e926f155c2408eb0926b0d84056488b8a9a1f5c445851c86bf3d0c16541d386be071c0e7806701c9071e1af81c701f613e40e9490d9ffa192481e432388ba0c8a47ac03526c2031a46ec1f112dd0c56260800906c207bc46e8aad029e0c5473948dd82920c74739433b8fba0cea427c31b15890cee9bb833a8d1f1a4c0338fd4867723d449b833b0d1e213a468c33914f1213e49a8ffb12322372347c8f5126e0cec49a87a312190cee49b88f506761a3c7fd84fd0a9a43c44308f951e7a235a3b1c1430372213c0d0468f89fa15348788867112621847ca86fd06b64c7c34980670ec611f495a868e8ec71bf498f8f3d0d26019c4688a4308ca1a3a06bc72b06be035c3b1433b91ea24d206bc0d7067524de49b894492970ce463749458dfa43f43b28808927b0c6c18a8baa926f23d449a89370f460cf45c4890517b524de3d1833d11551a3e37e86690d1e1a2434f8fd3205124d61ae83610676152637e8548923306944764913a1e221847ca8f3d12230ce45ab490d89fa153487888611f2a3cf445741cd8a4e0732484c31b165d241618d92668d9f053c36748eb8c4a23aa481c4d311f30cf49c5801091eb3fec0c648ed868a47220c6c33d031921a624d886891d72e1c0b68c0c91bb2e3419f8b5691af0ce4466c33d16b122be19e8b8c911f0cf45c44851867a33aa404c339067a31ba3c9c3390f25201e3988137096d1ebe1a384468f57097492c477d8e560d6c7ae81b120751b5619c8c648da70cf467046bb86ba0cea182c3050b1512ee39893d126de0d520f3c45b2371026e158809b1afa202436981e70daa1aec08e82af14a6355c25d8beb1a1230ba36fc47108d632ea36ac09b1afa20241a881a5054622ba169c17101560d2c37c87f50fa60b4c16c90148d770d343bb9305044e476a0f3c1e7013647dc35d41e781360d440f386d50dbe338236ac09b06a2079c36a86df8f06341a36acd7d119a2dfa0f3cd7d03cd0c660bc819e83cf079c5bf88cd19c109ee22c845b19bd026e158809a84b300149dd409b8da6096404d827b03c24ebc18c81e1035e3c8429293a88633294c08e866500be12dc5228e0c84b34f3404dc25906322acc04d8b12864702dc2a883ef1d0a2e7a04dc6d3023a09ec3be85590f560abc5298475016e1c943a086350daa49f45868e850135096618c827b0efa0d3415487250ab21d0439f85d50da6096408e832314a6355c36f8b8119ce2f4c034885119ae49f404a834b1c011b7e13d877d0552068c369811d14a602dc39285590e8218d46ab855108ea1b5493e86df170a2dec1f7866f111e106236ac27b0efa0aa439285590e821b4c36a80951b9a1ea613a805e8dbf05ac9a68475179a01a48fd87af09b20e2c62f814720ad0c6646b88dd06320abc52986d3023a09ec1a686df170632f425b816b04ba4d348ed8f7b19b11b7e15788ea86330abc1de827b11ba) (q (ReplayFast.packedGroup 6 0x20bc7a393d719f6145c62c86352065041e03f80d122463e441b084bb0f490346079807f0676041c068814d0226153419c8c6d09fa244a089c113029b252c0a686e50a9a0d1c11884fd1e6244544368b45101e41c41508b3084630d1c5c38c310cc205c454c8805199e41c43fa925d17b105366768919171d0346079807f01a2044c19c92b718da0d8c5ab4113a6de4262068c10701e601fc19d80d1022625d2083c0f30672041c53c82a517dd041e079807f0676041c0a6894b0a9a08c427e911514920a945a24231953e0a94618414d81e601fc19d8339020e0e14089c8eb068e2c649a88ab6820f33b45528f3110c23e5408385831e7a2e3a083cced1e6221948078621164103ce189807f067615e407984d922461dd411b85590e4a044c17d873f0e824f5c36486350672115437c83470d8e08c40d2866102e2300c3d687c7108622347a3866b0cda1a8438d85fb0e2613e4083814d0a9a415c26584c9133a16f427f878c846311545a78b51016e13142438b4c82271c9426c8775046e156419c82fb0e7e1d045ad89b313621b8436b86492016499c18d8df91761041e0a181b90c9d03ce0798579062603fc03f873106760d84083811303e20f3419c8f3110da422423e84fd0a9a1be41a38dad066e3f1c49389230e3a1c6c336876304610f364b1833924ce24f41508bec82274dbc9ce80cf01f60f3419c811317d10f3619c8bec820f041c19c8b5b034a2572083d36f20c103ce2bc807f0dca0c4c19d894b020e0d8407f81f10a9a0d1c0798a9905420f3427e8f3108fa4cac19b886d0a36203c84490710b6e2caa1e6c0ff06c207c42a6880b05422a641a386f9079a17ac0d281710cc2499c7a3882f0636145c5e480b708ea1fd49b184148bd72dd423a8eab054224221e6c6f906c207c40a084ad09620ec49b283cd1806499c334831b21620a844ac895b00390f3649c893b003a1a1c14590b081e715341b080ff03e20d1c37c8141015a4a8c1e680f309fa11f49958fc71d6a247449086690cde0a246c38b3e81e71be426089831686261c4af8c030cd248f40798c0b27da305c23d8fc2879b0d8407f81f1015a4a8c1a386f902820b34398854d08aa0f3427e932b066e3f1c48f891b123a248438e871b0cd219b43378231167e050c079902f09610f3695186f9028203fc4c18b43130e257c0b88c030cd203cc60b84b10fea050c81740f38e4a157c07c8f9f003a03cc1e645b797f64acc8fd41078dca252c1b080ff03e216dc54c880b020e17ac5c5926706360a845ee45eb9e6211f44308eab1f2a0a8418d8f3d1669041e1b080ff129607c40a086e508aa12c49b285eb104e050c89b81070341209e4138f311b4e2184436837b1f2a203c79e9071166a185c79b8fa4904f2e2c66981710fe917ae1a18345256a251c34345b79692246461a4579862603fc03f83610af23e4425d81ea8af30cec2bc85b70bd62ba427e83d3067236b455645eb8b6e0cec41383d28b6f15e4189807f067603fc1b081f526de0d642db8f3110ca403c31090ca8b6f13040048ae902920ce473a834718e115e619d85eb07a615e44138f3110da203c27e854d0b6e0d1c88a82a120e22aa22bcc3d3104e2ad456c92670542213a1e9c3d30af117ae03f831301a303fc1b081f5204a3fe40d7936f06b203ec27c806701a224d22d2cabb16f225945b8431380fe0cec18985eb09b21dd411b93a30e4a15642a688cf06720bec39f8a3f27ae1b2426786f9180629c46f9866f0b4a29cc93e8a6e919f0ce453e480b82ae202a2f5c31300fe17ac19c896f0676233c27e88d314fa36b451f48d39e6221847ca833912de3cf419c82a5166d233e19c8a77054a2fb203ac17900ea067a2f5c33b00fe0c4c4b086e5067225bc2a6897709fa17ac6d68f3110da203c4308fb70e62234c4678a3d0df20d1c6e590710e9e1c7438d8943147517ae2f5807e92ef0ce44b785eb14ca291c1a38661100a41c41508a5492c30ce44b7896112ee24641a28f3d05563e545ee880520e125de1528b4892df160c9b7894b14b125b619c8b5a92c70ce45aa496195463b3c4bb46558e4a1bec164865492bf30844abc6f90cde300a4a5d39d01f6019c07a872506b206bc8ce817702821b948358686928719b492d81430461202e10a82f6862701fc1b083131f22448c17d936f0f4b04cc0f54799a32a2d3a189c33906760e142f5879914660c4c51c479982da189418e88b5148d17ae1b082ab258116de56c9129155515e658e891915750f4e312831d24022e2a1c2c361035e4dbc1ac8955015a13e41c28a5911b603421c2d36f06c23592189d129144d0346392919d0dca19f4199871104ca0da203fc07f06760c4c19e80d119e23fd45c6834901563e544028011054241c45ef41458a9a130405b85790829034619d818d00fe0c4c19e894b0f4a3fd43cc80d0824b14dc29c85ea81ab11d427f806d0bfa0df48fd90bb07a503462a683470df216dc0d2812524ce05c43308c0306363d1c3d687c7105e19a4335866d12c2257c5e785170e3605344058bcb016e11d482b8f3f082a051406a80d10709202e259848107ee4bc42258bc5074e13fc4a145b78df20d1c599896d20e216dc402880b16fa3edc3d9874f0cd2255c5bb84751e7e47ec067806d1eb22dba4abd23125e2033c4a98b6e8f330a8417d46c788d2) (ReplayFast.packedGroup 6 0xeac57246138db21b9c1b342b5856a2b22065c33d1572032c5c845eb8dfa1bac98f86690d260cf455c8b7d1282408c1b184bb10c2050c24e883909aa2ddc202839316dd15e618e904c883b41dc20e44bb8e020d9e347931e85bb01ec447423196a608c455942c3867a2e0c67082f319ca151c045c471058501ee04584bb00f50a5e9c682fa820f080c859407b80fe01ec0458ff50af2041c1b38793068e0a5c16e82fa86cf23641ac86eb1f5605540ae8555035e0bec95a828304ba0a843f682bf0e5a13e40be87110b9e492c1b3829e8b6f1dfc2aa9039129201c42e787148af33fd408381af067a2c541a382fb052e0d643d543cd89020fdc14ac35901f620f422641079fea041c14a93ab09950a562aa88d9035e1bac7d5815d02aa0a544a4877f20723dd403884f90b460afa14ac29511b206bc9d583cd0dd634cc1bd8fab02860c740b6833d19e215e466a80b708ea452c3de818505f601a445d457994461bac2aa8fe9198201ac23d92610f8a033c1d493ad19b911ae7a88493071a3fa436c870b2646132214ad3ab067a2a9a083d3ab0fc903f637593a68117041c03d807f01160a540bb872508d603f4837815302b21422235c29526de252c45943af89f23e9214ac36108d603f4837916b052a4b742f38045075d11ae1a38a53114601f485c886110c621b47db838b101e372c83883390a36032c5738ad720ae2b0c372925c8117041c03d807f0af216dc309833d0a8e25ec9ce85eb0bda0ce40678067068e0d844d68c6308d6119c2bd886110da20e47db880f1b9641c428b8baf106a022c628461380f601fc08385b7067a0d1c1b081f50e8e0d6481280fb1d761e1c0658a37161e119c35c8eb48b6f15e42db88090bd705dc375815b0f7e050482e819d06ea149401d8509835e0d6428445b78af220241b081f50dd60cf44658a13142a16961ac902501de03d494293a68b2b0cf4550457994a61b4c03e88c7217114be1508bd48a5736ac0658b14883b1bac0ad87bf0d0606749068714862b1a0433c4115a41a1c42083c07b0ae201fc0d7810709720c5426987250aba1b8c837916b052a14f40a1837b0672340c3a18c7114fa14ec20e854718ea317423e8e95022914268ce88a6875f441c4aa431580fe01ec0838339067a232c47c8c770dd60c5482e852505050c563758cef0a8e2a9c1b081f516460c740b683af19823fa466a80b708e614ac7948be100c60c5430b8ddd1ad247bc71044c9897212742ad8f8326e511ae0a981590fd9100637f900b1f06449a0ebc6310e5e3e0c80592e4836b0e5426a4107820e134c4224107867a232c9c58ce880f74f4403d40e3868e460a03dc10700fe01ec0c6840120de45ac02281af0e4a03f40bb81d701c6054c0da8d03003910060c6906f22d601141b080fd0e4a06bc074835912aa3d0c8ce817d0d0d0a5607e8294862b13e437586130f0e094a14ac6eb035e12e42b8872508d6157418a407b80f623240c6407b831a1c940d78d0300f6205c0c681af1146408c430835910fd05360eb8a5c820f4f44083413989724ab433a4107829a01fc481818d0e6225a442284b90aba41bc8b580450272054c0bb81d7036a15c40d78725020e038c29e8295080104e683786e30aba0d8409c846b8e4a06bc68185710aba06bc25c906f22d6011437186551e9e093c2ca92ad201616d420ac6050e210f163b2871f20590dbe2268066829b27940a64363863a46f20a6c07f029a063219dc55f0eca3ec20a6c55f080615c426981af0e4a053425c86e3062b45ac3cd8f4e8273477409c895485e701f4670414d80fa338a0a2c1cd0b11037e03380de822722ac179407f80fe053418a833b02260d8c19c841506de0d249f089490df23cf40b8833d18b629ec28f87d1105a1f4c0d285670966314427f846f23ae20740a28c63074e145c1f6848d07890dbe19c93e1129213044948925147e2d3c05b88cd2102448c2ac8b4d0f32115424684ff16a221bc3648b9686c701fc0a6811306c6246419c82a717d90d8e1b7833d06c608ac1b082a701590dbe1568339164d0d8e19c8b5886271dfc6a88312822701fc23f81128677053403f833b06c610541b1847f0ee64b0c27e84c906723efc62e834502e20dbc22a846b26b2314a264c36312da11fe39287730dca4364868818f0c121a8c39e85270c821aac681876120150d8e1b1833d054e12da1b1c3d3034a0cf44768cee862b01fc0a6833b06c20d8c3b9847f114a0c84260800906c207bc18a91a122522ba223fc77308fe189448a8917067241d4577447f899215cc190831486c70cec03f814d0a120d8c23f8625067a2414564447f867a11fa1e9c33d17210d8e1e9836289932e2c4a4851f0b490d8e1b184c887a715cc1e94509855a01fa0a6c07f0a12053217cc0fb1e85048e091837905f2019a284c36126de0ab405644cb867a25e2264c33d19dd105609b82fa870b11bc03691fa86c725241b18384879b0cf45914385867a24fa1b1c9490a3d0cde308852e86430d846a8877306271b9488880ac846f19c4339878a84630c848df414d80fe044e15388ca820f03ac9cf407ba73e142403d40f38df2300a068c6550dca157c7a786571e82191c80586070e2101fe03f80d1224611543ba80f30676041c11b93a309b24b342ac854d06721be41a388d116ae069417d866102e2)))) (q (q (ReplayFast.packedGroup 6 0x1f441c5833d06aa04140bf925701e6142c33781bb016206347bd9287198906361d0824f04ba16e20bfcaa70fea3352082c3451e7a3e54402835520e2124c518810501e619bc1508bce820b2a9c59184471981038e3ba9267067a0c7418d82b505f5034604580ad00f603443ba80e081a301ec46b80ad011601ec07080d1115d03861b08a350f4a22b2068c07b011602b41b080cb0dd63eac0aa815d11b2034414881eb067a250455c8b91068e1be418e8365100a3edc8d8874f16fa19a492740d18aaa161406880e1067a2ae410787af16fa3dec5b740e186c2032c1e940d186c2032c19e8b911496123c250849b16fa2dbc0718b7681971bac7d5815d1a6615543b6934709ae22b40f58869212502b604580ad00f601fc06580d12746294c9bb8345034a448c22a85590eea1364392833905f61d048e08c6b0c6a047492b86610aa202dc28b8b9e81a3136430640cb80fe01ec04580ad0ab21dd4065818f1171032e06583611f2207ac891848f09b24ddc19c8c6b12ae317a065c77506c23e440f58869023a448c2478559060a2e045598b6d16f605b428380cb170a1be422240cb96da141c87d93d30cd21f848428404815b022c03d807f06c218741a2833d05f621747ca880520e214ba045c07b0196022c05686e30aba1dcc070810501a20c5c0c6833902fd06360d2854706924b2c3f7417f878a26c429d410581a20c5c19c89250a75038606883170672269429d40d1a0de034496e853a81a31dcc6c740ad8196022c03f807b064202b4068860d21b60ce403e84030a8e31ac6d6932b0a061d742398c4d02fe294a068c231068a0412056c3210da9022e03d80cb00fe03440458257078a41bc8b58045058609ec392818d069241bc0a9854722d601141ba81430dc605c419c8dad01e64cac2818669015a26a45f78c4f153231643fa845914f231840709268815b1b8c392855d0a8e41bc3a1932b08aa03cc334833902a645ac022837506c219bc23e8471015a2a644cf824f247a3152056c0ad055629620c6c3c5034a151c837916b008a0dd4371855d068a0ce442d89b120e21d0c5f98bb1255a192432e818d049d09ee16e89110e4a151c837916b008a0dd4371855d068e0ce44928743166e4ab4324865d049e402c5a78fa508e209ec59342dd878a25b2161c1430aba12e48f182c305ba4f3c95b8725279e151c19c932b0c4211c43188ae285bb0d8c95c42c386720d8c556425792c6069412b893d2541095e392906f22d60dd4371855d06721d0c4d28bed255a192454c8f2f031b402c7d2408b81a21b542a3807d0c1a022c45c4105a13a2052068c1050f4606340688257034a41bc0a1831705864f3c16e8ac706364a8216ec349034a151c3f78717279e0c5c3728361015a1a9c2b08349265641c42388ac0858706942a3834506c6216c8388aca84af41bc0a183170dca095c16e87250a8e0d841b18aa920e202b440686a71fca23a45584257862e41bc0a1834704ad034618b82c311ee151c1a2909d05e60c2c487932b01a20b7c1528ada8617427418b88f70a8e4454995850308e20c2c83c890101a10c2e1508ad285e7151c59089151e7a3e54430857b01a211c458542dd86c62ada161d06f028645ac0ae831711ee1574372836311e6034432a8f4f22a61c4437f8f3b1555095e1b18aba831b1e8c082854700fa095c16181a5068a216c0c682dd20e22f4a16ec3450a8e01f41b084710af602b4430886d1f2a422419281692476067c03191fb054a294a161cb81170a2cb4238834704f7217c8384257820a1e8c03e854704ae0d1484e82c305ba339c995845504f6160436f42dd8a8e022c03e42c3962e2c4c238932a84af0a845a0418d834a151c84e885b20e22b0a082c731126604140c681a5062e095c32792a084af06341a2906f02860c5c15582571466242c0b887f501a22c1212bc16b034a15e20c6d06f02ba45ac2ae86e512722d0c32a8f4f15323cec12786ff082904167fd8b7f068a338c330880520e22f441508c288197063403d807f01960b7446b88090a8e0ce419e8703135e26b453d83451e7a3e54430825718a2041426580f3264a42e433485cb18c5041637e876b06160b0c08242dd80f6063406588d705ba151c1798339067a132c639932d14f50bce37e8339067a0eac63942dd81962022161c6091a39032e03d8361031a07c403f82c301960454529833d1706338417986750a8e11cc99540cb867a17ac3a380cb034a0d240b881c11f2a1f6443088c50a561bac1878547279e43c42bd8a370a0611cc16e8b02861f0cf40b881a5069207043e987f7201e232c2ca8b1b063a1be4818830f197e0b147f48cd10fea050c7f585251b8d14ae29586d28bd70cf42f586750c8e2c8c8528cee8ceb0cf43ee8ce88bd72e443238b8285bb3fa458442c380f60d840c681f100fe0b7416185eb067a19d48528547146e4cb458f45eb8e8e032e065888e85bb01ec1b0818d03e201fc16e82c385860456375815b0d061efc0d0913702290b7603d807f05ba0b0c465833d0cea17ac37e86eb0e021c441ad929f263e4ad42e7868e8ceb2c6c32bc31d24cd17ae8528b2285bb01ec03f82c305ba0cf42f58b908c131b9c304870c883b1bac20e464f863a213a323c76b04a90eae19c833d265e151c1d58c628c8305641804625865a46bc19946218a8e) (ReplayFast.packedGroup 6 0x85474e85c91a0a06a405188028b931fc43f98f9b0ffe07dc1a085c50b921cda379c0fd00f623fc47e82550ae60db40fa871d15fe1bcc57b86eb0b491c769c582548de715cc07e807b0de60db479888611f6e07d457e82550df21c643a4902501f62bd433782a70d0d1bce9b7825486db0a9412ac07b01fa02120c6c07b010905f603d800281fb0ac415180fd00f61dbc12a800306d903f6151817d0de603f20bec17d279a0a8c533417d831a15cc0be45f788b617da386c12720251c1e093885882331e0c08c45e783b644ea2b6c09b0bcd10e63bb90d08223044421c45118df61442045c5b30115075e2b681d6880313ac20040ad86ee02b2235c56b08d50b460fe82d0817313c405c421982520862381c6ff215d00a6014917a8d3709cc34d417d81fa05f415186f38de62612380c27b06d21c42379d02310ca403c9ee417da79a05f4370c2a314d505f6151817c8dbf03ec03387ec82fb4f3407e902310c23edc1a9807b035e004446d87190df222a43a48a610cd203ec42b917f229e3d0c82f85230a6e0fdc001817d031e4f0c25842278e5e220a07ec2a315b603f40c6c777031903f69e682a314522b7c102886106a6089c008820510c23edc95a807b0e3223ec00188a90df22b548a880fb0cd2417c42b817d0a460ffc07e4227835e0d4c8e6917f019e16dc56a418d8dca238c1a781af0e4a0ccc0c68226825f04bc04d46d5862e327a369c07b13991b1e03d8b6a8d4b01ec5b246a380f632ba343c07b15f51a0607692688977160c54641b58dfa0d9c36d84ba831305740da4119a766062408c81cc8cfb212428c879c87773db41dd87148cf702dc31d84168cf3050c837860e8c4336d46e084111a551586260807b029215821e7cd331f560dec0a18621079d19de03d8c988ceb01ec655465780f62da2327c7190635191e6088fe30021188684781848a9f450c8a0405b80b63e222a5c54b0a9d015e7b3808f00ae016c7c6461d81f60512306c77515f9182653f831b150518062808149030d17b623487068bd715549ca45e780f62d8a2ecc07b1481172e03d8b5c8b7301ec53f40db81b602aa072c1cf01c916de23493528a9f153c08e410382060404721459f88e22a02212c16b0a0a4462095c4250255166e8fe8fd2868b0d145b2436f80f627220bdc17b1129049e1bb837906dd024e1ef803b0c32049c049911c82ff1b5c0bf45978baa26022cac6591219048609091ba815302a41368bfe8b030ef4258452780f62a22223c0571ec506fe29381be888b00e422283e1095e024422392e68af314948b145618c1e2b8219ccc5906723232297c07b177914ae03d8ca48a3f12bc97384b0899716bc1bc868f099514760ca84fa8a231b6438745098ae2165a0e6c1db039913960488fb90129072e0e581f289af0ef425544cb86ee22221d0c3bd0741111e02a8446888b0f84222412b82561ea2222c6a5088911662ec82730c01111e08c8090888b17bc125889a888304c42584345868a0d2c6544439806a49520e6c1770399106e5168af100da2afa206cb5f0c762da2202c011186218ec60b43d39a66108414843b980f615442a98c8e87570fbc337845b0ace207c41d88bd14c611021cdc1a506a90e6603d8a41016e2d7a073c48507ee039c318436599020df464643638696495a038c55500e2173c3884361829e143a0f3c66f03cd0d5606d866f0f9e10e4272883f118245421a3c0fb18410cf61978a5100de29fa197c06b00d22eca066cf8301990c860a181491f5a026a16ec2dd1b990c6e23085070df20c6a18ec45b0f4d0c6e33783a90a210c4e24090f4861f486c8ef430b816e2ed20d5c17b03563ce215fc1af057d029e02f855b014d0c162a6855102390c063bc848d1061066689593e303310bee0678a90839b07342dd42f3a30a14b2066c0cd06650b7e067902485bb15547bf80c70bce0e6a161c45d27110ad63b08d86852f1174742408b86ee022a016c411005909ee396867c84af153428e42318cf619dc34080670b69083e3718e8a831f4ad481d418d835e4cca0bfc41b0e7904de06c8f968247441c28441058de60e62070c2c721ad03460ae8300815b1e841dc8f9e811716842d7812280ff0ddc1bc888880f701fc03d808b015a034407085b70dc61dfc456848d08aa155481c841d1292041419e8137034a0ce462d8c63081a314209bc5b7067a1b8c3bf841d27c217b2082c5b70dc61dfc20e88d681c3034407082fb026e0ab419e93e114a6252408e8bd51e7a1f5428f87b3070a32f2070c361067a2e0c189860c81a30d843bf90c70a4a149c86288a501a218741a2833d05f62c540b8825d1e7a1be418e9017066903461b0877f218e149489790c5114a1f92065cf83065e16d2056c08b015a01ec03f80cb01a20cf407080e38eea448c371906f22d61c540ac8d45212503862aa93951e7a3e544028345067241c45d782a1096d03462aa9395067a280c06887750dc64e9410181fd1de22492068c555272a235a065c08b015a155403d836111b2034406580e10eea3e44371906f22d60c140f592dd008a21a41d0859b0b3e0a5a070c33d0672195c57640cb81a202b4045807b01c21dd4065833d0cae2c7a065c0ad011601ec068836101960a443a581ea81971bac7d5815d028603843ba8d3306c2032c2c280e3034a15541a281711e7a)) (q (ReplayFast.packedGroup 6 0x4c6a18cc37706ea0f8a03bc077063110e637582530e2a1bfc24c43f3845a37c21d7c72b1f3e0cca190c4f7033d0c0e3248f3b20164cf217ac76f22e1098672487351c99090600b800f000e0054130422982b61bac1148241075e1bba0c4c30301fa0d340c4424185ee090417a41898282056c37593950f7e08a40c4852506ea1a540c7430385460aa42b98083055e07b41a883031fc62b7a186cdeb0e6a379a181c0fd0dd6151c18183211fd24034158430380be026418f909b03723882130d2b504c10ac6282816b262e474a0a6c06701da0532120c2e921b905f67f18c1c82df06e477e40fd856203f43bb809b0e4a05bc166814f069a1e7c151817f1bde05f431286c9048209941814241801a058a0b7c0fd1aae026c27e824102260a8c2a3816e86071c3c38a89732015090607e877701360d34151817f0482050c0898f251bde413c82d424181fa0d341518083166e1b946aa930505ee157c90591da82df44545f9411f89fa445207ec5e505620d441f980fd054630e207ec43907e6020c04d84fd01fa03fc0d2816f023e05c488c80cf087a3d7c1518c1c823f11f427e854721e2218c416811e82df10e41f98547013613f407e90f110c620b40b782a30c8e19ec60e416f88720fcc15180fd013613f42a390f1034a47240b8911908ee033c43284b30c8e158c120866902de2612120c3f70fd6114c1d3881d061a0c0c154809900da090223bc0fd01fe020c21ec2a323a9047e05b863b05c2047a1f9c547013613f488a8438823f13f42a390f110c6383c05b863b07e6047c5fd4439810610e41518b488873020c21c84770e32151c04d84fd01fa43c44308fb701061be445487490cd210f497882a308fa13f42a390f110c6383c4168083167a13cc31d83f308321cdc28c84c317f510e6041843908ef0a8c5a2443981fa026c27e854721e221847db8863087211e438c886d21122194872882d010619ec454843d05460aa459e809907ee209221ec2a3167d10e604182a316750dc6432900f10c60e2c4308f95034a05240b5911b26d24eda15dc2db238505362d084ca81fb026c157835101fa44a437041138dca10e46aa8777260a406c4b9855f25dd03f604182a31479035e10181fd0225022619f8c8e81070dc4044808300f6035c07e890713c2277c0a6872508fe1dcc3db8c4b1946053c35e8c9108ee41a489c8c8481fb035c07f80890ae603f42a486ba81fb02241b8807b13be0aec07e436d80da10f206bc08306e2022403d80d709a612ea06bc083011215cc1b686fd1536035a23bd39d051a139a1b8c08900f606ac3a3836d829a0d6495a435780da25421a9c3431ae10be62ee82f68577022403d81aa84ab0cfc545414d81fa0a9c044818c81fb022403d825501fa0534156d2af195d0536044807b029a311c14dc33f19550536041939d019e25ec044807b040a11f4430935318820cfc64c40fd811201ec0418547035e4e744bd814d019e2a0c54680fd1511095604485730f0e01ec04181770ae2160c12a8141035e4e741ac897b0dbe089c0338157033a020401c934b095e0bdc6dd87030b35095603d80830112160c2b98787083a294c5468a89273a25ec0678599150508a60ad86eb0f7e1a0c86441c788fa167a0e1c467192d05be2ba84770bfa48220b1c01b06ea45ac0b2412f86a60392065c89114b1028e9588e80811335f4041c0890a0a095404140898112058a041c0830fba032a041c0a3011215cc0b781f500f6032c1ae86bb04520a6c09780cf173213dc3348a6d15c2408c432900f27ba2e9c4308839132e266c0e381d31fae310497e8371010630f2097c07b15c205b40048c430ac222d44438e748197028c044807b0ae605bc0fa8a6d15c2408c4308c4b0196311c432900f27ba0ab45d340cba04a033c07d85b71881022604480a301960aec17c812f26921dec03d809b001205240e142f981964dbc06580a3069e1c9403d8777269205fc3f4417d847a3a22097c77b2332194c364855d025d032e15d902310ca403c28282bd01960aec05182b1204631dc4308fb718e600440d783530506097438b86c111524f647a140cb85620cfc15d902310ca403c17c80a327ba032c1548bb0819706bc1a982bb204621847db816f014615c42b987190df21d24334835701f645fc82f8f4310ae01fc8a784ed0a4614dc1ff83f711ca467488384b102fa3d9c89e83952522472c8ee86c30c0a1b640654357a04621847db8865201e4f741ab82a917590d5e38c88a905462fa217cc33f035e0d4c15d902310c23edc0b780a314fa29e438c8a5904ba1b044548f4301f629ca15dc089069e06bc051807b05764d243bb87250136002419982f9029e37bc74086c905ca000c54c873d1d06466490542f981460a8c56642bb85f20d5c58f82bb00210d5e0b78a371646028c10288611f6e00441a781af04ba3c8436087171e8622a407d8b0e85f30cfc0518aef15da0be41588aea85f31c64051816f14560d3c0d7820510c22b347db825d11521b0417c8ae484ab408c432900f057902261ab808882df4f3403d816e82c701ec0b181aba6de02120b1c07b01462b8419f8afc81fb19bc2328162814709549b7825527160954153857301fa0db40fa86f32046218c707886104aa0b342a3856300f61e1c6b9835903560a0c12e9025256a1c5c75386df003e) (q (ReplayFast.packedGroup 6 0x234053807b13aa253c03480968133029c00b8067001a004c04c8063011e185c18c8455090e1b4c39d85050aee219480790fe8133029c03d89d5164a025e04b86d30e76020c158892c812f029c00b806706ea003400d88d924e605844db8dd508f61acc2408dd6802f029c03d801701320b0200bc099002e025c1ba807b11c2266c4ee87bf138e031c3698083125a3f144f085b30b4206d2063c9dd00ce0dd42d585a1146201644dd89d50cbe02dc23a863b1c8238ec243916c8133005c7c8837522d61b4c063807b125a271c04c80cba682019a063c97b00cd005e033897b002e029e1518002802f005c0f84099a252278200bc0a70b0a005c2d08067012e029c24680990b56197c3318585090e00342d380130542024430c90d102c625aa00bc067012e029c243848d001a006c00b85a70026134c02f8651018e037410e871301961c5206ec00d0b420a8438a8713043e032e17784f90339031e0068013048e0242062c25d0005029e093828d0ec10266033837506f24ee204bc00d002e031c03380c512f616bc00d80990596029c51882a3236e4e1404b81630542237204bc00d002e03142d780670036026416591b706b6031c4bd8097014f0a8c033837906ee086480c91b68133019c4bd800d002e031415180c70b6616840da9399012e07c413a845e812f003400b80c50546031c0338a31010a1e1c0068017018e021406280670b4e025c150930b22de259a04bc06706ea0034009809710460a84048409780ce0034009824d26160242042c06709061a143b0405f84f2000a01ec1b5004f1ba417c40118cd21a02001c07b010a03f49e68097007a01ec04280a70f0230c407e85710196260c06e8027013200440d7834f186a000c5f686eb0df21c642a9837514ca017c38884f90df61bfc82f84c9182e101405b8837068d017e03d8085014e1e04065803d012e260c013809901e2017c332811281e300f404b800317da009c375807b010a032c4c180dd01320044053870904f61e0461880fd0ae206bc61a871904522b6425c837501a20e342648c0b0bde17cc18d850901e23082089c097007a299403d8085014e1e0461880cb1306009c04c8011182e101405b84751c820f6c2cf40a7807a01ec04280cb012e260c0138099002203f40d7834f00062fb4375837504a6144438a84f10dfe17447c185b5200e0774264862714ca029c60b80b704c103f601e809700f6021401380cb1306037404c85c9002102661ba8777240e083a013c03d012e037461a800317da01ec04280271afa045a013c03d012e063456c80cb06f605b403d808511160c7c4c24003807a025c06e8c3500f6021416680272692000a04bc09900f6021407e934900220d4404b409980f6021407e93490022020c1148189155614148118865201e0aa4157809927b628f2065c07b010a0d4401e807b010a032c07e8c350226009c001c03d00f6021407e8bed0eee341c392818d029e01ec0428777007a03f44c18987000607640f18b4314ca05c41a587f5182e3eec2af920302fe1d048018f41087a0d344734113807a01ec04280cb01fa30d408c800303b2044a08cc0cb00f6021407e803d186a045c0e880110e3206bc5ca8ea9200e35f40b4878115b24f346188a65023222a48bf8c20823306340a4850100f6021407e803d117a22fc7bc900f096a4f6c81386c901323e946054117807a01ec042811396863f8c00890a90225032e01e916b022e032c61a80270dd613540ae8011007a046401e8983130e01ec0978084819745ac008807b010a020c06582290dd6062455584d502860a4c4c24117a2d600440be809722d601ec042817d022e078c0ee80110dd6062426a8aab02860a4c6b6417d80f6021408b81dd22d6004401e85c882333f8c5a14117807a032c11481ed010600f4375807b010a261c7f3852509aa05540ae8107069e048c8ed40cba2d600440138097867e020c08c40278022009c01ec07b010a025c4a481170f0600f47d981e103d212dc06e80cb087201ec154808481971cc419f80cb166e2fcc5f7839b17d1037603d83510109025e03d8085007a025c3c18d7f01ba0bd4168872702f90bd63c188ad01661bac9f5417d80f6021401e8fb303c212dc19f8119966e3f8c5f940dd80f6021401e8fb303c21e0c6bf81e90aaa12dc2a987311a6614b4375814301ba0cfc2cd80cb166e05ac05b82c3034a06ec5f487cb24fa403c8138be481bb12dc01e8d330dd64fd201ec4b700f602143c1818d061e12cc01e93a91a3e21d427f817d0bca037424786070c2a2cf460c8c1305ea04641d48c1d0f922b4a30ad1750079181e03d830f007a0ef40428d1f0f06463430345e580f60c3c01e83bd010a347c0c6878300be17941be8ec30c0f4f8c05145e580f602141878d1f02fa1e0c8038b3c82fb01ec042835100f60c3c0428783007a0ef468f83bb031a12dc761837d02f917265a18fe318690c3e770808484c703ec7a1830e8247098c091459f8d2e18ec25886651c81166e31b84b6831b026c0c6459980f6322a2c1c55d24d515d603d89d088c711a42318c8089e701ec4a644e78266161430a44d3850209fc03f44cb9ef20e2c9db92db04ad12ee375862e81bf03b406f414d8b66053224cd0e723c111fe285836285ab01ac16a418b82da062a23bcef51bea08e476e443d8c0e) (ReplayFast.packedGroup 6 0x19d438c82bf034a0d8a05ac0ff0aae0b2c33a8687060616240f5850113a6273c20184b30ace1be40b6830f22a20f3464b86710ce6061c83687d711161b3442a87bb0f82206c81f90410f660e1c21d843f016a227a0c3c6f90ace0c0c0b6830f220a0d0c0d78227079a325c8a885010292155c25985750ad60c7c2978187060e0b2416381d90419061e421884d207e41043a283a7190207e40c3420d8ce619c40d782cd13a6273c25a82570d921b34365837b0e2208dc2ff84f909ea08743f181e907c6084c00f8463041a3bb2187c501029212cc45e88bf1ef2403c40e8257204e061c1d3837b27623202183c0c506590c0e2808149096612042498c9719020ea416a42fd8d4e000a17cc65d00050bd602782c10543000c3ba93d6809f0b3c05382c1009e19d403d8c8d0ab20b44001872522461dd439f87410d9218d417c936f16cd062e3ba82f4809f029c168854b05fa01ec05382cf05962d9c02782bf15f5013e0a4850102da013c3dd8843204e062c30084b504ae32042978063208d013e64680b70a0205b437c8003139e1c6425985671f6e40fc8a885e90cd2013c28c82a10f7a20b47bc825706ca0c0c8e884b48607115422e8329192d0a86280814903160a84297404f8a0205242598f730996214c40186cd0d961ef4027860085fb029c7f182ca85f302dc22a8323098a4a0464b42f58dca006a16ac5670df205b4800902684c322b42aa906f0dc645ac39082d51fb61cf402287230842093c130886a84f309e400142d5a40e1bb469942d180f6327a167c0a70026149a060c0c100050b2e03d8cac854b029c1528775055e19d2152c0a700fe0a943b2833f0ce90a9605382bf0f0e000c15280030a5601fc293807b034a32b41658c9f09fa053c5fd8def10fa3232165c7250a5601fc37186a71a120ce215fc07b057e0a8c04182c1814e14aa15fcff505510abe19f807e855301ec151c0a716cd06b60d6801c824707cc388400d801a048a13cc00d09310986006830284bb00344b84255801a296a07bc00d01ed094e006870081cb003407240e7801a039a066c00d019909360068944846300342d24229801a214210fc00d08d50876006840083af00340eb4219801a1652107c00d0ef907ce006900a8173003405c41ed801a229a0f4c00d057d078e006910683c300341f8418f801a063a0eec00d152d0766006836883a300347cf41cb801a0e920e4c00d081d06360068fd2831300342c9417f801a199a0bec00d2079058e0068ff0829b00347c1414b801a3e12097c00d1e7504b600685b4803b003400e412789da067a08cc00d075d045e062805e822701ec5af4109877a186207ed2d518fe32542308ca481e33d0c90d40df801a13ec28481c91eed032e03d8254818f4be49a58a86813309c47ce409788ee0bf411983f2803301ec05380190132276200cc07b014e265c00c81fd0406020c4958171018e271427e80cb13be097c1a180970fcd032e27e80831b5a24aa063c0a700f6265c0fe82030dc60b3a04cc33f132d025e36482ce8033029c03d89970402080c00c892b067e27640d787668033029c03d899703fa080c16780a700f6032c00c8171132e031c2d885a30d92026404b89c50dea07940a787e70eea237c27f87f5136a3d444dc4099814e01ec4cb86e30131006605389970032002c0af88fd067e3b7c4ec906f1389037615080028197080410183430659031e053836e81330cfc4ec40978b62168c7c886f481172a64001407f814e01ec62340678a4a473a00dc00d0e7a165c2ac936680270a94001400d814e004c033807f090a16cc006801b012d01fe03d807e810b4dbc001407f81160214369873b00fe27544dd8471010624b4065932b13c1025e06f8126811701ec042808b0da627844ee80831fc624b2045c14d00250216254801280ff1244009401789961f42009c07f0026029c3694013810a005c0068013012e03f404780c7014e019c1ba8949091a1dfc456807b136e26ec35982d4810b029c04c407f812e031c05380f100fe238406e808b11a901fe04b808b012e03f4053807f136e11e4063806b0ae6005c0068013011e019c0f98de30906052a03fc0f1014e15cc00b800d0026025c07e808f018e037403f808b03e6498c497407f818e141403f80f1251203744369089012e03f405380170116019c1bc83770d52033c2b9800d0026023c1ba81f3125e01ac23c8085060e04246f089310d5e10446f340f180fe03c404b80fd018e019c1bc837713de23c423c91e710da422408986a9019e2102089c0a701e223c404b80fd13de031c2b98017001a004c047811324c503c604b80670e560c5203fc09700ce03c403f88f10c5623ba03fc0f10ae6025c08b8017001a004c07e808f018e019c1ba807f22d618ac3b986b10aca27ba03fc017001a004c04b80fd011e031c05385af0b66168451289ed0ed608c4931807f03963d4a08bc06706ea0ddc3e18ed3144903c603d80f08227022c0f940fd80ce0dd419b40f181e2025c053808b125903c60638505012e029c1ba80dd11c227748b58373138e26ec1b891f281bb14141a490e9025a230c3a686690ec201fc22a80cf09be0e22063c0a7002e031a04bc0a7002e025c063c07b11fd025e0538099012e050c1ba807b0292051c4e384891335026603d88e0812f004c00680170132))))) (q (q (q (ReplayFast.packedGroup 6 0x13b425884a70042114c05285ef0ca1029627684e909d614a401184b9110209b401785310a4210d408e805100c212c401081330882049c253845303fa12f405285dd0e2207243c386e5080a00247568d5b0822345a052c023097222043104061897214c42908435023a014435c862080a3060c6908d250812348a017c26d005d011e25c84bf024e0582018c5350a62011a017c4b9097e086c018802e808f02bc030402f808e086c299852100a20bac3a18267042e00bc17582cd0152187c05384b90046220439a85c1054a0da43fd8801086e1e5c924863f013a0df46904051a626086a023c21b008e099c16d4047897212fc018c04305d20592014c0dd24bd008e0118029008e12e4011917b0926125c1ee842309da00c4177819d014e07d405240318062008a014c4b922f614c427485210052099c2194047804614d42998051043a0ccc25c802322f607f425e80470c0a0932023c023043a12e48bd9219008e177c0fe8211017e1814580829d0532018210ec269043a0842018c0dd0f1d008e018802305d2086e29a8533042e0cd2011c26f0062008c17585350a66094419a402d866200b2011c267004612e410d811d053636cc693841104da36fa14dc21b097200c427482e707ca0f9c35b8023023a0b341de829b014a04cc05b8a5285373454690829b24a61cc4266429b8972148404d85330e86349439a824b80f6328210dc3bd0536092c1de803105360b34136821b042e1cd4017809d24921fcc3ff82a4853709b414d821a85cf11640118533097214843a180a700f602a416d87351942323c12585330a421d0c03d80b7030604c454542db9a4a06e46a3429b9b66349c016833104df085c017424b9a2a130c69040a99a9206e4693409f8972027c03d83db1885027e04f8d4905b2369204fc2db05ce350a018c4b9097e4b4413384e900620f9c1f285d304da02948b480a7026614cc25e84b909d614840fa85850e821bd4387403184ce13a41e083e3014e04c4018809f014b345c0dc8d3a813f13ac0fa85850e2500c601c8535042e14c413381fd097e01e400e80af0a660a240c740238a621484011826d0869008e0fe84bf09da09540118079033a09a429a8533097212fc9138b06804709a4017826f014e103c2498495092e100c1de84b9097e13a40fa92a90062359c6ad8d3b19ee0f9c2e18023070e206c442829b0e6a35bc3858d74806307d46ad840303fa12e425f8039049605846b18d3b0b7a00c41c38813086e105413780a9014a359c017809f1a5d10560dc8d16881f14c4290842d04de10ba202c09b00f62bda200c07b15c10fce01b801c87e3056c26843db9ab634ec2618d6e80c313b427484bf00c10f3e04d8c42802f069400b919e877f029c53643af8a1e443420b41cb8032072a1d2c1f900fd0e6e2a188e8869b16c41a6437382e20dca02bc55500ad048e083812280371dd400d400d840200321abc47b06ad0db6230836c8713115c3ad40d781ae0062019c0332525041e083801886f347f400c43778a0e0f3a125c24b0889033695a80cc815b13a4056437582e213fc1b9c3730a2a144c1b143738ace1be440e84ce86e301ec63d436f81fe01ec19e434f80f60d3a02dc3f70aae016a1b4c07b19050186030801c86cb0cfc5df433d867a106a1a8c5df1a650d3e19f8b4a869b063413d4349976611bc5da409381062a1a047c5d10125016e02d854f011d016e02a805a86831bf430941c394a629fc1be8a8080fb01ec03e8c9c818f0d040e180c686830d04543847505810d0623984711511070e1a481c325e2071c64641c38682070c54443498582322c9788340868f05f498f42cb8d2e01ec1654341868232542348a86868311f42328a82859748b42328c868577072c85542258dfa0892152c07b06810a6e2e18644846306bc90d8766817306bc1ac91b4809f029c343404b814e01ec0258c47053601ec0258c4705961c9437c804f01062d9c0d28171212a0d2c3e9900f0fee4f7c57d82a5205a327c27e82bb0fcd013e03d8575009d012e03d82cb0aea012c5b380b90462013e1608261009d08c60d293070696472436a8afa817301ec0258b67059602e44618591015502e6165807b19561c640258fb516cd012e025807b059615d404182c1059e013c05984b90dd634cc022815501720a0c062823103d214dc27b84f903c6037c05f8070817315d41308cab035e1bac699837b0166055402281430aaa087c89e8c8d016e0d1c45e882d22963dac22a8c97076203dc228870d01723e321a3c1af23260d0c1418227029a07cc20a43399efe017a130c77504c1000e9cc8002866f160c001425584aa000a120c24100050336066800286130c24001424d849a000a118c231000508a611480028653202c00142838506000a10cc2190005083e107800286334e2c0014315a382000a187c69b00050c0e94d800285eb496c00142b7877e000a157d3d700050a9e942800284ef4a7c00142759eba000a097c12f000509ce325800284e31924001426f84ee000a136c2730005085610a800284d309b4001426784e2000a11bc2750005030e0618002843b09bc001421784ce000a109c269000502fe05f8002841b0adc00141f9854e000a0ecc65b0005061e32c80028177085c00140b58176000a027c2c1009e029c16882cf05ea19d415780b50596) (ReplayFast.packedGroup 6 0x1ec7f18bbe8463029c03d9377178104ee053813a843b029c03d8364807b1bf401e421b814e020c2cc421182ea05440ce4165814e01ec96b413b810631fa09bc07b01063252082c0f317810306001872502760be402f80c10162029c2af8165097e06c41998631068604dc0e78104826f0be402f80a7055e02143ba83c2820b1ab41d2807b14da2d2c6208105034a04da0b2c08b0d9204ec17c805f0182029c1188165042207ac356840100f629b45a587cd188508460b2808b05f2017c00c82550e4a04ec90d93930ece1a54157808b0186030417c87b1037e1ae414582890eea147a0b2d06f0277022c17c805f0276030c37286e302c9082603d8083188904ee09d813d0ecd018605380dd00c1080690c93c12419008e05393770045078639585590ed23f6c40c85d503c1079e23a84730581078e1de910083af10f40c441cf86b2073a0e9cb2917824c1c5dd41c9a656143423f410d86de04320e1c08315f107063528471022506ae160852700f6325c0e28b6683070c2c5284161994e19d423e80830cae058433b80d90a7d0586653867508fa020c32b854726624cac351415588ba074a098c4b3036e0eaa082cc4108d229b207bc1e303d900a6014805e819701ec5dd4051816e014205cc0b70aa2214c287837d0cf9024e03d86790ee1006e2ac843d00361b5c13c407180261cac14180a726ee07c202cc463192e11ec63d400d819600bc38f937704be2a1c1a183c514a613f4006814f148206940b881c10fce471436482fd150100be0068a4100462a1c2a3805914a62a3446f802f265603cc54586690a76031a02cc023150e13f42a08a8d222a003452040238046237c02c8a530a76060a02cc00d14822a3402c8a8300e229fc8408957151101c602c8a83001a290454684ff07520dca02cc3010306294c2ac877524fa36a453f8a81001a2904546866110861364287814f14d9011e12e92470039008e5468a8b039200360d580931fea024c0068a5300462a3403886f9096600c4280814902da011c4a48059098e2a045418a7f0a1e41044214047812600345298023151a2a2c03880f6801b00340118a8c801b1d1c04980b90262011c2f58a891516024c018800d01ef05840f340b994da0cfc0428a8a80474ddc049400d8046034405c8a8d0e560d749c0875f001902e6049802301a204142aa84b911be04c45458719035e02e42c280b3043e055453f831b1506075c07b870c817336a47a88608808f024c44e81db00622a2c19f8a6d0302252454085550dd61dfc88f911120721234528833d14fe2a0c023837680e3024c0ed84c100e2011c06e8a5080e3024c0ed803114a62a2c38c86f90e8e159c28084b302da1f5c3dd8fb7207e45441d3866903f22a244548a830d1a070a011c09300464ddc546402381262a040118a83063a263454540238126076c011898d0126121c2aa88df15160cfc536835901f64f0c3834023812600c446f8a7f0a0e02e445f900f057a29b405986eb02aa0574011807081731be4049855506b20804545813104c602e2100c0fb06b2454433488570a6e0a0a0e1ca81151a2a2437c80930c761c645298ff5006205b40a481c30e924414334834301f6215c7ac914f07da29fc22a83c88387294c45e88bf1ef2403c12b860106f649e40e141e795022a345448719151a409410580cf1506079c81b88a882c32a240188a8b151a1c64518863d0c1104c637892bb116205840ae8131151101de0a080772546063a0e4cfe31481060e46f826082c31a5c46f8261012504c6840864d026101fe2aa81f900fe060c62081c9216a4af453684690402082461f81d31696076c7c88c49063a058462542098c7a124c104838d1fd2065c38583ea840307e403f8183188215540e490b514da11a42dd8f51169630fc0e9c551016e0b0c14b8143105e0bca0e4c1f9003209840c18c41187a07e403f8c49039207944508c3f09ba074a0e4cc49187a060c6208a6d040207245a54201989207e403f937718961c6437c8a91019e16b20e9d3771895060e00c81f904c2060c5a58c49039306949bb8f2b1895060e00c855503b605dc7bd8a3123f24b1c0a980f71521058600c81d282631de439e412784ba0ad2052c20104ca0d1a04fc34914a1026e0418bba80c3025419e805c80a318ec67e4047863e00c2021c07b13b100c6053807b145900be0418fe30bb1008e27c81e8804312e4017809b04ce09b401784b9004622042988521086a04740288061014a0084168803122d2101402185851d5a18ec3ba824a808712e42988521086a188408e40318a42008425c8023110200bc1368531086a04740288247026202548b384e70c41008601084eb0062091c92f87108063010c25c8023110200bc13680610a62148421a811d00a207f425f8047026612ac12e853104da148425c8023110210d4017811d00a2018425581fd09d2114c14382810061008625c8023110200bc13680610a62148421a811d00a2049c2558131026600840218046804312e40118881005e09b40308521014a14c421a811d00a2049c25581330b161c2c09884e909d613b429480210ca217d40fe809f042e085401841278a6612e40118881005e09b403085d3049221dc298853509d2114c054c27f05120cca052c4b900462204017826d00c214c42908435023a014429484e909d6)) (q (ReplayFast.packedGroup 6 0x3242168c0a7190d0b260538c3e857b029c5af42b9814e323215ac0a719150a7605389b88537029c5434299814e324a14bc0a7188109e60538c9684df029c64d426b814e2bd2134c0a7176d09960538b6084c7029c64a425f814e328a12cc0a715ed095e0538c9c84a3029c64c424b814e32aa118c0a71941088e0538c8e843b029c5794205814e2bf20fac0a715f1074e0538afe839b029c6224199814e2b820c2c0a70f0d060e0538b6282d7029c5b54165814e2d2a0b1c0a7155d04ee0538c4a8237029c654411788de4a0a086c2c90659021e0438058820b0e243c4869904d503f61f5805881cf18f402c40cb8b0a3842063c3f70322016204ac5f902c501d61ac830680b301ec02c406181ba026a00bc569233e005c3e887330795016600980a700ea01649bb8c850eea29fc0308c3d010a0abc2e582d318f101860538075136a062c02cc1f9014e032c5ae8075190203f453f809526ee3214073805908aa1614812820b019e031c2db80dd0f5a043202cc0a7050614dc14a805900c102560538c8300ea4ddc19f8c3d190a1c6407e8a7f1902032c5ae89b506b206bc7fa83070506089c1538af10d8a14dc2c386f908aa025463c84ab0c7603ec42b81d50cd21a4427c811b019a06347ba839d0bf6485c05d85e0812b029c1ac8307058e3fd40d783cd0452031c06e88a901360dbc04a88bf063e373480781b9030903f605380cb16ba4f4403a40e7814e032c5ae8ff500e9032e0538c83014e01d49bb80fc80eb029c4da81f900ea029c57880cb0a0a04ec2e5854701ce445464240e79ff6029c57880a7190604ec2e580e701fb3f8c64240e7814e032c09d85cb213a0d0c11286690d26031c60080130b7101d605380e71f2a04ec2e580ab00ea3212073c0a710c23204065813b0b96151c79882050af631f42dc80fd02ca12e42ad864101ce0c0c64140e7814e3f8c642872b01cd01d605386fd0276172c0b8832506864cbc12f80c71906034c2dc80752555032e053807b18fd031e0538370817b029c0fa409f8bfa11ec979409b80f6029c08b8abf013e026c59481a5019613cc06387dd0a5e02f44308f95020a097c098c34321ed041605380c70dfa027c065854701362ca40828a510e564cbc43d8bb6820b029c5df84f3022e2afc063833f174e01d6395835b007a01c43af815700ea063a05ec0a71e620e6c10283ad17722ed452880bd1765031e00980a7013e026c59480cb178213cc0828fe3039244a43348bbf039a031a08bc0a7013e026c08b9331014e074a08bc0a7176e027c04d8b290196151c0d28117014e004c528411782d6119c7e587ce813f07e4053807b03322efc118852f013e045c2438493176e04c45da4117814e0664118809f00f62efc19f8ba70a5e1c6408b8183176e04c45da8abd177219bc45488bd117e3de4807816d0966140412b860110961ee20c1c0a7033201ec1258b2902570a0c29b8294813f029c03d8199177e14bc1288a51022e06041978095013e08745db805d09022ed40c1863b044637340958e128447029c03d8251013e045c0c0809514a20cbc02e821d176e06641188bbf0b0a3f8c1058b28843b029c03d8117176608c40cc8bbf0c9e14ba0e6c53b1771027e0538bb314a211ec04f894917790666053807b04f2029c1288117030206f415c4117814e01ec08b8bbd0332201c5df4199814e01ec1188259014e01ec55f81db043a2ecc1288117177a25240c18bb5113a2ee40cc837d0efe01340e693e51c790876053807b022e2ef48408bbf093e2afc11882652249045e053807b157e088c08b863d043a09bc5df421d84d2448a08bc0a700f62ed41348263176e045c59481db02ee187208bc0a7034a01ec1288a51043a2ed41318bb7076211d40c1826904621d1c2798141020a19841b18669105e0b847c381270c6a3c3c10a811684c7029c118874700f6098a134c0a704621d1c03d848709262edc5da82638cde098c053807b046204c42bf8bbe843b029c03d825114a22e9c10e8269090e124c5db8bb5052e055413c4297814e01ec5db8ba704a229445dc814f058609e60428b2884d3029c03d8ba722460872111c0a700f62afc11180a700f609445288bb308f6448c5df826f0b12155c0c1826884df029c118807b04cb076c12ccfe31651088e053807b04a229445d9847b04622afc1328bb5030609a40ed85851652088c1698ba68447029c128807b03062ed45d98abf14a208c43a382cd0bd62ee41dd837d017238f4780814304b223d4193896b1c0a1fe4082924b0f22088c77b4269814e01ec5da8bb31f222efc31d833f174e17ac5dc93ed06fa13141d78ebf1c4a1b240a184a305ed0996053807b04621d1c1328775177e1c642408bb70cde2ecc1288a51020a1be459482fb07050996053823100f612045db866f0aae1d1c2dd8263820a2ca2128c0a700f6094413193a3157d098e053807b04a215641318bbd094a447a131c0a700f6098c5da82510ab213cc34b8775224609849af848f17722ecc3168bb684c7094424d912284a3029c03d82510aae126c131858884a3029c03d8bbf04622ed41348265224a14bc0988bb708920942098c0a70c761c642a9807b07de116c2fb831d105e2ee4098841884d3029c118807b0942123c2528bb3176e13742974265814e01ec131c1df04a32ca4125c0a70462) (q (ReplayFast.packedGroup 6 0xc2a125c02308a1012e02c91090605004e16783c3002606f402582bf017a1e1207fc0230899004e167804b0dfa0f0c160801300f6092c2a2804b05521cac997887b04f1024607f8090870703fc26b437f81fe16021a0c0ff0681023607f808c86ef03fc25641f181fe17320f5c0ff03e102f607f80bc826b03fc0f5400d826a0032166c2cd00190b2e165800c810f021c0064373893600321aec48f001904a6094800c826704cc00640ed81da0032074c0e90019077e0ef800c81d703ac00640b5816a003201ec37900790d362378442817311bc05c429b89fa0a6a1a5c6fb0699046695a811880e3020c03842618a7609821a4c691263902461de809086830ef4257431b877a0e8a02cc3e900b10c2e1f1805886070f9402c42f9872a016216ec38d00b10b561c88058859b125c02c42cb8916016215cc3d900b10a8e1eb80588527184402c428f8726016213bc38f00b1094e1cb8058849f181402c42418c16016211cc3df00b108661f0805880f301e402c408181020162103c3b500b107be1d98058839701ec13541c780f60b6a0e1c07b03a506ae28382d482df0edc990401380261d94025401382de1cf417c839900260b3c02582b925da08640f381f103863b320b7c04b02de1b941d2416f859a072a008c043067e01ec0e68011074901c600880710ae60d6c3ee8013044a19a434981aa80e307e4025401180f601c40b781ef0aba45ac83786e306f6050c022808b1e9e093c0e3801105b5071e1cd847110c6381c1b2401180f6072407981c700220b2a0f7c07102de1a5c2b98043030a08e420e86eb03de031475382cd034a01ec79581d30a0a427421283431f9e0c1c15387f11fd63e6c0a182e91ec20a4c1038e9c8473010c038816f034a01ec19f82239e5604ea0b7c3c50dfa010c0b7833f265e1cac2a3807b03830a5c43d836482df0d6c95a8341078a1a5c0da849d07960d6c39580c504ee090405d805f1fd6004c79140718ae601ec17781c1008608e4395835b06821bf411182b3265e059434483db036a01c4129849d022a026c08982a302de0a4a11cc1c1008601ec17785730d2e158c1c3821b030a1be438c8165083a1bac0f782a31ae63b64811850502da1cd443091c7207e031476a8fb706860e9c8ed915111520c1c7f38feb0cd20f6c163862902ba08c68588046838315cc8b5906f0dc60dec0a1808b022607041cd88632296004c1ae4223878a086a10fc01303e1086e19f8042840b1b2417a809a8227086c08941b780b2128400641918c76116c1f785510e320eac2fb81b7173d058624f8058824b05ec05385031b5a0f6a071c07b01c617ac021833f00fd02b62498058815302a476d82331dc902a611c822f1de5016e132834b04dd015e234847500f60b42021c36500f6010c0fc816080870c6c0fc838300ae0314021805b051a04947aa405b8086121c7ac81910a6e14e40544057843e0dda021c01300ae0dcc0d283dd06ee016418d83ad0ace01ec021805b146207ac37c8171099e03cc1b186690a261c5c35f83a7015a207432084ff0461016e02b837300b2003403d8223069206940fc838306360eb418583030cc203cc1698363105e19b433582a50a2e1c6c3fe837f10e5015e03d81f907060164006847b07ba0ddc07d805b044602dc7fa820b06b208141d7905f00d608c427c805700ba16147ba82dc80b7003402c8557090204dc102805b051d0f760fc8383043e0c6e03d93770fba05841b2421f875a004c006807b01b60dcc2348ff5035e0814141871711520c6c45f88c100b2403c3d9807b040a05b4006804301ba026c18f80690fae47ec118821f04450efe55e805887630a2c75a436f890e01620f2c1e500190d96009800c868f004c0f542d985ae0b6474142f380f60e1c0e993f305b50aae2f985ef08a10a8e03d80768537150488941c38d264bb4256406f80d601bc00682ab013506b61f3805882f701ec13140778386058a018c1770061013e027821d0c760812039c365054500c60bd81ac805f0b94039402387620162006c00d00f6008a006c00d00f600ba006c07b05360bcc0068031068e0dbc03b81430292051c52983bf213a0d0c199c1b5054e190a03bc00d00620a6c1498060801b0d1c0f8836f0ade01ec179829b034a1bf400683bf022a294c8e483430e5601dc01e80c502ae0464199817926ca14d4272819e831f1cac0c743478a920d1a1edc07b04c90f2e37586fd24861ca21e1d37700950ae603d82b8877701ec10e43b980f609ba1d7c223022e081209bc1db0b11029e05381368413029c1044161814e05820e0c0a7038106ae05381aa80fb029c03e4345814e0d120e1c0a70385024e0538092801b029c006402f814e00ba03fc0a700fd010e05380428113029c04443ad814e1a8a1a7c0a7069d0ab605382ac8227029c089439d814e1a921ccc0a70ae90b2e05382ca8713029c2cc41c7814e071a1c3c0a70d8d0e0e053867486ef029c33b4373814e195a1b8c0a70ac10dbe05385d886d3029c3064365814e10321aec0a707310d2605383b8868f029c35d433d814e183a19ac0a713810cc605389bc865f029c4cc4327814e26520f8c0a703e10c2e05389da8607029c4eb4301814e26fa17dc0a713950bce05388de85df029c49542eb814e27220f7c0a703dd07ae05381ea85cf029c47e42db814e) (ReplayFast.packedGroup 6 0x20bc285851704c61b8c8b5906f01161d0c1bd804502a60ad431a841308aa049a029c07b00a601f618b81850839014e0e68085043500e6041807b00e201f40c1803904be07e40098471039100e6038807b0106060c1ad86fd044a4cbc3348299006f07141b240318062037404d81f90026151c98483648063014c018839d030200dc1b280bd01ba026c03481f91bda1e140c2403786ca03740298031073a060405e902500f602f40fc8013039e07c4175827f051a0a2414280fb02221b7c1318037007211a4051805f0002061415c821906ee1bf415981d90129023e1ac80e480a700c4026c085073900c603d81f9009a00c41b2801308aa11ec0f38469051a0ad40638262806301ec0fc801306ca037404d8031009a115423d847508d20ad407f8262809b01340fc801306ca037404d8031034a01ec0628053039a051c0b387bb0f7a3e541c5919f20ae0d0c15a8275061e0302029c36501ba026c034807b1ff6000c08d82b50cc21eb48fd404d86ca037404d806903f2004c018807b00863f8c08d86fd263e4cbc334826308d24bda018d02310da42242a3847d00d24efc158401f8396007c14b833f04a202141a38f90803f0c0400f818b04a1007e050808f0a320c040b6937704de1be4018826506b2154c01781f90026007c16880b700ca20bc41980c5054e0c1c8228fb7201e0b14163831122a21f5c81882210cd20a6402486df053d007e04781a9034e1454180816d26ee09bc37c803104ca0d640d7802f0ace15ac0fc801306620cd40628283060e04342998537058a0b1c11480dd006609a412680690bc61bfc026801f01a20a64280906d0c02222c2e386cb0f7641147db903f062245440298794811f05b49bb826f0df200c4132802f011e454445f900f014202743eb903105a20efc14c408f811e0274050c31f00c102760fc80130062099401784750c76100c1ac82a702da06bc398856b073e0a6409c8f02811f4ddc13781f9002619b4335803104ca0d640178719060e0b1c14185370a660314086830102da06bc2a985670ad60cc419a82d1045203741348069063e00cc12686ff009a007c0688299096641b4300888b0b8e1b2c3dd87c110e61e3440187b312a602841fa404d86b206bc0f680e509ee037a019c30900be0ba49e0402f83be03a4812402da6ee09bc01581bd026a3e44017402b80560a5c016937704de0cfc7fa825104ca1c943ba831505a60b42016c033005a0ee2019c0a704ca098c0389129053100b6015829706020aec19f8250805700ac13281a50066098c0f58547022a0a64798886110c6219c7ca838b112601340a19057037637bc16880b10d9200b415b842b0fba09442fd80130e6a1bda026c265033605a4192803d00b500ce015826500634ddc26c826f005f3f8c128402b8602029c0ed85e70056013401b803100f200bc7fa80a6805f056c14c814304ca02e4168802d26ee1f74131834103d611e4000402d84de3f8c00182508057076c07a80ef0bce01349bd83f2804b04ec3378296801b0aa4000800d08fa0d92006c58d000200341c4847506c900362c6800d00020d94234817b01fe008c527400d800207e4009847b06c9000675580010fb610dc03080c5005a3a6c752822d1d3e0a1c76482850b1e3962000c02d1d36000475e8399006500060008233018a00b40008e9b1d4a003411582451d563a7c16b83c71cb20bfc017400d818a00b401280c10002003411b8ec700861cd4766870b1d950036000802d1d36358471381b9013639dc0478de3001a040472c4025800200b474d920d041a378c012802b1d8e17140fb87db086e03142be8ea4805f0a2475a402b800248346f180c5005a3a6c75282371c4e003472c82851d3e102c1468ec8800300b474d8ec50b7e031475281f90002017c71385d7013a00ac017820d03ee1f6c3ef84370ffe096c152861b0e62197a017c001005a031402f8ec503f2004c1008d5f1ac2030421382d5071e3b340c286fd00220d6c062811880033b140fc8013040203140168d5f1ac2010411b8ec70d323b247668001018202fc214841f071e06143aa87590eae14f4196813f04060074008c207088e0162000c1f9046e3b1c762802f008221e410682911d9a03140168e9b1d4a00043988735030a3b2c9c086eb002108360168e9b05ca0b8c7658f7d1ced000615287fd0ff63e6c21b8001253100be062802d1d363a942ed8ecb0e6a0b9415287fd0ff63e6c21b802f0003000492442018bfa0182016c0c51d4a357c6b0826704da389c763820d048e00e41178ec50ba60f0411a869704023af401681090be2111c04883648403023c1004235845e3b1400982338d6a3b32117c20d048e026c1368ec71d5608d474f8287072e3b22106c26d1d8e099c7138de3001a3964755822f1d8a08fc04d820d0486004c74f86991d920bfc1d8422f84920a1474f82330135040611782851d3d0036067810100190e6616b8eaa872f1a641544279849e09e21cac0cb1bc90e4e34b85fd013e0d048be869e872302b42c3438f815a162207fc3f701fd0be62aa806300d602b416e88ad1fce1c2c07e40499efe05747b391eb05f20122065c06d08f6032c02e438d888e13ec04882a286e7008c1658450859f0dcc3a842c1840e13ea15fc0bb04ee178215bcdef05361b241bd82b6855307e4009427983de)))) (q (q (ReplayFast.packedGroup 6 0x82c0b78585031a3852001c00d05520014013801108f6000c06e809b03e217f403681af06b20a0c06280750196017495a8537058e16141148e15006609b4374800f012d000e154800d004e000c02180110062050c06e809b0e6a1ccc002937708f601ec2fe806d0d42223444b8fb7019220a426d902703860f34454801e80631b24002847b05ea026c0f885fd00da1cd435088970f6a043c0dc8dd70b0a376a008c005015a00342b5803104ee06bc1ac8283044e4ad4396814d03e6093c0084031806206bc00280ad04f2155c01a827303b20d2c1ac80cc806b019c2168d0307f2077412082be806300142ab8391015a00342b586e90db61c143858011835e0d6414180cd0a6609e40f7801105aa03740468058804f00147c88005001a01ec3a88481003e1e1400680050aae0e3c3a8804300f6009c25d80d10dd600c4173808e806310840028557071e01ac18680dd03e1009e154800d004e08040358507075211ec03d83d110561d14018825f02da1802018c47b0752141c03583d110420b7c423402783861be438c82df0b5900367fa8004800f09fc02f4005800e00f401a8031007e0de4002803900f60504006816b023606940b884fd239244641a18045010e020403c81eb01b2074400e91370056089c013834903b901160038031006a0112006c03f006205040038035001a011610f81a0801b1be400680430e32001c01e803500620de4002807b010e020403c81eb003a066c27b80451186464c8a88669216207e402d88a90025011600380391fca16440558f310739001e01a8031007e0de40028177033a02040708006807b00fc01a803c807f011401f8208808b003402180390a9a01ec01f81cd02ca069411186fd0e564cbc0e0403f801a010c01c86cf007d00d6002800d008600c403d803505d600fc0ab8151000e0e747f1811b036a1ba4120842a807f003403e403582860014006804300721534259807b0ac6020c7988def0d9e0a6c430886306f60e2c399803502ca06949a8923304460314401834301621bf4395932f07da101c8ed8297059221ec166842e806b00e40a1800d006200140418def0d920a6c1bd836503d600d40fc801308fa000410c87150856061201ac1070642067c8b781ad20ee09ec149824106ce0612002c00500723cc4433889310da422443290e5010613fc0fc8365002611f40f580dd0002026c1bf8953019e0e4a002c00d00860cfc018807b05d60734002836503d605dc01a815702a207a201ac07b06ca00e40fc801301ba026c06a82b5006200140f58177001a010c19f81cd007e0bac260819d006a09b410b82150042099c048844701760c6c2bc843103e618cc3458340806b00c403d803909fe0034021833f039a00141b281eb02ee06740fc801301ba026c06a82b500da17f417582f705e21b6c01a804500be18d4126867f04c60fdc07d816e808b05dc13e827f0656075201ac031006a024402a939c801f1aac2fa8108800f05dc0f44005800e0d94018807b00720034021833f039a4dec17581f901ba004c04d847b01aa000415a8341001e001407c86930516061407283451d75003e0068031003a09540ab80a3226e4cbc0c2400786ca00c403d800d00860cfc0e6937b001e001c06e809b012201b40fc8ded030a0d6c0c74037a46e0d92006cffb009a003437280370116014a01bc039009a13f479888631ef2153400680d703f2004c3728655006e18d41388187025e048c12785fb1b0500de006804d010600e427e8f3110c23edc431882d10ca43947bc854d01ae07e40098471006e06943728f951f5204c413a40378caa031401881410dca0ca40fc801300f605ac37c804501ba3ea401b809b04ea0d0c3a786690cde099412e804708a602bc1d38023013e02d2022c0390a9a09c40c3812f008a048c12785f30bde0fb41f7823102490136006807b0236013401886e5065207e4009807b05d600e42a681a506c619840798517105e19a433781410006195413182b504ba049c22a8045006e114c1d383750045011631a8271030e04bc209812306fa093a01bc523230d003601c854d00f600340a78036801b0034042821e801b00e42a6807b001a00de10481cd02ca047c09d400d83f2004c01c807b008a046c01b800d010a0abc1ce82b5099e0b4c0798df30cde0d841658262808b00e403d80831e6237bc43086c91f6e022c02980450346146c0d2827506a605aa029c03909fa153403d8113222a0b6a022c03909fa2fec1b24037806e07e400980390a9a01ec08d80850e4a03141ce81a5099e19840798df30f8e19a433781bb04c602c402282fd056a0b4c076836106e5011639c8028806f07e4009803900f602140628e7103f600dc17d811b073a0d1407986f902e20694334866d0cd60f547a387f10e3621cc3688e7f0e721c2c3a94037807208f4739403180f600c402281d30dfa07d403b931f265e19a401b81ca808b00c403d803903ea13f46d68076807300c403d803903ea01c412c403980f600e4175825703f20114029872b012a0cdc05386dd0d1e0d6c0528624814f0cdc2ae856f097240ac19d8743116205641d0827102fa083c04ec17905810256029807d80f6086c0e6405382b6011403d82eb06b60cca022c07d00f6073400982eb067e010c392855d00a60e740d2811b01e619841b186690cde) (q (ReplayFast.packedGroup 6 0x872005c011000a009c1b280030ad6155c1c780ad04ee04d400582a3032e06541bc801d004209b413384fb08660fe40f9401d86ca000c01380050aae0e3c09a800b032a065c008823901ba026c4a4801305aa0e4405680070ad601ec17b802b0e0a11a41c68d811b4208ec6db400b81ba004400e8099042602fc11b809b06ca000c01380050aae0e3c09a894900260b5413b8391015a001c2b5807b042200ac005846905de017412a80a9040e05e414381ff00b22c0438484fa803b0d940018027000a155c1c7813500220b5413b80ad0ad6084401781fd004209b421983f907f600740f9809c805f037404d83650006009c0028949002602b4003807b005e0994234805d01524ddc142828702d621c43378102805f0d940018027000a155c1c7813501ba026c4a48013015a001c005c07b005611a406c805d10e20a140544007800a009c01a8011006245ec0138023000a0dbc0fc8007005e0164005804104a600e4226824b0556148c1fe8281025a161c02f87750b5100e600281f9051a09fc225805f224618a2003d17b0c4600e48f680068073008c002836f089a092c29183ff05021624090805e8023001401380010ad601ec01c801106de008c181830b006a0eec14e8081008a113429185310b12161c384851c808b15ac146825d089612fc0ba852309f61c242c3403580460dbc07f828d0d7d004601c81f90026009c1b28003000a01ec0088043007a155c1c781350056011401c807b0006009c0028011008600f42ab80ad04f20bbc0258237037e10b41fc818d0069012e0138005015a09e4218827303b20772022c36508d2001405680d900961f543d980450bda17ec03180fc8097034c1b240458f66224c08588110d4100f60fc801306ca000c002807b057a0b440d2835526ee071a01cc00300f600f40fc803904ca0d940098003000a00440218a8526ee0e1a01cc36503f2004c23a8005004e0dbc011830300720c2a01ec005004e0d9401681f906de008c0098303061611d401cc06323f6422444c800503f20d942fd801308ea1a8431d8038805b0d94271800500f600b201dc02700020d94001800500f604d40b184e30092072a018c02700020d94001800500f6155401883f11a6604d40b186f10522039c0fc804f06de0eec191826a8063009c00083650006001403d82dd006204d40b183bb052205541b781ca806317ac002402781ba0d9404d806d000a00c42aa8001000601ec01d815b02ba04d40f8858b03f21bac00983691a660c341e9802680770134018c1f900c2001401c80130bfa0d9423d807b000600c40c184ff0002058c002873126ee05ac01d888d112e3edc414836d25e60d5c01583a709c20df48a88313057900ee0029377000601ec0b5801306ca17f4036822b08f600040b186a10d3e18d4039866f0056120449b8f6f00ba030c0484031800a4ddc1b2807b007a07e4009847b0076071c12f855709fe011401684811ede037404d806d00ba02440618030808b0d9423d81710752036489f90e506da018201ec03b000a4ddc1b281a500f6097c42984d90286010c0fc801300a20354102403b800a3f8c01c400186ca000c002807b030204d40228001022e00f42b693771f2200ec12f403d86ca0014022800103f2004c0598143007900061b28045016e15442018003030204d4002807b0092007c9bb8f9108ba0fbc021800102c2004c17980650e3217dc417404983f20dbc0098475000101161b28003030204d4002807b008a01244a48a310026007c00283650006060409a8f9100864ddc03d804b0c9e05aa025c00526ee0d9403d80db02e6050c0a480b304bd012600283650006060409a8f9100864ddc03d82bd1fc60b6a022c00300f600141b28181026a039c15e937705b63e4401dcfe3008500e626c804280630fdc75881d9085e00ec18d402f8046012a001c003005e0012007c1df0b12148c075844d09ee0512006c00503be0b3a001c003000a01ec01c8045053a04740068261008500360018045007e071c38c8005001e000c01c8045023a1554024800d077600fc0e3807b053a0aa40d783590506031403a80dd0a6e0b1c04d80310dbe03dc034805705a202bc45480b106d62302022c2a9007e00e4002800f016e02140218045009a0a0c397835900ea4ad41768d33051e048c127814c809b02cc00240458c761544002807b04be0a0c37c87190a6e20dc0188298807f4ddc0024039800a4ddc006800300720eec0b6807b053a003c1548005038e00fc0218719050614dc01882d1014222dc454403f8316001201cc2a9007202dc2a6800f001a001403d80850506010c29b8031003e0fbc032883302da02843014039816e15340078003001a0aa434b800500f60c640e186f9010a0a0c02787170a6e20dc0e5803186de0a52007c2a9001e1b240188003001a001403d8319007e12cc01c80b90776071c0b6806b035618041d487bb003e3edc07d82830e2e14dc8c0403f80f6047412c8507007a050c17a809b27b6421c1c2403d80d605b423d90270f821ecc8fd403980f6050c0a482f5043a00ce06a809a8063003c36482a90006003400285551fd634cc0ae8027800a15541d085cf01ba026c0f885fd00da0e52008c4d90009003e141853701ba0d6495a81af044e0aa423d8003001a1a5c002809b03e201b402e838301f6) (ReplayFast.packedGroup 5 0x1ec7f182ac801f001403d8001000e010c9bb8009855a01d40054007931a0012001c0010032001400182610006010c003800903f2004c000800500f64ddc071801f067e0c7409d4009800201ec04482c8800f010c000807b001e001c00280030aaa000400c807b043601fc06280090022005c00a81b1003600741d0852d1a6600a409e923709de052c076853702dd007600286e706a1006e00180050aaa004401b805e802f00140018555000247740af81e30a5900468f583388013000400281f9000601ec10d807f0332001c2aa80190ad64ab409c81930a7206cc0d781b1008e3dfc7b3836500de02dc09a8dc4800f0014001836f0086001c004400f867e0b22004c00506de0a440118555000200642b580ed03ca092c22686910a6e14e4277817f23bd001e0028291000201ec19f807f025604d2001c001000a01ec0fc801300061cc400383cf059212cc31d803f0276064414b801100120dc40cc801b06de008c007847500923a4409a85a906b201d407d835e801f0314000800501da003c226834f0a6e14e491780168037001c03d800103f2004c0018731059200fc1e784b30276064414b863b002206641b88009000a045c236837d07920d740768e911d1a0fb422785d703250046000807b027600147fa800b9fc60d3a003c33f0007010c000800500f6000c1e782c9000e002c1b880b90022007414b4011800201ec161808502c9002e0218003000e01ec00082c9000a156400882970036059409b800b06dd006e0fc801300860004001807b0592001c0088297268211d405b801a803b0dbc891401b834a000403d813b064e0cbc079866106c619ac336882f054a1c6c17087fd0c7221ca008c00100f600442718164802315fc002400b8006001c03d800105920f3c0fc80130066000400280190eea006c802859d03ad001e03d800105920f3c0fc8013000a1564000807b0eea448c00381b706ba024c082801e8007000c0dc800b010a1c940028559000200643ba8f910e7e33ec09a86d7025e10f404d826d00220b647444011832e0e0404b400b800a448c0998f9080071c9400280030eea3f6a001c00500f6000c08e9377010a097c2b682d3000a1dd42ac800100f6001c0058009067a387a005d12302523e42001c003046e00142ac877519f5000e00280030eea053c00285590002001c0048e1e800f07942c54003829e00141828001003201ec00181e1010a071c15e81a517ed000e00287750d9200142ac8001003233ec31a8271030e0d340c481f3049e1c4a000c0010016001c1b28003000a01ec9bb84d90056010c01e802d02d607e454280128003002c000807b0076))) (q (ReplayFast.packedGroup 2 0x2c00280031292004c03d8001000e0cfc1e781990e620ab400683cd05060d6400f80250e5a0d7c23480cf108e210c44684b50e6a1a72003c005000625240098557000201ec003804326ee038c19f82ad0332003c8ef801102ca00341e6835901e20be400f80cf08d2211c9384011800e0004002804326ee) (q (ReplayFast.packedGroup 1 0x1cc401f8008800f0014000807b000e00fc7fa800f0086002c156400f800a0a840014007800a4ddc0028003000e00361508042800f000403d8731055a) (ReplayFast.packedGroup 0 0x500060034003800100f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36831 : (runProg 6 (evenMask 217) (s36831,get4 s36831 0) p36831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h27 h30 h64 h78 h87 h88 h92 h93 h108 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36831 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3604,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1939,(R Z5471 u22 22),Z1939,Z1939⟩,⟨(R Z2652 u60 60),(R Z6862 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z182,Z3811,Z182,Z182⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4860,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2077,Z5757,Z2077,Z2077⟩,⟨Z2821,(R (R Z7187 u16 16) u64 64),Z2821,Z2821⟩⟩,⟨⟨Z354,Z4086,Z354,Z354⟩,⟨(R u27 Z1366 27),Z5023,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2246 43),(R Z5992 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),(R (R Z7753 u64 64) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z565,(R Z4349 u22 22),Z565,Z565⟩,⟨Z1745,Z5299,Z1745,Z1745⟩,⟨Z2476,Z6326,Z2476,Z2476⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z4720,Z936,Z936⟩,⟨Z1981,(R Z5489 u22 22),Z1981,Z1981⟩,⟨(R u49 Z2692 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3842,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4896,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2093,Z5777,Z2093,Z2093⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7317 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z390,(R Z4196 u22 22),Z390,Z390⟩,⟨Z1425,Z5053,Z1425,Z1425⟩,⟨(R u109 Z2314 109),Z6074,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3137 109),(R Z7851 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4444,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1780,(R Z5323 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2509 113),(R Z6546 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1014 u24 24),Z4774,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2017,Z5610,Z2017,Z2017⟩,⟨Z2762,Z7023,Z2762,Z2762⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R u88 Z1247 88),Z4944,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2155,Z5816,Z2155,Z2155⟩,⟨Z2916,(R Z7380 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z455,Z4246,Z455,Z455⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),(R Z5216 u22 22),(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,⟨(R u45 Z2330 45),Z6182,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z747 u16 16),Z4563,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1841,Z5381,Z1841,Z1841⟩,⟨(R u49 Z2527 49),(R Z6698 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3436⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨(R u93 Z1076 93),(R Z4806 u22 22),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2055,Z5634,Z2055,Z2055⟩,⟨Z2782,(R Z7131 u92 92),Z2782,Z2782⟩⟩,⟨⟨Z330,Z4012,Z330,Z330⟩,⟨Z1323,Z4981,Z1323,Z1323⟩,⟨(R u43 Z2222 43),Z5855,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2983 124),Z7442,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4307,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1625,Z5270,Z1625,Z1625⟩,⟨(R Z2381 u78 78),(R Z6272 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3262⟩,⟨⟨Z813,Z4588,Z813,Z813⟩,⟨Z1882,Z5417,Z1882,Z1882⟩,⟨Z2574,(R Z6772 u16 16),Z2574,Z2574⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z905 u22 22),Z4676,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1955,(R Z5475 u22 22),Z1955,Z1955⟩,⟨(R u124 Z2665 124),Z6870,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z186,Z3818,Z186,Z186⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4864,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2081,Z5762,Z2081,Z2081⟩,⟨(R u87 Z2828 87),(R (R Z7256 u64 64) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z375 u16 16),Z4100,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1371 27),Z5034,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2299 45),Z6007,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3083 124),(R (R Z7765 u64 64) u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4354 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1755,Z5305,Z1755,Z1755⟩,⟨(R Z2483 u108 108),Z6350,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z986 u91 91),(R Z4736 u22 22),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1987,(R Z5494 u22 22),Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R Z6928 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4921,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z2097,Z5782,Z2097,Z2097⟩,⟨Z2874,(R (R Z7354 u16 16) u92 92),Z2874,Z2874⟩⟩,⟨⟨Z394,Z4204,Z394,Z394⟩,⟨(R u93 Z1503 93),Z5198,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2318 109),(R Z6097 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4454,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u43 Z1789 43),Z5346,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z6608,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩⟩,⟨⟨⟨Z87,Z3712,Z87,Z87⟩,⟨(R u88 Z1028 88),Z4780,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2022,Z5615,Z2022,Z2022⟩,⟨Z2769,(R Z7033 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z297 u78 78),Z3942,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1287 93),Z4950,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,Z5824,Z2178,Z2178⟩,⟨Z2946,(R Z7385 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z472 14),(R Z4254 u22 22),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1582,(R Z5221 u22 22),Z1582,Z1582⟩,⟨(R u45 Z2334 45),Z6226,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z755,Z4570,Z755,Z755⟩,⟨Z1853,Z5392,Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6724,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3452⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,⟨(R u88 Z1124 88),(R Z4811 u22 22),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2059,Z5641,Z2059,Z2059⟩,⟨Z2787,(R Z7162 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z334 87),Z4028,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1341,Z4986,Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z5862,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2987 124),(R (R Z7452 u64 64) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,(R Z4320 u22 22),Z512,Z512⟩,⟨(R u88 Z1660 88),Z5275,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6280 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3293⟩,⟨⟨Z823,Z4604,Z823,Z823⟩,⟨(R Z1888 u108 108),(R Z5436 u22 22),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u49 Z2587 49),(R Z6776 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z4696,Z920,Z920⟩,⟨Z1962,(R Z5480 u22 22),Z1962,Z1962⟩,⟨(R u124 Z2671 124),(R Z6877 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z190,Z3828,Z190,Z190⟩,⟨(R u87 Z1188 87),Z4877,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2085,Z5767,Z2085,Z2085⟩,⟨(R u87 Z2832 87),Z7279,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z380,Z4108,Z380,Z380⟩,⟨(R u27 Z1384 27),Z5042,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2306 45),(R Z6025 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7807 u64 64),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z592,(R Z4366 u22 22),Z592,Z592⟩,⟨Z1770,Z5312,Z1770,Z1770⟩,⟨(R u49 Z2491 49),Z6406,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z4745,Z993,Z993⟩,⟨Z1992,(R Z5499 u22 22),Z1992,Z1992⟩,⟨(R u113 Z2726 113),(R Z6958 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R u88 (R u87 Z1236 87) 88),Z4929,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z2101,Z5789,Z2101,Z2101⟩,⟨(R u88 Z2881 88),(R (R Z7360 u16 16) u92 92),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u88 Z398 88),Z4224,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5204,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 Z2322 109),(R Z6108 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4466,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1815 107),Z5351,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z6638,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,Z4789,Z1042,Z1042⟩,⟨Z2047,Z5623,Z2047,Z2047⟩,⟨Z2774,(R Z7052 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z302,Z3982,Z302,Z302⟩,⟨(R u30 Z1312 30),(R Z4957 u22 22),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2203 u108 108),Z5830,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2966,(R Z7392 u16 16),Z2966,Z2966⟩⟩,⟨⟨Z488,Z4280,Z488,Z488⟩,⟨(R u93 Z1602 93),Z5240,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6240 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3237⟩,⟨⟨Z774,Z4574,Z774,Z774⟩,⟨Z1862,Z5403,Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z6748 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩⟩,⟨⟨⟨Z164,Z3767,Z164,Z164⟩,⟨(R u88 Z1133 88),Z4830,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2063,Z5646,Z2063,Z2063⟩,⟨Z2801,(R Z7175 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z341,Z4048,Z341,Z341⟩,⟨(R (R Z1354 u92 92) u94 94),Z5012,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2236 107),Z5871,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2991,(R Z7488 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4332 u22 22),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5284,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6288 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3300⟩,⟨⟨(R Z827 u78 78),Z4624,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1898 45),(R Z5441 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2603 113),(R Z6792 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z4713,Z930,Z930⟩,⟨Z1967,(R Z5484 u22 22),Z1967,Z1967⟩,⟨Z2677,(R Z6900 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z194,Z3832,Z194,Z194⟩,⟨(R u87 Z1192 87),Z4890,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2089,Z5772,Z2089,Z2089⟩,⟨Z2841,(R (R Z7297 u16 16) u92 92),Z2841,Z2841⟩⟩,⟨⟨Z386,Z4192,Z386,Z386⟩,⟨(R u27 Z1416 27),Z5047,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2310 45),(R Z6040 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3108 45),(R Z7829 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z613 u108 108),Z4431,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1774,(R Z5319 u22 22),Z1774,Z1774⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,Z4750,Z1003,Z1003⟩,⟨Z1996,(R Z5505 u22 22),Z1996,Z1996⟩,⟨Z2746,Z7016,Z2746,Z2746⟩⟩,⟨⟨(R Z270 u22 22),Z3880,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 Z1241 88),Z4935,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5796,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2886 88),(R Z7374 u16 16),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 (R u14 Z1531 14) 30),(R Z5212 u22 22),(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u109 Z2326 109),Z6140,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3195⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z4558,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u107 Z1828 107),Z5376,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z6658,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4800 u22 22),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2051,Z5628,Z2051,Z2051⟩,⟨Z2778,(R Z7062 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z309,(R Z3990 u22 22),Z309,Z309⟩,⟨(R u30 Z1319 30),(R Z4961 u22 22),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2213 43),Z5841,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2975 124),(R (R Z7397 u16 16) u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z500,Z4294,Z500,Z500⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5245,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 Z2358 109),(R Z6264 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3246⟩,⟨⟨Z809,Z4582,Z809,Z809⟩,⟨Z1870,Z5408,Z1870,Z1870⟩,⟨(R u113 Z2555 113),Z6761,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩⟩,⟨⟨⟨Z176,Z3793,Z176,Z176⟩,⟨(R Z1146 u94 94),Z4834,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2067,Z5753,Z2067,Z2067⟩,⟨(R u87 Z2817 87),(R Z7183 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4062 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1361 27),Z5016,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2240 107),(R Z5968 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7554,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4342 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5291,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6296,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3304⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4636,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1924 109),(R Z5466 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,Z6833,Z2626,Z2626⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4656,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,(R Z5472 u22 22),Z1943,Z1943⟩,⟨(R u124 Z2659 124),Z6863,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z183,Z3813,Z183,Z183⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4861,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2078,Z5759,Z2078,Z2078⟩,⟨(R u87 Z2822 87),(R Z7201 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z360,Z4088,Z360,Z360⟩,⟨(R u27 Z1367 27),Z5027,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2247 43),Z6000,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3042 107),(R Z7755 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z579,(R Z4350 u22 22),Z579,Z579⟩,⟨Z1746,Z5301,Z1746,Z1746⟩,⟨Z2477,Z6332,Z2477,Z2477⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z959 u23 23),Z4730,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1982,(R Z5490 u22 22),Z1982,Z1982⟩,⟨(R u49 Z2694 49),(R Z6924 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4897,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z2094,Z5778,Z2094,Z2094⟩,⟨Z2867,(R (R Z7319 u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u88 Z391 88),Z4201,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1427,Z5056,Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z618,Z4448,Z618,Z618⟩,⟨Z1781,(R Z5325 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R Z6552 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1016 88),Z4777,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2018,Z5611,Z2018,Z2018⟩,⟨Z2763,Z7024,Z2763,Z2763⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨(R u88 Z1253 88),Z4946,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2175,Z5817,Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4247,Z459,Z459⟩,⟨Z1572,(R Z5217 u22 22),Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R Z6194 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z748 u16 16),Z4564,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1849,Z5384,Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R Z6705 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3437⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4807 u22 22),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2056,Z5636,Z2056,Z2056⟩,⟨Z2783,(R Z7157 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,⟨(R u30 Z1324 30),Z4983,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2223 43),Z5856,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2984 124),(R Z7443 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4308,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1626 30),Z5271,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6274 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3263⟩,⟨⟨Z820,Z4592,Z820,Z820⟩,⟨(R Z1884 u108 108),(R Z5433 u22 22),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2575,(R Z6773 u16 16),Z2575,Z2575⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u22 22),Z4680,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1956,(R Z5476 u22 22),Z1956,Z1956⟩,⟨(R u124 Z2668 124),Z6871,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4866,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2082,Z5763,Z2082,Z2082⟩,⟨(R u87 Z2829 87),(R Z7271 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4102,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u27 Z1372 27),Z5035,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u45 Z2300 45),Z6008,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3089 124),(R Z7802 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z589,(R Z4356 u22 22),Z589,Z589⟩,⟨Z1756,Z5306,Z1756,Z1756⟩,⟨(R Z2484 u108 108),(R Z6364 u92 92),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3660,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,Z4738,Z989,Z989⟩,⟨Z1988,(R Z5495 u22 22),Z1988,Z1988⟩,⟨(R u113 Z2714 113),(R Z6929 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z4922 u22 22),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2098,Z5784,Z2098,Z2098⟩,⟨Z2878,(R (R Z7356 u16 16) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u88 Z395 88),Z4214,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1509 93),Z5200,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2319 109),(R Z6098 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 Z657 109),Z4456,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1792 43),Z5347,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2516 113),Z6612,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,Z4782,Z1031,Z1031⟩,⟨Z2043,Z5616,Z2043,Z2043⟩,⟨Z2770,(R Z7035 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z298 u78 78),Z3966,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1304 u91 91),Z4951,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2180,Z5826,Z2180,Z2180⟩,⟨Z2952,(R Z7386 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z475,(R Z4256 u22 22),Z475,Z475⟩,⟨(R u27 Z1591 27),Z5237,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2335 45),(R Z6234 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z758,Z4571,Z758,Z758⟩,⟨Z1856,Z5395,Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6725,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3454⟩⟩,⟨⟨⟨Z159,Z3763,Z159,Z159⟩,⟨(R u88 Z1125 88),(R Z4812 u22 22),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2060,Z5642,Z2060,Z2060⟩,⟨Z2789,(R Z7171 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z335,Z4032,Z335,Z335⟩,⟨Z1342,Z4987,Z1342,Z1342⟩,⟨(R u107 Z2233 107),Z5864,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2988 124),(R Z7467 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4329 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u88 Z1671 88),Z5276,(R u88 Z1671 88),(R u88 Z1671 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6282 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z824 u78 78),Z4608,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1889 u108 108),(R Z5437 u22 22),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u49 Z2588 49),(R Z6777 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4702,Z924,Z924⟩,⟨Z1964,(R Z5481 u22 22),Z1964,Z1964⟩,⟨(R u124 Z2672 124),(R Z6880 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z191,Z3829,Z191,Z191⟩,⟨(R u87 Z1189 87),Z4883,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2086,Z5768,Z2086,Z2086⟩,⟨(R u87 Z2833 87),Z7280,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u88 Z382 88),Z4116,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u27 Z1385 27),Z5043,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2307 45),(R Z6028 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7811 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z593,(R Z4368 u22 22),Z593,Z593⟩,⟨Z1771,(R Z5314 u22 22),Z1771,Z1771⟩,⟨(R u49 Z2495 49),(R Z6410 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,Z4746,Z997,Z997⟩,⟨Z1993,(R Z5501 u22 22),Z1993,Z1993⟩,⟨Z2731,(R (R Z7000 u64 64) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u14 Z249 14),Z3875,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u88 (R u87 Z1237 87) 88),Z4931,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5790,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2882 88),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u88 Z399 88),Z4228,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5206,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 Z2323 109),Z6112,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u30 Z3165 30)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4468,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1818 107),Z5373,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),Z6646,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4793,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2048,Z5624,Z2048,Z2048⟩,⟨Z2775,(R Z7054 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z304,Z3983,Z304,Z304⟩,⟨(R u30 Z1313 30),(R Z4958 u22 22),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2204 u108 108),Z5831,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R Z2968 u60 60),(R Z7393 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z489,Z4284,Z489,Z489⟩,⟨(R u87 Z1606 87),Z5241,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6242 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3238⟩,⟨⟨Z775,Z4575,Z775,Z775⟩,⟨Z1863,Z5404,Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z6754 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩⟩,⟨⟨⟨Z165,Z3769,Z165,Z165⟩,⟨(R u88 Z1134 88),Z4831,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2064,Z5648,Z2064,Z2064⟩,⟨Z2804,(R (R Z7178 u16 16) u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z342 87),Z4054,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5013,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2237 107),Z5953,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2992,(R Z7525 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4333 u22 22),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5286,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2435,(R (R Z6289 u16 16) u64 64),Z2435,Z2435⟩,(R u124 Z3301 124)⟩,⟨⟨Z828,Z4626,Z828,Z828⟩,⟨(R u45 Z1905 45),(R Z5442 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),Z6800,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z4714,Z932,Z932⟩,⟨Z1969,(R Z5486 u22 22),Z1969,Z1969⟩,⟨Z2681,(R Z6901 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),Z3833,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1193 87),Z4892,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2090,Z5773,Z2090,Z2090⟩,⟨(R Z2861 u64 64),(R Z7301 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u88 Z387 88),(R Z4193 u22 22),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u27 Z1418 27),Z5049,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2311 45),Z6050,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3117 45),(R Z7839 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4432,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1775,(R Z5320 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2506 113),Z6438,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z4768,Z1004,Z1004⟩,⟨Z2002,(R Z5508 u22 22),Z2002,Z2002⟩,⟨Z2748,Z7018,Z2748,Z2748⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨(R u88 Z1242 88),Z4936,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5803,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2887,(R (R Z7376 u16 16) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z437 65),Z4236,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1532 30),(R Z5213 u22 22),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2327 109),(R Z6170 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3205⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4560,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1833,Z5377,Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R Z6670 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4803 u22 22),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2052,Z5630,Z2052,Z2052⟩,⟨Z2779,(R Z7065 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R Z321 u23 23),(R Z3992 u22 22),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u30 Z1320 30),(R Z4962 u22 22),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2214 43),Z5845,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2976 124),Z7405,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z501,Z4296,Z501,Z501⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5246,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 Z2360 109),(R Z6266 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3258⟩,⟨⟨Z810,Z4583,Z810,Z810⟩,⟨Z1875,Z5410,Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R Z6763 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3488⟩⟩,⟨⟨⟨Z178,Z3794,Z178,Z178⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4836,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2068,Z5754,Z2068,Z2068⟩,⟨Z2818,(R Z7184 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z346 87),(R Z4064 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1362 27),Z5017,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u107 Z2241 107) u108 108),Z5972,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7695 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4344 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,Z5292,Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),Z6298,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3305⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4644,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1925 109),(R Z5467 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,(R Z6842 u92 92),Z2628,Z2628⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4668,Z883,Z883⟩,⟨Z1949,(R Z5473 u22 22),Z1949,Z1949⟩,⟨(R u124 Z2662 124),(R Z6868 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z184,Z3816,Z184,Z184⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4862,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2079,Z5760,Z2079,Z2079⟩,⟨(R u87 Z2823 87),(R Z7247 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z366,Z4092,Z366,Z366⟩,⟨(R u27 Z1368 27),Z5031,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u43 Z2249 43),Z6005,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3079 124),(R Z7756 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4351 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1748,Z5302,Z1748,Z1748⟩,⟨Z2481,Z6338,Z2481,Z2481⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z968 87),Z4732,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1985,(R Z5492 u22 22),Z1985,Z1985⟩,⟨(R u113 Z2708 113),(R Z6925 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4900,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2095,Z5779,Z2095,Z2095⟩,⟨Z2872,(R Z7326 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z392,Z4202,Z392,Z392⟩,⟨Z1430,(R Z5193 u22 22),Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6086,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4450,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1782,(R Z5326 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R Z6562 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1022 88),Z4778,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2020,Z5612,Z2020,Z2020⟩,⟨Z2764,(R Z7026 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z294 u78 78),Z3886,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,Z4947,Z1254,Z1254⟩,⟨Z2176,Z5821,Z2176,Z2176⟩,⟨(R u113 Z2937 113),(R Z7383 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u14 Z466 14),Z4248,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u27 Z1578 27),(R Z5218 u22 22),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2332 45),Z6209,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z749 u16 16),Z4566,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1850,Z5388,Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6715 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3439⟩⟩,⟨⟨⟨Z146,Z3760,Z146,Z146⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z4808 u22 22),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2057,Z5638,Z2057,Z2057⟩,⟨Z2784,Z7159,Z2784,Z2784⟩⟩,⟨⟨(R u87 Z332 87),Z4020,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1325 30),Z4984,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2224 43),Z5858,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2985 124),(R Z7447 u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4312,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5272,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6276 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u124 Z3291 124)⟩,⟨⟨Z821,Z4596,Z821,Z821⟩,⟨(R Z1885 u108 108),(R Z5434 u22 22),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u49 Z2576 49),(R Z6774 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z4688,Z907,Z907⟩,⟨Z1959,(R Z5477 u22 22),Z1959,Z1959⟩,⟨(R u124 Z2669 124),Z6872,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z188,Z3826,Z188,Z188⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4867,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2083,Z5764,Z2083,Z2083⟩,⟨Z2830,Z7272,Z2830,Z2830⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4104,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u27 Z1378 27),Z5036,(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R u45 Z2301 45),Z6012,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7803,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4362 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1768,Z5308,Z1768,Z1768⟩,⟨(R Z2486 u108 108),Z6384,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z4741,Z991,Z991⟩,⟨Z1990,(R Z5497 u22 22),Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4924,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2099,Z5785,Z2099,Z2099⟩,⟨(R u88 Z2879 88),(R (R Z7358 u16 16) u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 Z396 88),Z4216,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5202,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 Z2320 109),(R Z6105 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 Z659 109),Z4462,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1802 43),Z5348,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2517 113),(R Z6628 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1034 88),Z4783,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2044,Z5619,Z2044,Z2044⟩,⟨Z2771,(R Z7036 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R Z299 u78 78),Z3976,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1307,(R Z4953 u22 22),Z1307,Z1307⟩,⟨Z2201,Z5827,Z2201,Z2201⟩,⟨Z2963,(R (R Z7387 u16 16) u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u14 Z477 14),Z4274,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5238,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6236 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z772,Z4572,Z772,Z772⟩,⟨Z1858,Z5397,Z1858,Z1858⟩,⟨(R u113 Z2549 113),(R Z6730 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩⟩,⟨⟨⟨Z160,Z3764,Z160,Z160⟩,⟨Z1127,Z4828,Z1127,Z1127⟩,⟨Z2061,Z5643,Z2061,Z2061⟩,⟨Z2792,(R Z7173 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u87 Z336 87),Z4036,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1343,Z4989,Z1343,Z1343⟩,⟨(R u107 Z2234 107),Z5865,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2989,Z7474,Z2989,Z2989⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4330 u22 22),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1674 u92 92) u94 94),Z5279,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z825 u78 78),Z4616,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1890,(R Z5438 u22 22),Z1890,Z1890⟩,⟨(R u49 Z2591 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z4704,Z926,Z926⟩,⟨Z1965,(R Z5482 u22 22),Z1965,Z1965⟩,⟨Z2673,(R Z6883 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z192,Z3830,Z192,Z192⟩,⟨(R u87 Z1190 87),Z4887,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2087,Z5769,Z2087,Z2087⟩,⟨Z2834,(R Z7289 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z384,Z4118,Z384,Z384⟩,⟨(R u27 Z1414 27),Z5045,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2308 45),Z6034,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7816 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z596,Z4429,Z596,Z596⟩,⟨Z1772,(R Z5317 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2499 49),Z6422,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,Z4747,Z998,Z998⟩,⟨Z1994,(R Z5502 u22 22),Z1994,Z1994⟩,⟨Z2734,Z7010,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z258 14),Z3876,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u88 Z1239 88),Z4932,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5791,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u88 Z2884 88),(R Z7371 u16 16),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z401,Z4230,Z401,Z401⟩,⟨(R (R u93 Z1517 93) u94 94),Z5207,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 Z2324 109),Z6118,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u30 Z3176 30)⟩,⟨⟨(R u30 (R u14 Z677 14) 30),Z4554,(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R u107 Z1819 107),Z5374,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z6650 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4794,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2049,Z5625,Z2049,Z2049⟩,⟨Z2776,(R Z7057 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z305,Z3984,Z305,Z305⟩,⟨(R u30 Z1314 30),(R Z4959 u22 22),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2205 u108 108),Z5837,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R Z2972 u60 60),(R (R Z7394 u16 16) u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z495,Z4288,Z495,Z495⟩,⟨(R u87 Z1607 87),Z5242,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2356 109),(R Z6244 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3239⟩,⟨⟨Z776,Z4576,Z776,Z776⟩,⟨Z1866,Z5406,Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z6757,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩⟩,⟨⟨⟨Z172,Z3773,Z172,Z172⟩,⟨(R u88 Z1137 88),Z4832,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2065,Z5649,Z2065,Z2065⟩,⟨(R Z2813 u23 23),(R Z7180 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),Z4056,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5014,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2238 107),Z5960,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2997,(R (R Z7530 u64 64) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z542 107),(R Z4338 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5287,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z6290 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z829 u78 78),Z4628,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1913,(R Z5464 u22 22),Z1913,Z1913⟩,⟨(R u113 Z2605 113),(R Z6805 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,Z4715,Z933,Z933⟩,⟨Z1975,(R Z5487 u22 22),Z1975,Z1975⟩,⟨(R u49 Z2687 49),Z6910,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3837,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1194 87),Z4893,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2091,Z5774,Z2091,Z2091⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z388,(R Z4194 u22 22),Z388,Z388⟩,⟨(R u27 Z1419 27),Z5050,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2312 45),(R Z6064 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3119 45),(R Z7841 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4437,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1778,(R Z5321 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2507 113),Z6442,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R Z4769 u22 22),Z1005,Z1005⟩,⟨Z2009,Z5608,Z2009,Z2009⟩,⟨(R Z2757 u22 22),(R Z7021 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨(R u88 Z1245 88),(R Z4937 u22 22),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5805,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2898 49),(R Z7377 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4240,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 (R u14 Z1535 14) 30),(R Z5214 u22 22),(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u109 Z2328 109),(R Z6172 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3206 u94 94)⟩,⟨⟨Z724,Z4561,Z724,Z724⟩,⟨Z1837,Z5378,Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z6688 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z4804 u22 22),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2053,Z5631,Z2053,Z2053⟩,⟨Z2780,(R (R Z7067 u16 16) u64 64),Z2780,Z2780⟩⟩,⟨⟨Z328,Z4000,Z328,Z328⟩,⟨Z1321,(R Z4964 u22 22),Z1321,Z1321⟩,⟨(R u43 Z2217 43),Z5852,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2978,(R Z7410 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z505,Z4300,Z505,Z505⟩,⟨(R u93 Z1614 93),Z5268,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2361 109),(R Z6268 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3260⟩,⟨⟨Z811,Z4584,Z811,Z811⟩,⟨Z1876,Z5411,Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R Z6764 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3491⟩⟩,⟨⟨⟨Z180,Z3799,Z180,Z180⟩,⟨(R u88 (R u87 Z1176 87) 88),Z4837,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2069,Z5755,Z2069,Z2069⟩,⟨Z2819,(R Z7185 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z348,Z4082,Z348,Z348⟩,⟨(R u27 Z1363 27),Z5019,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u43 Z2243 43),Z5976,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7732 u64 64),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4346 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,Z5296,Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6312 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3306⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),(R Z5468 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,(R (R Z6847 u64 64) u92 92),Z2647,Z2647⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z904 u22 22),Z4672,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1950,(R Z5474 u22 22),Z1950,Z1950⟩,⟨(R u124 Z2663 124),Z6869,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z185,Z3817,Z185,Z185⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4863,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2080,Z5761,Z2080,Z2080⟩,⟨Z2827,(R Z7249 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4096,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u27 Z1369 27),Z5032,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u43 Z2251 43),Z6006,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3080 124),(R (R Z7758 u64 64) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4352 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,Z5303,Z1754,Z1754⟩,⟨(R Z2482 u108 108),(R Z6348 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z981 87),Z4734,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1986,(R Z5493 u22 22),Z1986,Z1986⟩,⟨(R u113 Z2712 113),(R Z6926 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4903,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2096,Z5781,Z2096,Z2096⟩,⟨(R u88 Z2873 88),(R (R Z7331 u16 16) u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u88 Z393 88),Z4203,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1439 u60 60),Z5195,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2317 109),Z6094,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4452,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1784,Z5342,Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R (R Z6568 u64 64) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1027 88),Z4779,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2021,Z5613,Z2021,Z2021⟩,⟨Z2768,(R Z7030 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R Z295 u78 78),Z3934,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1286 93),Z4948,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2177,Z5823,Z2177,Z2177⟩,⟨Z2942,(R Z7384 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z471 14),Z4252,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u27 Z1579 27),(R Z5220 u22 22),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6218,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3211⟩,⟨⟨Z750,Z4568,Z750,Z750⟩,⟨Z1851,Z5391,Z1851,Z1851⟩,⟨(R u49 Z2530 49),(R Z6721 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3451⟩⟩,⟨⟨⟨Z152,Z3761,Z152,Z152⟩,⟨(R u88 Z1122 88),(R Z4809 u22 22),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2058,Z5639,Z2058,Z2058⟩,⟨Z2786,Z7160,Z2786,Z2786⟩⟩,⟨⟨Z333,Z4026,Z333,Z333⟩,⟨(R u30 Z1326 30),Z4985,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2225 43),Z5859,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2986 124),(R Z7451 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4318 u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u88 Z1659 88),Z5273,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3292⟩,⟨⟨Z822,Z4600,Z822,Z822⟩,⟨(R Z1887 u108 108),(R Z5435 u22 22),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u49 Z2579 49),(R Z6775 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z908 u22 22),Z4692,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1960,(R Z5479 u22 22),Z1960,Z1960⟩,⟨Z2670,(R Z6873 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z189,Z3827,Z189,Z189⟩,⟨(R u87 Z1185 87),Z4870,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2084,Z5766,Z2084,Z2084⟩,⟨(R u87 Z2831 87),Z7275,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4106,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u27 Z1383 27),Z5040,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2303 45),Z6018,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7805,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4364 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1769,Z5309,Z1769,Z1769⟩,⟨(R u49 Z2490 49),(R Z6400 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z4743,Z992,Z992⟩,⟨Z1991,(R Z5498 u22 22),Z1991,Z1991⟩,⟨(R u113 Z2719 113),(R Z6945 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨(R u88 (R u87 Z1235 87) 88),Z4927,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z2100,Z5788,Z2100,Z2100⟩,⟨Z2880,(R (R Z7359 u16 16) u92 92),Z2880,Z2880⟩⟩,⟨⟨Z397,Z4220,Z397,Z397⟩,⟨(R (R u93 Z1514 93) u94 94),Z5203,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 Z2321 109),(R Z6106 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4464,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1807,Z5350,Z1807,Z1807⟩,⟨(R u113 Z2518 113),Z6630,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1039 u92 92),(R Z4784 u22 22),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2046,Z5621,Z2046,Z2046⟩,⟨Z2772,Z7050,Z2772,Z2772⟩⟩,⟨⟨Z300,Z3981,Z300,Z300⟩,⟨(R u30 Z1308 30),(R Z4956 u22 22),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R Z2202 u108 108),Z5828,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2965,(R Z7388 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z478 14),Z4276,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1601 93),Z5239,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2337 45),(R Z6238 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z773,Z4573,Z773,Z773⟩,⟨Z1859,Z5401,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6742,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩⟩,⟨⟨⟨Z161,Z3765,Z161,Z161⟩,⟨Z1128,Z4829,Z1128,Z1128⟩,⟨Z2062,Z5645,Z2062,Z2062⟩,⟨Z2795,(R Z7174 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z340 87),Z4044,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1353,Z4990,Z1353,Z1353⟩,⟨(R u107 Z2235 107),Z5868,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2990,(R Z7487 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4331 u22 22),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1678,Z5283,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6286 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z826 u78 78),Z4620,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u45 Z1892 45),(R Z5439 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z6787,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,Z4708,Z927,Z927⟩,⟨Z1966,(R Z5483 u22 22),Z1966,Z1966⟩,⟨(R u124 Z2674 124),(R Z6885 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z193,Z3831,Z193,Z193⟩,⟨(R u87 Z1191 87),Z4889,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2088,Z5770,Z2088,Z2088⟩,⟨Z2840,(R Z7291 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u88 Z385 88),Z4120,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u27 Z1415 27),Z5046,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2309 45),(R Z6038 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R Z7822 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z602,Z4430,Z602,Z602⟩,⟨Z1773,(R Z5318 u22 22),Z1773,Z1773⟩,⟨(R u49 Z2503 49),Z6430,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,Z4749,Z999,Z999⟩,⟨Z1995,(R Z5504 u22 22),Z1995,Z1995⟩,⟨Z2745,(R Z7015 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R u14 Z262 14),Z3878,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u88 Z1240 88),Z4933,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5792,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u88 Z2885 88),(R Z7372 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z429,Z4232,Z429,Z429⟩,⟨(R u93 Z1518 93),(R Z5209 u22 22),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2325 109),(R Z6132 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z4556,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨(R u107 Z1827 107),Z5375,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z6654,Z2522,Z2522⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4797,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2050,Z5626,Z2050,Z2050⟩,⟨Z2777,(R (R Z7058 u16 16) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z307,Z3988,Z307,Z307⟩,⟨(R u30 Z1318 30),(R Z4960 u22 22),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2212 43),Z5839,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2973 124),(R (R Z7396 u16 16) u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z499,Z4292,Z499,Z499⟩,⟨Z1608,Z5243,Z1608,Z1608⟩,⟨(R u109 Z2357 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3242⟩,⟨⟨Z808,Z4581,Z808,Z808⟩,⟨Z1867,Z5407,Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6758,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩⟩,⟨⟨⟨Z175,Z3774,Z175,Z175⟩,⟨Z1140,Z4833,Z1140,Z1140⟩,⟨Z2066,Z5652,Z2066,Z2066⟩,⟨Z2815,(R Z7182 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z344,Z4060,Z344,Z344⟩,⟨(R (R Z1359 u92 92) u94 94),Z5015,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2239 107),(R Z5966 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2999,(R Z7551 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z545 107),(R Z4340 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5290,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z6292 u16 16) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4632,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1918 109),(R Z5465 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),Z6812,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z934,Z4716,Z934,Z934⟩,⟨Z1976,(R Z5488 u22 22),Z1976,Z1976⟩,⟨(R u49 Z2688 49),(R Z6916 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3840,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1200 87),Z4894,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2092,Z5775,Z2092,Z2092⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7314 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4195 u22 22),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u27 Z1421 27),Z5052,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2313 109),Z6072,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3134 109),(R Z7850 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4438,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1779,(R Z5322 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2508 113),(R Z6540 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z4771,Z1009,Z1009⟩,⟨Z2015,Z5609,Z2015,Z2015⟩,⟨(R Z2759 u22 22),Z7022,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z283,Z3883,Z283,Z283⟩,⟨(R u88 Z1246 88),Z4942,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5809,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7379 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4245,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 (R u14 Z1538 14) 30),(R Z5215 u22 22),(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,⟨Z2329,Z6174,Z2329,Z2329⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z746 u16 16),Z4562,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1840,Z5380,Z1840,Z1840⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1072 87),(R Z4805 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2054,Z5632,Z2054,Z2054⟩,⟨Z2781,Z7076,Z2781,Z2781⟩⟩,⟨⟨(R u87 Z329 87),Z4010,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1322,(R Z4965 u22 22),Z1322,Z1322⟩,⟨(R u43 Z2221 43),Z5853,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2979,(R Z7434 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R Z506 u78 78),Z4305,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1618 87),Z5269,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2363 109),(R Z6270 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3261⟩,⟨⟨Z812,Z4586,Z812,Z812⟩,⟨Z1879,Z5413,Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3493⟩⟩,⟨⟨⟨Z181,Z3810,Z181,Z181⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4859,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2076,Z5756,Z2076,Z2076⟩,⟨(R u87 Z2820 87),(R Z7186 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,⟨(R u27 Z1365 27),Z5020,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2244 43),Z5978,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7747 u64 64) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4348 u22 22),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1743,Z5298,Z1743,Z1743⟩,⟨Z2475,Z6320,Z2475,Z2475⟩,(R u124 Z3307 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4650,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),(R Z5469 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2650 u60 60),Z6857,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36831 ok36831)
