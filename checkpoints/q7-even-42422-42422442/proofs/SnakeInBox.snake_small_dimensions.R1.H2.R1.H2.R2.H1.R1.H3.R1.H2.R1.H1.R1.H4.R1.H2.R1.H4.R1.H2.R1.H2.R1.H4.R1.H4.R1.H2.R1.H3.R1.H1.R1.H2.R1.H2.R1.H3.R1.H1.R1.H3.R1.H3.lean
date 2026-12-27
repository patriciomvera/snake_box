import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s13090 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 1098982770468175932) (lf 1204359) (lf 1204359)) (lf 106115691372703) (lf 16712130743) (lf 16643981356)) (node (lf 101715094462613) (lf 8781650092016033906830) (lf 3408183) (lf 140751649669156)) (node (lf 128655344099490) (lf 15101272277) (lf 13087522846) (lf 828743699323617300)) (node (lf 1499191) (lf 16443547813) (lf 13422362640) (lf 8560081973902582349860))) (node (node (lf 40133852274697) (lf 141300197744825) (lf 9445854497302812360888) (lf 7084387493895012302902)) (node (lf 1302559) (lf 16174948553) (lf 3359055) (lf 738665109706276872)) (node (lf 35737416622125) (lf 1827019) (lf 954865386523361338) (lf 11140562982)) (node (lf 4362543129) (lf 136905372803241) (lf 9150422813661565763608) (lf 1153025969217847332))) (node (node (lf 113260302033030) (lf 5302198343) (lf 17181917420) (lf 109964048269376)) (node (lf 3020234789) (lf 1098995421161226388) (lf 3457393) (lf 8707800026287440527368)) (node (lf 12886352040) (lf 1843297) (lf 13423108168) (lf 129754318340146)) (node (lf 1116998273120780456) (lf 1941733) (lf 1116979577059917854) (lf 140748897353770))) (node (node (lf 3691192343) (lf 8560226109437932765320) (lf 3457297) (lf 14966620196)) (node (lf 57727112241161) (lf 1728663) (lf 107215269134352) (lf 8781587005880947834894)) (node (lf 4094058517) (lf 1990887) (lf 10200743952) (lf 129757942218856)) (node (lf 35738222026797) (lf 132507057856689) (lf 11274666024) (lf 8707908134668730171440)))) (node (node (node (node (lf 1597587) (lf 1044949469739221052) (lf 1597587) (lf 1597587)) (lf 864796144299327646) (lf 13872496543863466164312) (lf 864793387331960878)) (node (lf 972861642219094152) (lf 62128917192783) (lf 3350935) (lf 116010288382000)) (node (lf 33538124898341) (lf 15101272265) (lf 107214597963822) (lf 1098959680723976212)) (node (lf 9076653869361651925158) (lf 16577798375) (lf 16107044880) (lf 801730897652367396))) (node (node (lf 110511187370119) (lf 140750441922744) (lf 9445854496202495295672) (lf 8265096208204882935862)) (node (lf 10551960982613777367054) (lf 696403) (lf 3539285) (lf 7231889363602151653384)) (node (lf 62126769446959) (lf 2056403) (lf 1080971125435793466) (lf 101166478721066)) (node (lf 8120639513) (lf 9150666052579047833768) (lf 116558433779736) (lf 828753594928267302))) (node (node (lf 1225023082331250702) (lf 1646665) (lf 17249018081) (lf 123158724870216)) (node (lf 88859811084653856798556166) (lf 729111) (lf 3424633) (lf 114358739402766)) (node (lf 3959873587) (lf 1585320401457315920) (lf 13826023502) (lf 129754720993336)) (node (lf 34638710399027) (lf 1080995317913796814) (lf 100066161770526) (lf 8560226092389193351210))) (node (node (lf 12282175639) (lf 1695947) (lf 3424537) (lf 1728572)) (node (lf 128104447402121) (lf 2023575) (lf 734173610880778264) (lf 9932603412)) (node (lf 7852154901) (lf 1925315) (lf 3087368208) (lf 17181868148)) (node (lf 35738356244535) (lf 141303419117745) (lf 100059182383148) (lf 855781789896507442)))) (node (node (node (node (lf 2617319431) (lf 8707800059272789360708) (lf 2617319431) (lf 2617319431)) (lf 1581121) (lf 13872496543862660726840) (lf 12482723886)) (node (lf 972878684850651272) (lf 62127843385361) (lf 3506497) (lf 17181696060)) (node (lf 59926672416805) (lf 14564270233) (lf 1335342) (lf 96768029491236)) (node (lf 1515577) (lf 66528037642313) (lf 1116976278525018136) (lf 8707691955289546227748))) (node (node (lf 109962438189190) (lf 1614019) (lf 16846315707) (lf 131953610063926)) (node (lf 999903581552459926) (lf 1728659) (lf 3318163) (lf 8707655911099364409352)) (node (lf 62125695672361) (lf 1126021966727823514) (lf 900827140743299136) (lf 17181261866)) (node (lf 136902151184567) (lf 16846250155) (lf 819741997224263710) (lf 801734196187250730))) (node (node (lf 12013707411) (lf 44535120437257) (lf 17248821441) (lf 9150593983432754987092)) (node (lf 1035920284480454790) (lf 103367511432038938879508502) (lf 3539321) (lf 6272631653468280750094)) (node (lf 1089971177395601554) (lf 140752589668560) (lf 1080987068958376032) (lf 13959299132)) (node (lf 94905178124558541550665754) (lf 131407344877774) (lf 113260301500446) (lf 9002812845468741419056))) (node (node (lf 12282159239) (lf 1941713) (lf 3440927) (lf 15839420524)) (node (lf 128104984289417) (lf 8120901717) (lf 954852741401444376) (lf 6789140490831622602772)) (node (lf 3825508373) (lf 8929278100447367282850) (lf 360464) (lf 6789167521225479897124)) (node (lf 35738356211743) (lf 8121131093) (lf 12214255660) (lf 8707718984583891894322)))) (node (node (node (lf 13355786375) (lf 1441187619047702576) (lf 141303956283625) (lf 14227767342)) (node (lf 1532059) (lf 16174948559) (lf 3195205) (lf 129751499767816)) (node (lf 34637770743847) (lf 761931) (lf 1008913531129298998) (lf 114360215797796)) (node (lf 35737953558553) (lf 136904835915945) (lf 8264961083723387158552) (lf 1044925280483246116))) (node (node (lf 43433863553039) (lf 11953940559313576148996) (lf 16846332141) (lf 116560715481146)) (node (lf 1351843) (lf 134704470204565) (lf 3490145) (lf 936823494652952584)) (node (lf 35737416572945) (lf 778271) (lf 12886237248) (lf 130853695766576)) (node (lf 106115288604825) (lf 16175177963) (lf 1116979577059901470) (lf 1153022671085568042))) (node (node (lf 14295441557) (lf 128106595147973) (lf 1157561459784024256) (lf 136354475212896)) (node (lf 31338833174565) (lf 2023641) (lf 3383707) (lf 765690006005432334)) (node (lf 3825623077) (lf 1990885) (lf 16107724912) (lf 2097212)) (node (lf 1126004372998078618) (lf 132507192107241) (lf 123155906297886) (lf 1044931877553012784))) (node (node (lf 10330573028832560988180) (lf 114912858267791) (lf 3211559) (lf 950356289404665892)) (node (lf 32438747504683) (lf 6510288921) (lf 878301993499017246) (lf 6789203541226405904404)) (node (lf 7852236837) (lf 16443613413) (lf 12482723856) (lf 6567833613938326896676)) (node (lf 34638576082975) (lf 1117027414004498644) (lf 13825065004) (lf 1062950674377441336))))) (node (node (node (node (node (lf 1335431) (lf 140750239547452) (lf 1335431) (lf 1335431)) (lf 105015911309471) (lf 16577880247) (lf 837769590141796398)) (node (lf 101715094446217) (lf 1712209) (lf 3506487) (lf 140752454975524)) (node (lf 26941055131685) (lf 14564368585) (lf 878301994170105896) (lf 9002839851673342902292)) (node (lf 34638307680295) (lf 15369543845) (lf 13825064976) (lf 9002803831672416895012))) (node (node (lf 40134926016521) (lf 141300197744817) (lf 9445854497302812229816) (lf 102266795671606)) (node (lf 10551960965571011592206) (lf 16175079633) (lf 3440975) (lf 8707601867903835865096)) (node (lf 26941189365777) (lf 2056415) (lf 954870335869190202) (lf 129753513033766)) (node (lf 8120705081) (lf 132506789159081) (lf 102264782405656) (lf 8707908128071660404772))) (node (node (lf 13825597574) (lf 13893181639) (lf 16779215084) (lf 8855365006862502707272)) (node (lf 11275640994) (lf 778329) (lf 3482023) (lf 8707908112678497615880)) (node (lf 16107577512) (lf 12986944728738600517712) (lf 13423370312) (lf 134152364916786)) (node (lf 1116998273120780440) (lf 62129856700463) (lf 10603577374) (lf 8707718980185845383210))) (node (node (lf 3691241495) (lf 8560262138234951729288) (lf 3522833) (lf 14161362986)) (node (lf 31338833158153) (lf 1827015) (lf 131954482479120) (lf 90169885884436)) (node (lf 7852236851) (lf 1892547) (lf 10603446288) (lf 17181769832)) (node (lf 4094124077) (lf 141303419347121) (lf 100066832859176) (lf 828760191998033970)))) (node (node (node (node (lf 106663500726406) (lf 1062977062656868412) (lf 106663500726406) (lf 106663500726406)) (lf 105565935583390) (lf 13872496543863466164280) (lf 900822184887795758)) (node (lf 972878684850667668) (lf 53331750412305) (lf 3375425) (lf 1062965522348212272)) (node (lf 59926403964965) (lf 16711950553) (lf 102265520603182) (lf 140747420958740)) (node (lf 9076653869361651925142) (lf 15638257863) (lf 16643981328) (lf 9002812838871671652388))) (node (node (lf 110512261243017) (lf 140750441922736) (lf 2056435) (lf 116560447045686)) (node (lf 86441664369572064459407374) (lf 1745107) (lf 3359063) (lf 7674611221371986198536)) (node (lf 62125695688721) (lf 1728667) (lf 1116994973108994106) (lf 11408998442)) (node (lf 66524816023577) (lf 9150666052578913616040) (lf 9150593950447406153752) (lf 8707691956389057855526))) (node (node (lf 10035389090457605750792) (lf 57729259987013) (lf 17249018049) (lf 131954818023496)) (node (lf 88859811120682653817520134) (lf 974919) (lf 3449251) (lf 127552879132686)) (node (lf 102816619585683) (lf 1153045214564909264) (lf 1080980471888609364) (lf 134152767569976)) (node (lf 34638710399019) (lf 131957436268774) (lf 7084387480700872769566) (lf 1153051258388316202))) (node (node (lf 10671546515) (lf 1712331) (lf 3490073) (lf 1826876)) (node (lf 101716705222821) (lf 9076798002143725928598) (lf 837759151089598488) (lf 134150351650836)) (node (lf 4094107685) (lf 1925283) (lf 113254932512784) (lf 6272640672762163413028)) (node (lf 35738356244527) (lf 16443662515) (lf 102258474074156) (lf 1062947375842558002)))) (node (node (node (node (lf 9597689991) (lf 8707908145663846449220) (lf 9597689991) (lf 9597689991)) (lf 11806208975238779568176) (lf 13872496542763149099064) (lf 13422362670)) (node (lf 3959676955) (lf 62128917192721) (lf 3522881) (lf 1071979320820219984)) (node (lf 59927477755949) (lf 16711884953) (lf 1597486) (lf 97867541135396)) (node (lf 4362543159) (lf 66527500509225) (lf 10200907800) (lf 9002839860469435924516))) (node (node (lf 1171471) (lf 1630403) (lf 16846250171) (lf 136351656640566)) (node (lf 999903581552459918) (lf 102762089264516544363790356) (lf 3375457) (lf 828737102253850632)) (node (lf 35737416605713) (lf 6510321749) (lf 1008911880586788928) (lf 11811651632)) (node (lf 101717107875993) (lf 15772246187) (lf 900806791724892190) (lf 8707664936990316838954))) (node (node (lf 1220629) (lf 57729259970569) (lf 141303956250817) (lf 123159530176596)) (node (lf 8486322021408760414342) (lf 1777875) (lf 3187075) (lf 738668408241160206)) (node (lf 1089973376418857106) (lf 1153045214564909264) (lf 15033720928) (lf 15570108476)) (node (lf 94905178124558541550600218) (lf 1974385) (lf 8265096195010743402526) (lf 828759092486406192))) (node (node (lf 1253401) (lf 1941701) (lf 3473695) (lf 15839518828)) (node (lf 128105521160329) (lf 5973385241) (lf 10939990040) (lf 738671706776043540)) (node (lf 7852204069) (lf 7047258181) (lf 131948911902736) (lf 765702100633337892)) (node (lf 35738356146207) (lf 16712114419) (lf 12482723884) (lf 1153025970157371442)))) (node (node (node (lf 11208351879) (lf 1441187619047669808) (lf 141303956283577) (lf 15033172014)) (node (lf 12550660251) (lf 123709085573321) (lf 3293509) (lf 17180983304)) (node (lf 61026049810447) (lf 1007709) (lf 12215148598) (lf 129753378816036)) (node (lf 66524816023607) (lf 136905372803301) (lf 9150404799263056248856) (lf 1098968476816998436))) (node (node (lf 43433863667727) (lf 14295834821) (lf 17248985325) (lf 9150593969139103825978)) (node (lf 1368227) (lf 1098997070630109380) (lf 3514795) (lf 1044909887320457224)) (node (lf 62126769446953) (lf 1843423) (lf 13087801408) (lf 17181311024)) (node (lf 136902151184553) (lf 16175177957) (lf 10603560990) (lf 855777391849996330))) (node (node (lf 116558434312338) (lf 128107668906181) (lf 3547567) (lf 14966439950)) (node (lf 22542605918217) (lf 1777815) (lf 13086605328) (lf 8707628892800135020558)) (node (lf 3825623061) (lf 1876163) (lf 16644333688) (lf 129755123646526)) (node (lf 1126004372998013082) (lf 132507192107185) (lf 136350046027806) (lf 1098975073886765104))) (node (node (lf 84628054252196339615170568) (lf 8781650092566125297862) (lf 3359023) (lf 116009483075620)) (node (lf 12483649698) (lf 8120901705) (lf 837759151492251678) (lf 801722101559345172)) (node (lf 7852236821) (lf 15906676933) (lf 1080969471201902608) (lf 6789194542823244169252)) (node (lf 34638307647519) (lf 8121147447) (lf 14227767340) (lf 1098979471933276216))))) (node (node (node (node (node (lf 1597575) (lf 936856480001851452) (lf 1597575) (lf 1597575)) (lf 864796144299327646) (lf 1117028513516142774) (lf 864791188308672558)) (node (lf 119309428007061) (lf 53331750412361) (lf 3522871) (lf 1004417077522071594)) (node (lf 33538393350187) (lf 16711885013) (lf 1335340) (lf 1153022669609173012)) (node (lf 93696104730989123407855638) (lf 7047274535) (lf 14227767312) (lf 1153018272636338212))) (node (node (lf 79791760605869319544422404) (lf 141300197695665) (lf 9187586568371679461560) (lf 109963377180726)) (node (lf 10551960982613777399830) (lf 132506252353737) (lf 3457359) (lf 747672308961034248)) (node (lf 62125695688749) (lf 1826971) (lf 1008908582051905594) (lf 17181229094)) (node (lf 3825541145) (lf 136904835670185) (lf 109961363914776) (lf 1153051257985663012))) (node (node (lf 13825720463) (lf 15503843527) (lf 17181868268) (lf 113263120072776)) (node (lf 125355601207458) (lf 729159) (lf 3375481) (lf 97866064740366)) (node (lf 16107700401) (lf 1585320401457348696) (lf 1008919579315667022) (lf 17181327410)) (node (lf 1116994424628641944) (lf 132507192090831) (lf 7084369466302363254814) (lf 7674728333653995716650))) (node (node (lf 10671562903) (lf 8560262142083443769480) (lf 3375385) (lf 14161412144)) (node (lf 57727649128457) (lf 2023647) (lf 1335312) (lf 97866467393556)) (node (lf 3422855189) (lf 1892515) (lf 864783491727163408) (lf 17181802604)) (node (lf 4362575917) (lf 132507057660081) (lf 102265856147496) (lf 9002839868166017318962)))) (node (node (node (node (lf 4630585349) (lf 140753326932028) (lf 4630585349) (lf 4630585349)) (lf 105565935550622) (lf 13872496543863466033208) (lf 954865381221548078)) (node (lf 7969822186296669536392) (lf 62127843434513) (lf 3440961) (lf 129756532932668)) (node (lf 59927477723179) (lf 15101272217) (lf 107214866432046) (lf 1153025968144105492)) (node (lf 9076626847213796245654) (lf 15638257831) (lf 8264852997332330070040) (lf 1153019372147982372))) (node (node (lf 92369178402950) (lf 140750441873584) (lf 2056427) (lf 9150593966940080570422)) (node (lf 105014031999119) (lf 1728707) (lf 3490135) (lf 8560054936911655288840)) (node (lf 35737416605737) (lf 2056395) (lf 12483584058) (lf 129753781469226)) (node (lf 106115288719529) (lf 16040960235) (lf 136349643374616) (lf 7010555475006696325162))) (node (node (lf 1225023082331250696) (lf 40136939708425) (lf 17248952545) (lf 136352864600136)) (node (lf 100616656707719) (lf 581655) (lf 3473785) (lf 130851414065166)) (node (lf 837769598262853778) (lf 123709958062288) (lf 14228414548) (lf 12751192124)) (node (lf 33539064487979) (lf 131957436268750) (lf 102265185058846) (lf 6789203556619568693296))) (node (node (lf 10671546503) (lf 1941707) (lf 3522841) (lf 14161674320)) (node (lf 97318121808009) (lf 1777753) (lf 878304192119652376) (lf 17181081620)) (node (lf 4094107669) (lf 1990851) (lf 131948911886352) (lf 747687702123823140)) (node (lf 35738356244511) (lf 16846315699) (lf 113254932529196) (lf 1098976173398392882)))) (node (node (node (node (lf 10134560903) (lf 9003074065242245660740) (lf 10134560903) (lf 10134560903)) (lf 11806208975238779568176) (lf 141303956300021) (lf 1080977167783411758)) (node (lf 1302683) (lf 14027448521) (lf 3547567) (lf 97865662087176)) (node (lf 59927477723173) (lf 9150593986187708924056) (lf 837769597188259894) (lf 101166076067876)) (node (lf 3825655833) (lf 108807751456828358694338600) (lf 837753097467314200) (lf 1153022670682914852))) (node (node (lf 25840603766799) (lf 1663171) (lf 17249034485) (lf 109963645616186)) (node (lf 999903581552427150) (lf 102762974726248130400632852) (lf 3408225) (lf 8707691939896383438856)) (node (lf 62126769446957) (lf 794719) (lf 1008913531800387648) (lf 114361021104176)) (node (lf 136901614297257) (lf 1941613) (lf 927828389891768350) (lf 828755793951522858))) (node (node (lf 5704458261) (lf 57729796874249) (lf 141303956119745) (lf 136353669906516)) (node (lf 1035927981061849222) (lf 1827033) (lf 3219847) (lf 8707601871202370748430)) (node (lf 8929061901273685835922) (lf 1892581) (lf 15033983072) (lf 15838576700)) (node (lf 855786745484361882) (lf 62129856913489) (lf 116558836432926) (lf 9002839867066505691184))) (node (node (lf 10330428896601853558792) (lf 129756332376260) (lf 3490079) (lf 2097235)) (node (lf 8560081976655523119240) (lf 6510288969) (lf 13087473688) (lf 9002749779680795328532)) (node (lf 7852204053) (lf 7315693637) (lf 376848) (lf 7010528450110397169700)) (node (lf 34638576148527) (lf 16712114405) (lf 12885426220) (lf 1153055656971763762)))) (node (node (node (lf 13355835527) (lf 1441187618913452080) (lf 136905641238713) (lf 16107044910)) (node (lf 1269909) (lf 132506252353743) (lf 3342661) (lf 6272631650169745866760)) (node (lf 91277957943850287122169870) (lf 761883) (lf 13087719478) (lf 134151425392676)) (node (lf 31339772715033) (lf 136904835899561) (lf 100065759117336) (lf 140748494700580))) (node (node (lf 113810124955783) (lf 15369674949) (lf 140754267570412) (lf 123157785346106)) (node (lf 1400995) (lf 972894631594852500) (lf 3539297) (lf 1062924286098374664)) (node (lf 62126769446929) (lf 1827023) (lf 954873085252239432) (lf 101167015591986)) (node (lf 136902151184537) (lf 16175177957) (lf 864777994169073694) (lf 1062942977796046890))) (node (node (lf 1237015) (lf 8560262142083443769540) (lf 3326217) (lf 1004417075643023374)) (node (lf 31339370061863) (lf 1728711) (lf 107214597963792) (lf 7010591488410552565774)) (node (lf 7852204083) (lf 1876131) (lf 16644595832) (lf 17181425726)) (node (lf 1126002723126591642) (lf 141303419363537) (lf 11274649640) (lf 140749300006960))) (node (node (lf 10330573028832560988168) (lf 8191291231262545068174) (lf 3391797) (lf 950367284521107492)) (node (lf 128655344099490) (lf 5973286937) (lf 878307491057238046) (lf 9002812830075578630164)) (node (lf 7852040213) (lf 15906676901) (lf 12885426192) (lf 792723698397610020)) (node (lf 106115691405495) (lf 16712130803) (lf 15033172012) (lf 140749836877880))))) (node (node (node (node (node (lf 1335443) (lf 1044942872669356092) (lf 1335443) (lf 1335443)) (lf 105565935583414) (lf 2039929) (lf 12214255662)) (node (lf 828746454143238280) (lf 62127843434569) (lf 3359035) (lf 140752455024682)) (node (lf 59926672416811) (lf 14564368537) (lf 1597484) (lf 855765297222090772)) (node (lf 7010591510958326464662) (lf 16040927463) (lf 15033171984) (lf 6789203550022498926628))) (node (node (lf 92919001325703) (lf 106115624272048) (lf 9445854497302006923448) (lf 113261912113206)) (node (lf 10551960982613777399822) (lf 1080987069898670280) (lf 3391829) (lf 8707610875103090622472)) (node (lf 35737416622097) (lf 1728715) (lf 1008913531397734458) (lf 96768432144426)) (node (lf 8120639529) (lf 9150666052579048063176) (lf 8265096191712208519192) (lf 1153055656032239652))) (node (node (lf 44533509398537) (lf 13893165191) (lf 17249018097) (lf 116561655005256)) (node (lf 15302172834) (lf 974937) (lf 3408249) (lf 9529950222)) (node (lf 131954281685160) (lf 1585320401457348688) (lf 13825761358) (lf 12348522552)) (node (lf 1531963) (lf 132507192058063) (lf 8264961087021922041886) (lf 8560172049193664806954))) (node (node (lf 10268893319) (lf 8560262142083443753096) (lf 3408153) (lf 14966718512)) (node (lf 97318121824421) (lf 1630359) (lf 1597456) (lf 101165002326036)) (node (lf 7852154917) (lf 1990891) (lf 1080956277062172688) (lf 17181818990)) (node (lf 1564735) (lf 141303419314353) (lf 8855301938875533361192) (lf 1153022671622438962)))) (node (node (node (node (lf 1105927) (lf 140753863868476) (lf 1105927) (lf 1105927)) (lf 105015844192414) (lf 113643491687329514818043960) (lf 1116994970222805038)) (node (lf 972878684850667656) (lf 53331750363153) (lf 3473729) (lf 17181597756)) (node (lf 33538393350181) (lf 16711885001) (lf 123156241842222) (lf 93469494558756)) (node (lf 9076653869361651826838) (lf 1908841) (lf 9150296712871999160344) (lf 828752495416639524))) (node (node (lf 109961364447366) (lf 565315) (lf 2056379) (lf 123157516910646)) (node (lf 999886538786652302) (lf 1990867) (lf 3539287) (lf 792708305234821128)) (node (lf 26941055115281) (lf 2056347) (lf 13087752250) (lf 134151828045866)) (node (lf 106115288719513) (lf 15906726059) (lf 86864505962526) (lf 1153018273038991402))) (node (node (lf 10134659219) (lf 57729796874309) (lf 17248952513) (lf 136353267253326)) (node (lf 819747502366670982) (lf 974871) (lf 3506553) (lf 17181032462)) (node (lf 1089973376620322978) (lf 140752589668568) (lf 14228676692) (lf 13153894460)) (node (lf 34638576115755) (lf 131957436235982) (lf 109961766567966) (lf 801737494722134064))) (node (node (lf 12282224791) (lf 1712325) (lf 3359007) (lf 14966980688)) (node (lf 128104984289445) (lf 6510288981) (lf 878307490654584856) (lf 6567779561946705330196)) (node (lf 7852236857) (lf 1990819) (lf 136347495268368) (lf 8707610890496253411364)) (node (lf 35738356211759) (lf 2007157) (lf 376876) (lf 140749434224690)))) (node (node (node (node (lf 11208302727) (lf 8707908152260916215888) (lf 11208302727) (lf 11208302727)) (lf 1441187619047702584) (lf 141303956299961) (lf 13825065006)) (node (lf 1269907) (lf 15101206735) (lf 3178821) (lf 9127297032)) (node (lf 26941189349415) (lf 778333) (lf 878307492667850806) (lf 11006345252)) (node (lf 8120639543) (lf 136905372803303) (lf 10200924184) (lf 855774093315112996))) (node (node (lf 43432789811215) (lf 1613893) (lf 17249034477) (lf 8265096210403906191418)) (node (lf 319523) (lf 102762974708232082422267924) (lf 3440993) (lf 882780298319200264)) (node (lf 62125695672337) (lf 778319) (lf 1080971125838446656) (lf 129754184122416)) (node (lf 136901614297241) (lf 16175177963) (lf 1080950779504066590) (lf 8707691958588081111082))) (node (node (lf 10268876947) (lf 99135754527527676485877768) (lf 141303419248833) (lf 131956428636256)) (node (lf 1384489) (lf 1777863) (lf 3416479) (lf 7010510423617259749390)) (node (lf 4094107699) (lf 1925349) (lf 16107462768) (lf 16375513148)) (node (lf 1126004372998078634) (lf 13577312605488242360368) (lf 9150593953745941037086) (lf 855780690384879664))) (node (node (lf 10330573011789929414664) (lf 100948774286038799349235726) (lf 3162407) (lf 2097247)) (node (lf 8560118005452542083208) (lf 8120967257) (lf 819744752982736926) (lf 1153011674492731412)) (node (lf 4093943829) (lf 16443580645) (lf 12214255632) (lf 1153014974101405732)) (node (lf 34638576148511) (lf 16712114389) (lf 13422362668) (lf 855785088431390776)))) (node (node (node (lf 22541666230281) (lf 106115691389105) (lf 9445854497302812360920) (lf 16643981358)) (node (lf 1261716) (lf 15101206729) (lf 3424585) (lf 6493992579054663139336)) (node (lf 1450033) (lf 614427) (lf 900827140340645946) (lf 17181212708)) (node (lf 66524279136281) (lf 136905372803273) (lf 8264979098121896673304) (lf 8707718976887310499876))) (node (node (lf 10604372102) (lf 1026937276696404162) (lf 17181917428) (lf 136351925076026)) (node (lf 1466531) (lf 1098997070630109332) (lf 3309929) (lf 8707745983091911983112)) (node (lf 132504104607913) (lf 1826975) (lf 1008916280780783688) (lf 11945869362)) (node (lf 136901614182553) (lf 1974509) (lf 1080950779504082974) (lf 1098971775351881770))) (node (node (lf 2080579607) (lf 7969930299079227113608) (lf 3375377) (lf 14161313828)) (node (lf 31338833174537) (lf 2023635) (lf 107214866432016) (lf 1062927584633257998)) (node (lf 4094058533) (lf 1925351) (lf 83565836697616) (lf 129756331606096)) (node (lf 4362575931) (lf 141303419363505) (lf 837761893560336424) (lf 8707718983484380266544))) (node (node (lf 10330573028832560971784) (lf 8781650092566125297806) (lf 3359031) (lf 1062965521542905892)) (node (lf 15704875170) (lf 8120901657) (lf 10940039198) (lf 1153019371074240532)) (node (lf 11363716799950966112276) (lf 16443547845) (lf 1080973869248479248) (lf 7010555471708161441828)) (node (lf 106115691405471) (lf 16712130791) (lf 16107044908) (lf 1062953972912341052))))))
set_option maxRecDepth 524288 in
private def p13090 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27a1e6c2990799008e011839308110e761ce8370919f019412d48cd80ca023a465c1f701262302464c1f7103d231e1df82a104ea0cb422148a5802600ba1a4c8a5056901de02f803700ee11a41a448c5807a096a461c4a508e522f60d4807911630b3c20644d383520fc402a8188894722e426988b0869311c425183489163067c45846e180721b82454c8a9085a10fa45cc061033e01f2417c82d096a0d12265c33309951366035800a89af09a413d430b86160d3218fc31f04ed135604c809e89970d0c25a882d094d13261a1882f056901c60668070898701f423484b7047112ee04c84af885e0762253c3f1056911be1fb887a803300641754349866e22f219ac33508dd075e05e81d682730ccc253412d82f622e2070c12d0271032607080c8814f0ce40534239866a0d22117c22f04710ade15482b684ef0cdc13b42b585520ad21a3c335068d02ae19c80aa81470ce405140a9867202a2256c4bb0959126626a849888c3130c230449d8996132223ec4d708f9121e26c848688f7136423d448989121272168c4af05a112b625682d0819702dc06548c180c6029619c80a486870cd41a142bb86060aea449c09500ca02c218bc339062d214e0db885290ef02fc43b48498556212224dc33b112506d60da849a84b70cfc12d4841817e2102218c0bd086108fe118823e81a702ec06940d58176035207dc0bd01f50d4619d8350869b0cec1a640d181760342067c0bb019d0b0615582c0857b0aac15e427d867a09f21a9c33b06a5040605e810081ff02f407f427f867a09fa13dc33d04f50a0619e828082a702fc0a94155817e05520a8c0bf02a1053605f814c829f02fc0a74819817e2062414c069105102d619f80b4815f0cfc05740b1867e02c2059c33f01650a7e184829e81fb02f407e48bf8666119a410c33f104122f6051831f04ed22ee000805a917305d40be878e833b06740308466853f0cec14f834c868b0cd41a248b7852e09d245ac33900be0292216c42d08560dc224fc4cb093d22ce441807487770eec1db8370869f0cec226834e91630fec20842b385520aca457c33f061a0d3a456c8ad0439227e1f8846690870ce444f42bf860a0afa24ac05f00f1118e24a8462894313642504139827604e42b6407f817a210a03ac07f059201d2152c44d054911fe23f848a915b01e4455c46909190afe15582be85770aac15d48478556211a260c4c3098122a61ff8397083d0afe1fb82be914f11fc2594863888e218a426c3391099215e0f6805f042e212c42b418985fe0622452c89b0819228e1f78444914309a419844b985ee12e20c4c07909a610320c3c18705d20622446c05f08cd10264468408904b0cfc412489f814a2276425821a913720b4263447f89b211fa436c095067e0194186882104b60d3c110886d013d12ae26c84ab05a10d2e1558059060e0afa152c33b054a0c241a5489982be1c5244bc33307e2129a249c495092512e641184b90976133c1f8840c894b130c2524895804201f240fc3fb032e207a449c451069d224617d8391082121a604a8868911f0abc198488d8596095a445c401084522263a3875702e61c5a443c1790f19221603c8883896e11a62658468909b21340524881885e10fa237c48b0922136425d846f0972029418e834490ff058c26c847f030911d603081f708e921ae435846e88eb0be419a8093105602921cfc475073e086215dc23b057521f6031885690f70aac15d4879897612e243bc051029920ae415807890eb017c42b487382921fa2438c195030921be19f8313037a019412d886d811e004c42d486b89b212ca434c33f040201bc05848538626214a233c2f30552119a242c4950909219e411821710cb12e41cfc4bb09210c3e187839f084d115619d830b08a9218e1df844090c3014c04f485f80b2027a412c20300de209242ec1f50fe5216e02b800a90b30cec1a744498676112242bc33903da024c052417f829205fa22ac455069d215618981bd10a9129e15482ef056a20bc4114467856a01e425384d708cd1126185844890ab0194045485380d2022a1fac3f307ea0dc2428c4bb08e91126224834e909f12e425d84ce909b085c425c46f09b2122a41ec33b1079212618182bc908f08ec15e44d3899e11ae25d846a81fb0ebc07e44b1817e134a1c3c3870795126e200830f074a10921f6c0bf07da0542236c4b1093510a613683308843108416c842888b7116c23640c581720312269c051108111de2698476908b0fb4221407180e2063a421c3af01fd031e05c80c684cb0c44132484187d6054a41fc0eb018702e4061483d86020d3241dc45f1073136423740c980220e14064483784360eae26484cb09190ea61d583550751051e1f48146906b0cec14b826904f9096e04a80ae84b3096c12c82ea88630ec407f4267886610c41b8426184ce0b5c130438381720e0c0634833812e002a418c311011d20be25a882d89ae129a1e7c42f08850f36134827486bf0f3c1af83cc905711bc26c8464905306dc189808e83af03ec07f809181320ec41d98330810f024416d808683ab075c19781d4904f068c0ef8216904b026c058481f8292061218bc1f1103d0b0e15482c3062e0ad2411c33505de0ccc1a24821812a02c240fc0630149207619a829305f20d2240dc36b06ae031a40cc05102a1) (q (ReplayFast.packedGroup 6 0x8d445b45a1860221ea2cfc33d0b1d132e17b84ca85030f2c140459d865e11022cdc5590b330f0c2894263846208cc1888262845b04fc1164591885e1102058c0b10f11163e11a82ad0b1b02642b9c42f066115a614c8465846208d44714307860e11922a8c235055a0254198454586260ab4119840100d20baa29fc0370d8913660a4873e873b06ac0d6439987320e7201dc03b0bda00d42b5403b807600dc2b444d38d0e042434844d1817e02f40ee40c98cce19ac0878660816f02dc06444c9817a04041b4800a898f198433981110ccd12e604988b4895b07b42bc44ab806e196a067c01b019d0e3619e833f0ae616fc01b8614802f005c1c680d087bb0344002837081970044065435f87ba0d7a254c2ef11b91216186885889030c4c213447d82da05c43cd446f88de1be40bb878688df05840af86f088d70c1423743c7878e091413d446785ea08e2232c05905790dee1bd837f0889118e0288154881f1eb43bf81090fad0d4e2a8853f050e151215dc2ef09910ade23184bc838b0a5c1a9405d80ba071215ac30110b1092e18c8342807b00f400541b985f20a3c0108239110622e203bc3030576211c1f7805300ed06b617f807881eb0bfc46d407787f623b2035c82100d601b4005405d81ea01740dc824b056e01dc0d683f10666015415a882d098e12a422d88bc835b01dc0dc80f500ba06b40c8890309710bce1b383f882ff0bcc0bf816502c21c5a179c6e50e7e05dc3894077835a03d403b824d09aa18ac31c82cb0ba903d60dd865500ee135407a42d7866620ba07ac05d00ee06ec0d680f5037606e40d6859b0b4201dc0a4809f012e053439f81e30b2103d63198191013e0b5c02a86e900c2015445f81630dc901761258077037606e40d6819100ba18b42d5865100aa0bcc12685d709aa03d431d40b182061f3a02ec24b00ee06e40d6805d0b3209342c682cb09aa167a02ec24b00ee06b4058805d049a174a035c06b1041017620782210902017403088210b8d0bb6030846b103d02c60dc824b056e06ec0d681910142017c176847d07e201542338079063a119441c80b11169120648084d288fb18a4165863685db01dc26a42cb85da0b2c465443d90fe1192208c06d09b1103e02a86ec867312b420842ed80c6232216bc09702990b2e42884828587025c04f424d812a027a125c07708a2027c1a8832f04e211020bfc6e902be1b8a07ac09303ee018c41588c0816302c41268632816302c4315859d0b9218bc199805f113d02c61fd80b109720ce2058c2c30c7901ee1c080c680ef06e40d6843d0376064407a80b10596114424d822b05ae0bb4184813f06a20a0c058887700a6016c000803f106a09c422283ef00f605fc03b824a82ff18cc0bf860f03ee17020bfc1fb03ea173203dc80f081a131c416847d081e05fc2d186390c6a018403d440f8c56189c2ce417f82fe052442e85ee8163025405842cb837210f402981bb035a064416586590c661954177858f0fea11d42d042cb887a06b40c882cb035a10f402981b903220bdc20784810e4a18ac2e483331119120617b83fb06920ce223ac8e100f1103e0c883f1067318ac31c85d508ea16a2165c05305960fc432942cb8c7a18bc24082c383ee176215bc2f70b4d093632c87f50c7d01de16582c70b5a193c32685db00ee162a125c6330b1e176c31f86550c9e193419c8149055209040c2848505a101ee15482c3056e093403d846508b612ac268824a849b0934129840e8c4f0aa431886250c4e17241f8824107220cdc02f840f89561314207480f85060b2c1fd89030c4e1724312857700ef008403b458f80c601842c747f58bb611d42d644818bb218f4031881f090211f40bf85fc8b4f0bc417f85a687170e2c1c482ea8f4f0ccc15a417f83c605fa39dc37d08821114215838107f10de6084810f0f5d0d861b08379110e1fba1bcc16302ce1e721b0c7a70fea203a08bc36111ed03d60dc805b012e06b40dd8221043e000408b832d085610f4107804f015e03d421c88770442079c482874502c61da207ac44507f20d541c0837706fe010c06a80f504ea0a54452436191e2058c47a41178372016c0d6843d10ee06ec1108441087e0de41fc800106c2035408b4725920616a41a4c3330691045e07e821f0442079c48287310e761d143928105039a045c2f5490982be1c7a483c06100f123de3ab88f70e8510f60dc81bb085e10f4028805a887b02640ec8221087924163a682210eb1240e1fd859c92030fec31748ff85fe12742348411059e01e247ec3eb103123ee217844111f301fc0ee48f782be1c7247ac1790e2523c6478873e91e70a741a848f182ce1c5a21ec09900b60144478842f03ba03fc1b383af07f210f2478c09906ae03fc477c42f03b91fd60af87f4816302c4035805a91db01840c448eb85460d42235c48308d601e2474c30910b1239e1498346866b07c40318335042d23961df83cc861f06c4200830e80eb007c03a48e3877e09d2470c469096e208a445c1b1111504ae095804a91bf232c2f9424b8496103a187c453061d2376199834291b700841c884a291b30cc40ed83b3876603fa1bec37d018d028e01b80a2895b12b426748d790f20d1246ac1970819090e121827a91a7009c033808891a30ba404543a186260e840df8426905f20bc15a44099066) (ReplayFast.packedGroup 6 0xd12098c003008504be09984e281c303842fa812f0bce04dc2b2412f825e04c42bd41f78c1216f40fb86048307073c08c81830c050e261f4814484b31134475423f87120e2c12c823f060a0ea2210c30508410fce1f984d489f3038c06f876c825b13e409685da8e0305e43c346ff82c618a237ec6fd02ba05cc3c446fd8f1e059c3f146f180a220640fe81528c47188c26a460f889608a21f9c44b085e164444083f31032183a375c45711d50ce619c821889a30be41a284bd09261342343c30d069919ce1038892884310fc2108423071210b20bdc44b0fde1e740ac81bd0ff901e6030819f00f105d6406879d02161f020b2c1650dd21d5c0ba874682cb0594373816f0dd505960b6817b0e9505860b281690e39057e0b086730d0e05e40af86fc82c31bc40b0879b02d21e220b0c16102f61e2a378c6ef0de6058c37a46878ce61bec0b387088ce705f40bb81650fd919be0cc89068cdb0bf444a464388ae23ca31bc0130085126622688f288f311e40b881650fcd11e638281590dfd0fae1f584790dee05843c6447982ee057c37f43eb8f3a1c2c0b287ee80030004021422f856e01220a7c3eb029d02de1b980b7045e126423c42cd8e2e040c395425785920b3412b46298c521e2c3f6816b0fc918a6314879b02b21fea314c1570c51185e336866f06610f1614583c48c1f026447c4551867e1542060c1e3029203043c4440d85ee08e21cdc2ff035610321b8c3ff07fa0dc41fa839a8b7f0c4c21140b3812a02ca1d8c3b1020104ae148812a809f07fc02784d4815312cc05445af84a608ba116c1bb045913e6380870302f21bc2240c1bd090113460d08216869316bc18fc06f10410c4621788d8832f065c1a440bb80d210040db80ba815302a405382c90ce50b1614581c3863e12cc162405d80ba070a17dc1a109f10bce2df82f280530c44014402385f6008a1a4c2f106910f16149828f0c85092e17a828f006e092a1bfc23b08d50d1e01b8616863318dc47d426784d210bc26883bf05320f14133844306fe1a1a162c03705160d1c11c831d06320b1405388c30c1d1c9602c82be85af0bbc0b6816f05ad04ee09d84bc84970904125470d85160c7a233c28f08cd0d1e1458347063e12ca15dc05505751be6442881c8dcb01ec1be8442847b01ec11e80c68c6f0ac41578150899f10bc431443385de18da1e2c433078a133a250c005046600fc13e439b8736108218fc4a1107200dc05480a7059a0c7a267c33d04d20a6426784d68dbf0a4c36f43c785ee0f1a36fc865047118860fc86208db7066c0f8821a8dab017c05246c583c2048410c4691852608e231bc3ef0f4d171e1ad836d07f116ae1df82a104e9130e15783f8894f09a413f4077835201da252c3f10b8d0f362d58238878f0ccc25343bd83c218da1dcc33d1141099e19e826905320f1c1e683bd0772099a239c28f0042130a13bc27104da09ea135c26b0661090e13482950485092e2398839094a12cc12582768d0f0cf41e3826786e2099c4474673863a0d0a0d3c3f10952213c0d345c9866601541f885c88ccf0264268465b82161caa262c4590eb10ce646b849080c7018c0f880a883cb07942fb433583da0ce20c2c1a305ee07c419a84c502c60612305c0bf017a075219cc1f30c150b1e17f819f07f60ce20d3c1a7058d16ae44184948acf07c40318842809b0a3c026423d847a0b0209dc4930431038607085ab0276159a31bc13304310e7e455821c8727006c01f40a5873e0292163c393058d15ce11d8306899f0b741984483827a00dc2b94317852e0d320c2c3fb00c60614241887910a20c5a262c637098a133c41c8879062f0c5c18e83448cb30fc41634655859222c231ec2c90c79194e104875c8ca31fcc38681650f41193e0d1809303da077c32782c91099193e0f680930346077c413884d0c7a123231fc837081918f624e88b088bf04cc2f7404b88be012a31dc48d043518e6081879c8c6f0fec0cd840c8b5b049c2d6446f88de1e3c3f181650e0118ce1b1836d080a0b82317c35b06c60e9a140c36304660da411a82808c5b004c01f4403831e061c20181528c4710bc04c81fd0c4613da315c05102a5077604e833083b310bc0ee81d900fe0884220462982be1e4a313c30310f5188e02881d88c2b017c0c4460f806e09da2f6c0130059176e3fd81770f25028e02f80a28bb30b541984381870203122ebc7c10f5e043c3bb45d587f60bdc46a45d381f21eba25cc1f9097117362278880809f013c41045c985ee0d1425b849d08d222f22e3c3fb11a917061f7834a83a703e40e94215825207ac1e1821507ae130424745bf83e207b431142f385e617322d6c03503e6227405445ab81c204cc2ee413b827604d42ee447f843611fc0c244f983be215a27bc05b013d104e36f86d502121b6a0e5c1cb0f861fc40e687fe8397072c3de81c90f65072e0e781cb0fd50b8611982ad05d5022e16982e101150b6616c88d0817702fc05d818c8817054c0c642f383da16aa163c40b058e104a044c4f709f2002a014c0670052022214dc35705e501b6184829b0699013e036804f001516ae0f485c887bb02ec1ee44a385fe128a15dc333057511f60ba847c8b530bfc45c42bd86020af22d3c30d093515ce1cf80a68137026c19f857282570084095450983ee07e428445a38462))) (q (ReplayFast.packedGroup 6 0x30427e8041095500ae1898449038e15241b48363000a00c404680b50a8a1004060804b008204041e8802b054e03441a9828505160a242bf402b80560e9413140d18d261974342859902360e3205ac1e7037a15241b4800906c6001428c84dd051602d431881c30112019400083c90aca010c2cc823e816b114c116408d838e14740de836d001202d2025c453074100c60de81c706da0024018808d009602d603484010315012e1b180050a06034c025408d800a019405a404b89ba112428c85490012001402080890a1200dc14586dd0dae1c3406f80dd009500c6146851d08a606f41898363000a01a4200830f111600c4068824b01190a362248555038e0a3428e81bd06d20db41b1835b00d210041ee818e851b079c2a4836900120d8c00282a50c62137414681c3011200041e480430b3200e436642a5837a0db40048363000a01a420080d108150a8e03785e681531524002828b006e02a402084a90d9214f4150854a848308bc2248555104612f4249824109ce0ef4283424183d6144a11fc2a70dc108be118846b0a9d0806118823504e902d602180b483770a8c232419d8086096a0c6c05500c2065423a40f58c761aaa060c401067e01bc170408586520c8c175401b845e0d0a000c0010c3a021400d80c103fe08040f386050c36181c30885750b2e0fec1da88a710390306042861f055600040ff8201067e112c18283f7057e11ac118843f06f610ac23180c1085a10841ff81bb083e104411f40c181720d82042c08500021872042c01b0402181c2ba861b0c320a4c17780850c3e12a425b849d09490216100860703fe18440a4844b049a21dc3a2403b80a610ca00dc3970035007e17884a48037184c00d84550c3d006e2898511003621b42cb401b8402181c000861d01ea15d2000c01b0c86025400d8457000202bc16d88588003000400d845706be0ad427b401b803607fc308401b803e00ec032825b0c0a07fc100833f089e093443b80570e760efc22284410b8e0ca421583f906aa0d741bb84050016004c00d801d05d6021407b86070bc203042f7403b803e186c12680530402079c303861f0b2e0bdc0cf82ec803f07fc10084530c3608b401d86070a2215d42f080ab049a21dc0c681490b2e22ec00f802d0d2900ee229822d03fe0804301850d0a16177c01d824d0c1a014c199886f0b2a0efc451819c831b114c0de8855045a08040c680c3048217a40f1817a8483114c11681bd018605243f780d78f1a05ac3f340ab807601f6118846a80770c1406b4025815601f40128449049211442fa844d054a0ff4186834d050615c430085ff033604f41c88891099a0a5c26085f907ae0f0c2f74025804a01f401d85f506a20a5c24d82db056a22bc126825b1176010a01dc8af089200ec2af856f00c20a9415a83510b0a0aa4475856d07220a5c2b5833704820b1a01dc2a50bde07bc093830900c200ea184c8af0b2509261fd860080fb02ac2f8403b80420bf40cc85af00f9009605580250ae217c42dd830d069e169c2fa8449054a18042ff83fb033604f444883ab0db5009605585930ae20a94124844905fa008401d85b90b6201842d484a307f6116c1ca844d093219dc33a80250b6900ee1fe83090932011401d86ce86130a94224830887fb1124152844d061318042f885710b2603d42ff412b83560ff2055c5ef025617d422885a710d20ad42c985bb054a188c2f9809303f21bac2b880ab0bfd04ae18485ef025616ec037831f04b60a9441281e70be6109c1868687069e0a0c14b85ff0346077c2fc821587220852213c5ef0ae2049c15282490b26008412b85ff089a229434d412b8bde04ac2c981ab07fa15c2095c2110bde1a1c242857105460a5c093812b0bf10ff602f85ac876b01840a48870832f0fc41fd819686bf0c3422b88588613112430042a58bee0a9418483b511d201b41a685f90bea15c409e83d3025717bc1af814502561ce2152c2a50bfd0ed62fb83978612126a095c3c30bfd02ae02f8035025602aa1cac5b70b720e442d9418d8de223f41fe85be802f06340748016849701a40c681fd096102a601b824b0e1a02a21c2c3ff072e109a1bac73d11321d1a0c5c153031504ae41d812a86e7065439e432b801a0dca168c4f90d4903ae15882ab065613da06bc46b07ee0dec45440cb83d221ca012c24105a1004632a8011076a1aaa008c0110e0604341c1874e80230dd43818107021a19541da86ab0e661c1406b80eb01da03bc07387470d2e1d4c390800d04a600441c28373092e11b42448477097e11740658395033e009205bc253001a02da382c3b50caa030c35547038caa1c3c38187290e56044c41f87268e071954387807b0e5605bc39746c58912117401246ab8e1e1c6c08687168cb70cec22c463b8c76195608a865a8c771cb408487548af718ec166c6550af60414166466d8cca040c32f46558c761c9c387810f0e5518ee1be863b0caa1cb408287548cab044c083872a8c771c9c39b810d0e65095e01081ab05220e4410d848d093e11a412b866c83a707840e94609824e0862302c09510bd179e12d800500850e760d586550739176e109884b10e90136010804c8b5f11a431d437386e616ba2dec7c504a61aaa2bdc7270e660424388423b847609d22b2c02b10610ea603388c4871707ac36241339166) (q (ReplayFast.packedGroup 6 0x1f2a0c7c10d0da105c60b8810f022a1cda0b8c71102261c6a0b6c0fb049501a6034818f030d00ae237817102da055c37740178056005a11dc29504750bce01583f285870c34013885a855302d443b812c80cf08cc118825c804f009c03341fb8aee158c0fd8574829b21dc161814c831318f425b40798552018403c843d03110a9615287fc856f0d8c1b483cb0469013615b804c85630ac4179417182d605c2133c44704cd032e0ef80ca82d30be40b4421780221d6a068c31d063603420f9c1f30bd5066e0f4819b042d0c26245831d0636121c068401b8516006a17ec1ed0bb50bd617d857885e3004434c42e185c20bc2179c09706610bc640486b904a6201202dc00700b50bb642d84088033008434b4015802a0062067c0cf10d20e4a174c7b50ff2042c3c742d185d20b443d442e985d2036c27c878e85d31a8406c86b285c30b8440382550d6d0b8612782510d75056e0b8878902b61bca0b8c15902e21bea16dc7bb0f2e042c3ff42cf8da6042c36c412f825e14da023c0470ea10b26088880a8083004402042c7879e110c1d8824a857700443aa42a9920a1d1a01ac035068d08ee134823a854b088411187d2835306ac10b82a5091a0b3c23481a8854f040c1be8716838b0c041188001018221ec21d81c4854b085c1d5839a8547026418841a5827a069204dc1a10135012e0f8804a845b07ac2ba41ef83de049c22f41ef8ae204842ba41a5825215d20b4c199073e19ba047c12705fe06ac0f7806107f6086c116863f091a11a40b4866e80cf019c0474075834a01d200bc069035e0c4c414840110a6112c24084230962005a10ac2f704290a1e0f58608827704ec473421d80fe09ea10ac69110ca05ea09dc13d027507fe143821482fb068410e404f809e07fc305415f817202fc0af413385f204ca0a7c71f0e8a053c43b876902fa1bb2146c37d00f6111213dc5d704f618e43ee427b86f204143c24235846608d413d8000851305241b9428181fa0ec4220426786260e141fa83710b7d098e0088748831f100c0c7805105b1092e008825704961cda12bc0110e59092e081871a84830e0c03d887a83f30eb41ec8386839b11e40e686f682c702640ed40a783f2029a0aec2b5090a016a062c15d018a08bc2588176818b03140aec16302ba1cfc0b5816f0e260e043a1415d82b205740ab875707021c5a0b1c7470e7a0dd40b183810e9508fe0ea83ed03b505de0bb87470e2e05c43744177847e1c540bb86e6847f05ac0b686e2845f2224117817902de1c52117c74b02d61c72062c0c507020592062c62b06b203120b9c7f70f2e08bc0b98171100212c438340a7806a024c053886b081908be3fb879702b21fa20fac5e10bca07d42f1422d824e07bc23f411b85e6046c11681f503f6172a116c6210b89086610c822d0fa205643c1422d82e605743bc42198faa1dec0b387cc841f184c0f985ce806f160432280370b9d07de096862b0169074e40187ef039e1f020e6c79502b61e320d4c1a90359072620d875883871c5c0ac873e8107020c02d41bb855e0aac1bb841d07f106c616985d8833b0aac198412d825a067423e86f302e61c2205ac0b50dfa18a205ac6ff01690676096847d02d605bc37a418b84a61b020c1c005007e034a0c0c59f0001046e17981f681bb0bf4239407985fe01e2055c4470155028e11a80a281a70a0400040c18b460002054c569000102962b4826681471284000409b85f21252046c13d014a086416486de809704f42b3821b063a124443c88e680831d6c3a0872d03061c8a018c1bd06262332015c1b103fa183a000c4e7000208d4156809b0002001402085490a0212ac2c740018a5e046c00080d3089e071c1b4836d001204040a9804a800315642a4802b000200c427a8289081a12cc41c80a3011900ae2aa80d308a200ac474862f0ec615641c88542806300c400080a10a920da41b1800500820f2427380370b361b32018c4e701a60d7c2aa80050002028402083d304620c1c2a48031006e071c1b6800902a614fc0e486c680631524050870d096602a2000c5010062034c434802b067e060431985490462037443d8551086a030400082288183034c06e818100561544118887b086a21a419f86330a9203041158001800202b40c540c1800a087c060418b89ce00e43674181800a0b6c0ce40dd8012016c12640d381ba034c14f855482f704f410d40dd8682037401585590a920da41b183c908b216643b340dd81a608c411a85aa81af216421a855081a7034c29d80d701ba046e015855c81bb156415180310a86139c28e84f5027a07a412b40d781a61564015855d0a02034c015862f0a861524002804107221b2c01b84e681a706ec2a185550a920a1417a853b0a0e08e425e84930716144a068c1eb03a500ae2a48241089200ac27381c704620db4004853b09ea15541458153045e11ac22582bb00b60fbc0af837d0889028e04980a28183010c059408d8972136a025c7590e6207343a2403180ca179a015c0310056012c04681bd038e00241b6818102aa0d6c0a480c7016b18a405a87010df902d6314816f0df902360de81c700120db40c0815506b61064063814901ae05ea025c03100960ba42258480809700c401581bd038e06042f3820f0c1d00c6120853a80570c4c1208549000a00ac27085170a8a) (ReplayFast.packedGroup 6 0xac0ad4029800e027c21d815c803f092c00b401b86de0d7422483f8800b006c05e80b9017e00a408f8223043e007c002816b02ae1e32014c017017a02e4125827b017202fc1108022804310bc333401f802e02f405c80bf0f3a1fbc3e0827b02b2040c10f82a48037006c05e80bf03aa14b200dc017017a02e405f81e30036007c01087890216072c0e98225004710ec05a4021803e005c0f180bd017e075405c81cf02e60894401401f802e078c05e80b9017e1ec43b981590f6a08940e9401b802e078c05e80b9017e092c00d87b10ee6059c3df843b0455006e05e80b90036073c20781030f2d006e05c80bf0161002625888450c55001600b8795054a04243dc40018152060c00d853b003e08c41838181004600041b4800904660d8c1ad8005002e21a426480c701aa239402683cb005e0e9c13b824b02ea089407b81428037060400f801b0042071429340218082008417d85008043006c2aa801f04620c0406b85a08037139c108818100520004118802107de01040d5804f0036147c47282950a52051409e8030803708c400f802107de010401481ab009e150c424805306060db40c0800902a60c1c119800503be006c02a840d103a0a0c12f8067005a03cc0d480e90746079c0c3863080ab00a4020801f046212dc24e8469073a014c4248542809f00a4233818901b9010600f8231060e13d2010c01f04620c1c27a801f04620b040298627005206ac2a18467004222ca014c0230ab9007e00f80010052010414e80a28083007c0c14029803e14040c0801f004615742aa852f09ce00a414180a2804b06cc0fb401f8aa2000400f80c1052e10dc1a8401f84620004472804d000a00240c084c9002e008c19e836906da08cc1b1802510d2055406a83cb01a6007c13b803d009e0c5431980ad0081013e2a8843506da00240c0886902aa0d6c44980c70446088410c403d8e7605d2012c231000223940118459000a00240c084c9007a005c0128513028a174a026c00106d20d8c1e58242807b06042974029814e144a011c0a90052005c0118271028a139c1858555005200942ac803185261cd2011c07d0052005c0128023000203041008295030200c401e81e109da149c28f84df0a460134411403d89c213bc29b85350a62013440e4031800a00240c084c90576005a014c231000223940148271056d00a6225823108d6008c004859d09ed00960978137026a1382011c02504660c4c000833d055a008c03282eb082a105c1b68001067a1514004815106b6031c05a402580020cf41b482ad04660d8c1ad802501520f2c13b81d7002e031c125402586d203fc119800106c60d6c01283cb04ee005c0638174804b000414c823507b60802011c00103060a64051401f8a26005c091812509c5004600887550e560a9c399401b85ee07a40cd814909161244243887903a20d1200bc571003e17d400b804f004a141c28285930c0a233c12685fb0066015c19982ef007a17e40f7801a803f005c027802510d2093428385050b2617c4029805700b2233c01e85fb0c6e065c0188600802f16ec027859300aa12d441685050a0e009403a85fb06660bbc00f85f70046014c09c82b3078e0fbc11b8601118e005c14985fe804700a4176401f809e164c02a802500ea17ec25b849d051e005c30084cb003e0fc40d380530be2008c2ee807b0366059200bc02500ea17ec199804f0b260154259883900ee014c09c83ef002e17d403c85f303be07b43ac813b088e17fa03cc099085e0f3c13882a880ef013c2c98853013e17c404c88de80eb013c2c9834b00b215cc11e83ef0bee008c15f860080470094147804f0b26015425b849f093a175401181770be206cc2ee4055804a208c23385fb0ae617da027c055096e11a403b80790132013c2fa80250b76218404d40558ae201dc04c802505f208e440e828b0bfe02942fc404f809e01dc101833f00f215c418885f5004a0ccc41184b708d206842e480550266180409c807500420fbc2ee81b50bed01e603b804f00e6188c02788690b7615c403b802505f21354029807905aa0cf433582410bf21984145816b079901e615581fd054501de2b880770bea17cc01282f9029a208c03c414d809e21a42dd84b3107212e42f7407780ee17cc2b881df004a0be42f781ef0c120ce4248833310f201e62fd8239103a119c14585ff0bee08ec2fc407780ee07b40f9407783ce013c2f981eb069101760ef8286809f013c2f8805d0c0217d40cc8571004a018406e85f705f20dfc0a6405d804a01742e485fa80bb15c401281b900ee17da027c04f00ba17c42f98079059616ea03cc19f080e09242828507049a01ac02981e700f101762f8802505f2180402e814d831a17ea02ec04f0be60c140a682410292045c144841b029d013e02e8507009e16ea02ec099013e014c2f882f304921804217819500ba1b9438a874702f2185202ec5f1032a10bc02f809900e60094179809f01d6017430081d900a606b447e84690b9a01dc1dc84b70ae20f1420643118bf60aac151423b877e08ea16bc2ef06660d1425e8493027a04ec16b821a855309b430b403b86c200ec1f54017837a0fbc179844b002e0a341544025804a17f2187c2050195074618e831b03a10af641e826f057902360ef808c82eb05d418787a5021a1dda187c109022a)))) (q (q (ReplayFast.packedGroup 6 0x9c401c4001802e000c00084850d0e01cc19d8059002a027c02b8083001209c416380ad086a09ac137805b037602c400780290cf219f4072800c8013000400a809f0102005c0018449061a01ec40d837d01861b9406383cf020206cc2158355080a021400488cf0236082403a4015813a005404b8001061a11240e088d3001500560018001089206cc061809d00f10026343801d04f2010a001c30d069e0512000c003000200ec00a4001861a000c00084850d0e009c0a34001802a0024242843b013a10d4186834f0d0e0cec00b826b016201ec00080e10cf1002600a803f008a0f3c004404586fa08ba01fc015016a0df41e7800101890056186833b013e022c16c8015010d00e605c80bd003d00c60118388805700ac23740138026002a00ac015006100d634086830661001603f802f00fe0df4002402f804600b62bd8016804701440178023016e089400b802d00ce00d401f862d0726091c07b84d703f203d201ac0f504d2129c1d68034805b011401780b70446089400b80b3112621a403481430bda033c1f18039005a07d2034c22310420b9c0288023027e004426b836506d60f2a028c017005e02dc13880f4808b00bc11180a6806b09f413f824507be0f2a017c01700460cf403f80b701a5008e1128223089601ac00b80b7005e027c011832706420cb403b80f4805f088c112844b00d6005c05b809d01ea10ec096402384460894225806b014e005c02280b3016e027c0288877004600e4017803503f501461118225089601ac0538017089e02dc0348051004603d2028c09f001212c4028843709ee06c4139887a80d701ac05e83b301f603fc03f84310146026425d83cf02960a6c005819d05ca01c2069c1d70ce2197c08a8668808b01140988010819b097c078825c816f005c06080c301da0df4178822504460304061837d019a039c00b80d301aa04341318723002e04341c18217023202dc0b7807b102903561be801701820aea069c0c106fa095c00b400d84a60cac00686c4819b03bc00b8257002e0aec00b810d0ec1032e36186bb021a1ab2060c81b01fd02fe38c875f022a1d4201cc0c105b500be20982cf022a00e2016c0bf05a200b4065802f01be04343b740cb8d3a04343514039831e104a01ac0350ba200e42e140c181820434084879e81831dd408a87c280ab16441404041836e0102027c7590eca045438f40418626111c02a838506ae0d9c0278041088102fe17480bf0ee204543db40bf821204343c840bb816219e433f81130cf502c6058810f022a1a2a058c68d02221a22056c0b1017602b434f40bb8222044c35040b18d621a8c08786bc815b04543574019837e0062054c5c10b09029e217816280eb029c03a87df020a1f0a03ac11300e9029e3ff87bb020e1f5a034c1af00d2000c0a180cd00b5016602c82bc8147026426a842f03b612bc03f88fd079d022614d80fe80fb19b433140798d0e005c26a82bd04e20b1c00f829b020101de04e842880eb04343d6406b8452089c033c44f028501960b887550e2e0444399400180020b0a02dc00105d901560008266809f00041dd404d80020e62020c001085900ee000885a80630004419400b8002002a017c69d0ed6037c3b8402d822a00b435a80d90d4d00b607180db0f5500a6014879905921f62014c029021e04543f040298f46044c3c0402581ea005a00cc31308490046000806a800f083c3204005802e1d6438f81090e61000e0028539005a005c00181df017a001c0be811f0021001e00c800305f2122c248848710f20d140688510800700c40028007017e000c012803b088e00a42748021017613ec04481e9009900a6018803b088e006405c8029004200bc27588930e4a02ec0f38521029e242443340298076001427981c7005100ee2ad802509fe006401681df0346013c279860510ce1532012c041007602e405f8021004a13aa01dc041003200c41b780b906ba02fc01d83f90042148429583f1112e05843a1403b888e008405c80bf0a42208c25a882d0075010601881c703be07b402a844700820064050800500b6028405c80bf0ca2073410481910176219c278405b800a016c05d8652808300c422383f7008101562ad864f07e2153432783ef069613ca027c1e7112613ca026c149040a1fca018c02d003200141a081df006202e405f81170e8e07242624041817202fc1b04031817202fc0e1402f8346068429584eb0176064c28a402d804214b2014c0bb0ce5009602c817e803706840ef82fc8033001405e80bf0032006c04a802511de14b2012c5390a3602fc0ef84d88037146c0028539017e006c187852c8037001405e80070132083411f4019800a00b42a98029017a02fc00c84ff003614b404c88ee803714e408f81df01261b54279830d0d0e12141f4855709ca0c5c24185468033001429c836f0172001c412806f049a14b412d815d03be04c403680190d0e18140a3801b004900662a084e5000613cc0178018805b001405e80bf03ce075429c852d019607b428d831f09fd00a601480bd017200b400f80050a6602f405f809d11de14940ef80310876010400b81210a1d00c605e80b904f6005a014c0b9017a007c016809d005200c2020c0b9017e1f3c3be81670fb500c605c80bf022d00b605c80bd003e00b421d815e805b02e405f83ea8057) (q (ReplayFast.packedGroup 5 0xae400d8089001100ae04f817f012e0264420401b8706111c00483bf00a9003601e8064800f003c0a04001800200343244001800e18d401581df001e000401580070142082c19a874c800316042e7801b0b4a00ac000864d03560be400386350c26049c0f5821b091612442438879068a034400b40018056001c31a80010c96150405581df0c8e208c25e8493050e184a00dc02b000e18d4000864b0c0a191c19982ef068a12f4249801b006a193200dc02b1126079c00388270c69001e003800d80020964325400780560004003864a8003005c2c0802b0002006c2e7800d0c4a19240c9804a800300ac0f2800f0056006c2e780010b4a0034312819903e204d417e82130c6a122c04c842f1072018c0198037106a0b741dc401b801e00ac09a800d0c4a006c3248001049a11242d280530c9a066403082ff115a0794015401b805607940158095026a003431285410022027c0f3805302d216940228580801b006c31a802b0b0200fc2e7803b0086192400685a50e4a191c10782d6801b017c0d0800c8087112401dc02b0c9a160401f81a3001e00ac32685cf0c26083c0958215007500fe00d88250c69006e01f85cf0b02006c324802b0c2607ac02280430b490116015860505ae191a021c81d097a124c02e403f8056006c32481ed012602342c0401b8056006c09e85808037003c01f80010b4a006c015403f801e00042d2802b0b9e112404a806f049a0c7c32680af00a6184c0f381ab006604a42c0817b09161234247847b11fe118402483d5023a03e400b403b8c9200042d24035888e077c3ac402f801e081a015c00f0c81001e00384cf0c99001e3248007067e160401585a50b92191c155802f04060a8a017c5a50c4a023c309402b8c0a093402988970c8d00a61d4803b0499009603d8064800f003c32485cf0b0202640528645000e0b12011c00f0289003626a80530019003e00780230052005a011c00f0519002600b82cd004a0efc0a2801701ea0024197842f087210ac04f862b022d0026004801f00461102004c01704da0024017832509a600d2004c26d0086008c0048163013216340fe83188013005c1e0826d0562010c011843f0012210401581dd007e198a004c04503ba03ac0de8008808b210401183ea80870b3400b402d887601ec10e4005800a0edc0a283af005900fe34081090d1d00f6063835701fe15ea01cc0f5079e03ea013c001002e009c063800f005300140274027800a0d5c00b8455001e0ad42c881010079005606481dd0cbe19940878668801f00bc011801700fe0304032400d85f21be2004c2ab0985000e32c889b078d000634380030002) (ReplayFast.packedGroup 4 0xf9c3ac400584c20b840004003802e000c0118005005a0092001c005001610ec007801b00060ecc13a4003800a002c21d8003013201ec21783e9098e02ec135400f800a01ec004400b80060efc2c8400580060f3c1df800500060f3c4408099013e10bc015807700fe008c005400580060f3c0028099013e10bc010800f002201dc16f82af01d6013400c401180062204223842f0dca008c064400f800610bc04c809f0dca001c136801480170df403e4003802e003c2bc80110006077c2c385610aea00cc26883090715000e01385630022161c272800f0c0a224c467824d0052161402980570b06004c005802f003a20a42c581a30996000c1418285071e09940004027802215e42c3800f095a00d42b080270b16077c0d1864f10ce02a2013c0110af200d42b080270aee003c256858709ca1c9402085850b120ccc17781df034a0ce2013c00f0b0e21f40c284711072162c23484b31046161415f872500a6026c2b04011801e009c2b082f5002100d617d800e8023158c2bc80270ac2003c224858b0356093402982590b12139400881e7006a0694036821b000212341c888fe806b15d40138561001e11242c581ab04b216242c1829f002e00040f081fe806708b42bc400f801e15f2015c00f0cb5006e00d838304e600e200dc3830056))) (q (q (ReplayFast.packedGroup 3 0x9c12e82d503ad009e14180150012001c00c802105c6075a012c0070746008a010c2d305ba033200ac019000e03b40778260802701ec027400f8b7a04340c58810801b1b0c12888128017095412786bf021a1aa2002c00d00460034002800f000d0016006801500160014009801d80fe00c402a400b801a002c01140138042007400940218e2e00343aa810b0f8200c43aa810b001a00543e0800507ce008a00ec015001a0f941f08004801f03bc00740198036008a00ac01b0027008c006401180fe0b32006c00d00061a5c0238732801b09c4006400f801e09bc15080010d2e1d4c129874e801f001400d80168017) (ReplayFast.packedGroup 2 0x6003800d001203bc076801506fa0004004800300160e0c0078004801b00341f28022801b008c1f480130889002e3e48817021a2022001c00304b2008a001c0190002000c148828f000e0a0c32b83bf003609d41d9800901de03b4002800b01960034128810d0f8d00661418007002a002400c8021004a)) (q (ReplayFast.packedGroup 1 0x405d801f098e0244001800101fe007a002c003000205b4001800101fa0b32001c0c10af60006000801d000210c4002844300f6000c05f400580fe) (ReplayFast.packedGroup 0 0x170006000400880050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13090 : (runProg 6 (evenMask 217) (s13090,get4 s13090 0) p13090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h26 h63 h64 h70 h78 h80 h87 h90 h94 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13090 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z7774 u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1604,(R u107 Z3035 107),(R (R (R Z5507 u63 63) u86 86) u127 127)⟩,⟨Z594,Z2048,Z3574,(R Z6346 u64 64)⟩,⟨(R (R Z1093 u69 69) u86 86),(R u107 Z2269 107),(R (R Z4252 u63 63) u127 127),(R Z7248 u94 94)⟩,⟨Z1360,(R u113 Z2557 113),(R (R (R Z4875 u63 63) u72 72) u127 127),Z7429⟩⟩,⟨⟨Z159,Z1658,Z3100,Z5653⟩,⟨Z724,(R u102 Z2087 102),Z3680,(R Z6784 u94 94)⟩,⟨Z1203,(R u109 Z2319 109),Z4530,(R (R (R Z7311 u16 16) u80 80) u94 94)⟩,⟨(R u26 Z1425 26),Z2672,Z5009,(R Z7467 u64 64)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R u43 Z1789 43),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z5760 u63 63) u127 127)⟩,⟨(R u26 Z894 26),(R Z2206 u110 110),Z3829,Z6870⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z2435,(R (R Z4618 u63 63) u127 127),(R (R Z7349 u16 16) u80 80)⟩,⟨(R Z1461 u90 90),(R u126 (R u102 Z2777 102) 126),(R Z5232 u87 87),(R (R Z7604 u64 64) u94 94)⟩⟩,⟨⟨(R u43 Z522 43),Z1886,Z3395,(R (R Z6236 u16 16) u80 80)⟩,⟨Z999,(R u107 Z2234 107),(R Z4012 u72 72),Z7160⟩,⟨(R u26 Z1313 26),(R u113 Z2512 113),(R (R (R Z4750 u63 63) u72 72) u127 127),(R (R Z7388 u16 16) u80 80)⟩,⟨Z1521,Z2879,(R (R (R Z5339 u63 63) u87 87) u127 127),Z7678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7782 u94 94),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1621 u127 127),(R Z3073 u64 64),(R Z5532 u87 87)⟩,⟨(R Z613 u80 80),Z2057,Z3613,(R Z6458 u94 94)⟩,⟨Z1100,(R u107 Z2273 107),(R Z4376 u87 87),(R Z7263 u94 94)⟩,⟨Z1408,(R u113 Z2603 113),(R (R (R Z4900 u63 63) u72 72) u127 127),(R Z7435 u94 94)⟩⟩,⟨⟨Z176,(R (R Z1674 u80 80) u94 94),Z3104,Z5693⟩,⟨(R Z749 u16 16),(R u45 (R u43 Z2103 43) 45),Z3715,Z6811⟩,⟨Z1210,(R u109 Z2323 109),Z4540,(R (R Z7322 u16 16) u80 80)⟩,⟨(R u26 Z1429 26),Z2679,(R (R Z5046 u63 63) u127 127),(R Z7522 u94 94)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z1837,(R u126 Z3302 126),(R (R Z5810 u63 63) u127 127)⟩,⟨Z959,(R u43 Z2214 43),Z3860,(R (R Z7062 u16 16) u80 80)⟩,⟨(R u26 Z1255 26),(R (R Z2460 u16 16) u64 64),(R (R Z4672 u63 63) u127 127),(R (R Z7358 u16 16) u80 80)⟩,⟨Z1467,(R Z2834 u127 127),(R (R Z5257 u63 63) u127 127),Z7618⟩⟩,⟨⟨(R u107 Z548 107),(R u109 (R u102 Z1918 102) 109),Z3434,(R (R (R Z6258 u16 16) u80 80) u94 94)⟩,⟨Z1025,(R u107 Z2240 107),Z4054,(R (R (R Z7179 u16 16) u80 80) u94 94)⟩,⟨(R u26 Z1317 26),(R u113 Z2516 113),(R (R (R Z4799 u72 72) u86 86) u87 87),(R (R (R Z7397 u16 16) u64 64) u80 80)⟩,⟨Z1573,Z2886,(R (R Z5419 u86 86) u87 87),(R Z7697 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z7819,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1625,(R Z3077 u64 64),(R (R (R Z5541 u63 63) u87 87) u127 127)⟩,⟨(R Z617 u80 80),Z2068,Z3618,(R (R Z6600 u64 64) u94 94)⟩,⟨Z1108,(R u107 Z2277 107),(R (R (R Z4418 u63 63) u87 87) u127 127),(R (R Z7295 u16 16) u80 80)⟩,⟨Z1413,Z2645,(R Z4963 u86 86),Z7449⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u113 (R u65 Z1714 65) 113),(R u109 Z3150 109),(R (R Z5704 u63 63) u127 127)⟩,⟨(R Z773 u80 80),(R u109 (R u107 Z2141 107) 109),Z3756,Z6825⟩,⟨Z1214,(R (R u109 Z2328 109) u110 110),Z4556,(R (R (R Z7331 u16 16) u64 64) u80 80)⟩,⟨Z1446,(R u113 Z2725 113),(R Z5210 u86 86),(R Z7579 u94 94)⟩⟩,⟨⟨(R u65 Z440 65),Z1850,(R u126 Z3306 126),Z5854⟩,⟨(R Z985 u87 87),(R u43 Z2225 43),Z3864,Z7069⟩,⟨(R Z1304 u90 90),(R (R Z2485 u80 80) u110 110),Z4696,(R (R (R Z7364 u16 16) u80 80) u94 94)⟩,⟨Z1489,(R (R Z2839 u87 87) u127 127),(R (R Z5297 u63 63) u127 127),Z7641⟩⟩,⟨⟨(R u107 Z558 107),(R u102 (R u70 Z1985 70) 102),Z3463,(R (R Z6278 u16 16) u80 80)⟩,⟨Z1034,(R u43 Z2245 43),Z4098,Z7192⟩,⟨(R u26 Z1321 26),(R u113 Z2521 113),(R (R (R (R Z4812 u63 63) u72 72) u86 86) u127 127),Z7413⟩,⟨Z1578,(R u26 Z2962 26),(R (R (R Z5453 u63 63) u86 86) u127 127),Z7708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1649 u16 16) u64 64),Z3089,(R (R (R Z5576 u63 63) u87 87) u127 127)⟩,⟨(R u109 (R u78 Z654 78) 109),(R u102 Z2078 102),Z3633,(R (R Z6775 u16 16) u80 80)⟩,⟨Z1159,(R u45 Z2299 45),Z4496,(R (R Z7301 u16 16) u80 80)⟩,⟨Z1419,Z2663,Z4997,(R Z7456 u94 94)⟩⟩,⟨⟨Z310,(R Z1754 u38 38),(R u126 Z3189 126),(R (R Z5742 u63 63) u127 127)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2201,Z3762,(R Z6850 u94 94)⟩,⟨Z1218,(R u45 (R u43 Z2395 43) 45),(R (R Z4586 u63 63) u127 127),(R (R Z7340 u16 16) u80 80)⟩,⟨Z1456,(R u102 Z2763 102),(R Z5219 u86 86),(R Z7596 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),Z1866,(R Z3315 u127 127),(R (R Z5867 u63 63) u127 127)⟩,⟨Z991,(R u107 Z2229 107),Z3881,(R Z7098 u94 94)⟩,⟨(R u26 Z1309 26),(R u113 Z2508 113),(R (R Z4720 u63 63) u127 127),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94)⟩,⟨(R Z1515 u94 94),Z2867,(R (R Z5306 u63 63) u127 127),(R Z7655 u94 94)⟩⟩,⟨⟨(R Z588 u16 16),Z2029,Z3500,Z6302⟩,⟨Z1044,(R u43 Z2249 43),Z4208,Z7238⟩,⟨(R u26 Z1325 26),(R u113 Z2553 113),(R (R (R Z4858 u63 63) u72 72) u127 127),Z7423⟩,⟨Z1586,(R Z2996 u90 90),(R (R (R Z5493 u63 63) u86 86) u127 127),(R Z7737 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7775 u64 64) u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1610,(R u107 Z3041 107),(R Z5521 u87 87)⟩,⟨Z605,Z2049,Z3578,(R Z6348 u64 64)⟩,⟨Z1096,(R u107 Z2270 107),Z4268,Z7255⟩,⟨Z1371,(R u113 Z2558 113),(R (R (R Z4888 u63 63) u72 72) u127 127),Z7432⟩⟩,⟨⟨Z160,Z1660,Z3101,(R (R Z5662 u63 63) u127 127)⟩,⟨(R Z746 u16 16),(R u102 Z2089 102),Z3683,Z6789⟩,⟨Z1204,(R u109 Z2320 109),Z4532,(R (R Z7316 u16 16) u80 80)⟩,⟨(R u26 Z1426 26),Z2673,(R (R Z5011 u63 63) u127 127),Z7479⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),(R u107 Z1815 107),(R u126 (R (R Z3209 u94 94) u110 110) 126),Z5798⟩,⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R u43 Z2211 43),Z3830,Z6874⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z2457 u16 16),(R (R Z4620 u63 63) u127 127),(R (R Z7351 u16 16) u80 80)⟩,⟨(R Z1462 u90 90),Z2797,(R (R (R Z5234 u63 63) u87 87) u127 127),Z7608⟩⟩,⟨⟨(R u43 Z531 43),Z1887,Z3399,(R (R Z6242 u16 16) u80 80)⟩,⟨Z1003,(R u107 Z2235 107),(R Z4036 u72 72),(R (R Z7173 u16 16) u80 80)⟩,⟨(R u26 Z1314 26),(R u113 Z2513 113),(R (R (R Z4783 u63 63) u72 72) u127 127),(R (R (R Z7391 u16 16) u64 64) u80 80)⟩,⟨(R u26 Z1524 26),Z2881,(R (R Z5362 u63 63) u127 127),(R Z7688 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z7787 u94 94),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R Z1622 u87 87) u127 127),(R Z3074 u64 64),(R Z5533 u87 87)⟩,⟨(R Z614 u80 80),Z2058,Z3614,Z6478⟩,⟨Z1102,(R u107 Z2274 107),(R Z4378 u87 87),(R (R Z7264 u64 64) u94 94)⟩,⟨Z1409,(R u113 Z2604 113),(R (R (R Z4902 u63 63) u72 72) u127 127),Z7442⟩⟩,⟨⟨Z187,(R (R Z1675 u80 80) u94 94),(R u126 (R u109 Z3137 109) 126),(R (R Z5697 u63 63) u127 127)⟩,⟨Z750,(R u109 (R u107 Z2129 107) 109),Z3716,Z6812⟩,⟨Z1211,(R u109 Z2324 109),Z4542,(R (R (R Z7323 u16 16) u80 80) u94 94)⟩,⟨Z1432,Z2680,Z5048,Z7527⟩⟩,⟨⟨(R Z378 u16 16),Z1840,(R u126 Z3303 126),(R (R Z5813 u63 63) u127 127)⟩,⟨Z960,(R u43 Z2222 43),Z3861,(R (R Z7063 u16 16) u80 80)⟩,⟨Z1292,(R Z2482 u110 110),Z4680,(R (R Z7360 u16 16) u80 80)⟩,⟨Z1468,(R (R Z2835 u87 87) u127 127),Z5258,(R Z7629 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R u102 (R u70 Z1973 70) 102),Z3437,(R (R (R Z6260 u16 16) u80 80) u94 94)⟩,⟨Z1026,(R u107 Z2241 107),Z4078,(R (R Z7186 u16 16) u80 80)⟩,⟨(R u26 Z1318 26),(R u113 Z2517 113),(R (R Z4806 u72 72) u86 86),Z7398⟩,⟨Z1574,(R u113 Z2928 113),(R (R Z5420 u86 86) u87 87),(R Z7701 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z7823,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1646 u16 16),(R Z3078 u64 64),(R (R (R Z5558 u63 63) u87 87) u127 127)⟩,⟨(R u45 Z634 45),Z2069,Z3619,Z6664⟩,⟨Z1110,(R u107 Z2278 107),(R (R (R Z4420 u63 63) u87 87) u127 127),(R (R Z7296 u16 16) u80 80)⟩,⟨(R u26 Z1414 26),Z2648,(R (R (R Z4965 u63 63) u86 86) u127 127),Z7451⟩⟩,⟨⟨Z300,(R u113 (R u65 Z1720 65) 113),(R u109 Z3151 109),(R (R Z5706 u63 63) u127 127)⟩,⟨(R Z774 u80 80),Z2177,Z3758,(R Z6839 u94 94)⟩,⟨Z1215,(R u45 Z2330 45),Z4570,(R (R (R Z7334 u16 16) u80 80) u94 94)⟩,⟨Z1447,(R u113 Z2726 113),(R Z5213 u86 86),Z7584⟩⟩,⟨⟨Z459,Z1853,Z3308,(R (R Z5856 u63 63) u127 127)⟩,⟨Z986,(R u107 Z2226 107),Z3866,(R Z7073 u94 94)⟩,⟨(R Z1305 u90 90),(R Z2486 u80 80),(R (R Z4706 u63 63) u127 127),(R (R (R Z7365 u16 16) u80 80) u94 94)⟩,⟨Z1490,Z2840,Z5298,(R Z7643 u94 94)⟩⟩,⟨⟨Z565,(R u102 (R u70 Z1988 70) 102),Z3464,(R (R Z6280 u16 16) u80 80)⟩,⟨Z1035,(R u43 Z2246 43),(R (R Z4118 u63 63) u127 127),(R Z7193 u94 94)⟩,⟨(R u26 Z1322 26),(R u49 Z2525 49),(R (R Z4822 u72 72) u87 87),(R Z7414 u94 94)⟩,⟨Z1580,(R u126 Z2973 126),(R (R (R Z5463 u63 63) u86 86) u127 127),(R Z7711 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1650 u16 16) u64 64),Z3091,(R (R (R Z5580 u63 63) u87 87) u127 127)⟩,⟨(R u109 Z660 109),Z2080,Z3639,(R (R (R Z6778 u16 16) u64 64) u80 80)⟩,⟨Z1164,(R u45 Z2300 45),(R (R Z4510 u63 63) u127 127),(R (R Z7303 u16 16) u80 80)⟩,⟨Z1420,Z2665,Z4999,(R Z7459 u94 94)⟩⟩,⟨⟨Z320,(R u102 Z1768 102),(R u126 Z3195 126),Z5744⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2202 u110 110),Z3763,(R Z6851 u94 94)⟩,⟨Z1219,(R u109 (R u107 Z2409 107) 109),(R (R Z4588 u63 63) u127 127),(R (R (R Z7342 u16 16) u64 64) u80 80)⟩,⟨Z1457,(R u126 Z2771 126),(R (R (R Z5221 u63 63) u86 86) u127 127),(R Z7597 u94 94)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z1877,Z3339,(R (R Z6108 u16 16) u80 80)⟩,⟨Z992,(R u107 Z2230 107),(R (R Z3996 u72 72) u87 87),Z7103⟩,⟨(R u26 Z1310 26),(R u113 Z2509 113),(R (R Z4726 u63 63) u127 127),(R (R Z7373 u16 16) u80 80)⟩,⟨(R Z1516 u94 94),Z2870,(R (R Z5311 u63 63) u127 127),(R Z7658 u94 94)⟩⟩,⟨⟨Z589,Z2043,Z3536,(R Z6314 u94 94)⟩,⟨(R (R (R Z1089 u69 69) u86 86) u87 87),(R u43 Z2250 43),Z4210,(R Z7239 u94 94)⟩,⟨(R u26 Z1326 26),(R u113 Z2554 113),(R Z4864 u72 72),Z7424⟩,⟨Z1589,(R u43 Z3009 43),(R (R (R Z5498 u63 63) u86 86) u127 127),(R Z7739 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z7776 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1619 u87 87),(R Z3047 u127 127),(R Z5522 u87 87)⟩,⟨Z607,Z2054,Z3579,Z6428⟩,⟨Z1097,(R u107 Z2271 107),(R (R (R Z4366 u63 63) u86 86) u127 127),(R Z7256 u64 64)⟩,⟨Z1383,(R u49 Z2579 49),(R (R (R Z4893 u63 63) u72 72) u127 127),(R Z7433 u64 64)⟩⟩,⟨⟨Z165,Z1669,Z3102,(R (R Z5679 u63 63) u127 127)⟩,⟨(R Z747 u16 16),Z2092,Z3684,(R Z6797 u94 94)⟩,⟨Z1205,(R u109 Z2321 109),Z4534,(R (R (R Z7319 u16 16) u64 64) u80 80)⟩,⟨(R u26 Z1427 26),Z2674,(R (R Z5028 u63 63) u127 127),(R Z7485 u64 64)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),(R u107 Z1827 107),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z5801 u63 63) u127 127)⟩,⟨(R (R Z931 u86 86) u90 90),(R u43 Z2212 43),Z3858,(R (R Z7057 u16 16) u80 80)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z2458 u16 16) u64 64),Z4656,(R (R (R Z7352 u16 16) u64 64) u80 80)⟩,⟨(R Z1463 u90 90),Z2816,Z5248,Z7612⟩⟩,⟨⟨(R u107 Z545 107),Z1888,Z3432,(R (R Z6246 u16 16) u80 80)⟩,⟨Z1008,(R u107 Z2236 107),(R (R (R Z4046 u63 63) u72 72) u127 127),(R (R Z7177 u16 16) u80 80)⟩,⟨(R u26 Z1315 26),(R u113 Z2514 113),(R Z4789 u72 72),(R (R (R Z7394 u16 16) u64 64) u80 80)⟩,⟨(R u26 Z1530 26),Z2882,(R (R Z5372 u63 63) u127 127),Z7695⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7793 u64 64) u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1623 u87 87) u127 127),(R Z3075 u64 64),(R Z5536 u87 87)⟩,⟨Z615,Z2059,Z3616,(R Z6586 u94 94)⟩,⟨Z1104,(R u107 Z2275 107),(R Z4380 u87 87),(R Z7271 u64 64)⟩,⟨Z1410,(R u113 Z2605 113),Z4932,(R Z7443 u64 64)⟩⟩,⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z1677 u80 80) u94 94),(R u126 (R u109 Z3139 109) 126),Z5699⟩,⟨Z767,(R u109 (R u107 Z2139 107) 109),Z3722,Z6813⟩,⟨Z1212,(R u109 Z2325 109),(R (R Z4550 u63 63) u127 127),(R (R Z7328 u16 16) u80 80)⟩,⟨Z1444,(R u113 Z2708 113),(R (R Z5055 u63 63) u127 127),Z7570⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z1841,(R u126 Z3304 126),(R (R Z5815 u63 63) u127 127)⟩,⟨Z970,(R u43 Z2223 43),Z3862,(R (R Z7065 u16 16) u80 80)⟩,⟨(R Z1301 u90 90),(R (R Z2483 u80 80) u110 110),(R (R Z4690 u63 63) u127 127),(R (R (R Z7362 u16 16) u80 80) u94 94)⟩,⟨Z1471,(R (R Z2837 u87 87) u127 127),(R (R Z5267 u63 63) u127 127),Z7633⟩⟩,⟨⟨(R u107 Z556 107),(R u102 (R u70 Z1979 70) 102),Z3439,(R (R Z6270 u16 16) u80 80)⟩,⟨Z1027,Z2242,Z4080,(R (R (R Z7187 u16 16) u64 64) u80 80)⟩,⟨(R u26 Z1319 26),(R u113 Z2518 113),(R (R Z4809 u72 72) u86 86),(R Z7402 u94 94)⟩,⟨Z1575,(R u113 Z2937 113),(R (R Z5424 u86 86) u87 87),(R Z7703 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z7828,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1647 u64 64),Z3079,(R Z5568 u87 87)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u102 Z2076 102),Z3620,(R (R Z6768 u16 16) u80 80)⟩,⟨Z1113,Z2294,Z4470,(R (R Z7297 u16 16) u80 80)⟩,⟨(R u26 Z1416 26),Z2652,(R Z4968 u87 87),(R Z7452 u64 64)⟩⟩,⟨⟨Z308,(R u113 (R u65 Z1723 65) 113),(R u126 Z3185 126),(R (R Z5724 u63 63) u127 127)⟩,⟨(R Z775 u80 80),Z2178,Z3759,Z6844⟩,⟨Z1216,(R u45 (R u43 Z2383 43) 45),Z4572,(R (R Z7337 u16 16) u80 80)⟩,⟨Z1448,Z2734,(R Z5215 u86 86),(R Z7588 u94 94)⟩⟩,⟨⟨(R u26 Z475 26),Z1856,Z3309,(R (R Z5861 u63 63) u127 127)⟩,⟨(R Z988 u87 87),(R u107 Z2227 107),Z3868,Z7078⟩,⟨Z1306,(R u113 Z2506 113),(R (R Z4708 u63 63) u127 127),(R (R (R Z7366 u16 16) u80 80) u94 94)⟩,⟨(R Z1513 u94 94),Z2846,(R (R Z5302 u63 63) u127 127),Z7650⟩⟩,⟨⟨(R Z586 u16 16),(R (R u102 Z1990 102) u110 110),Z3465,(R (R (R Z6289 u16 16) u64 64) u80 80)⟩,⟨Z1038,(R u43 Z2247 43),(R (R Z4120 u63 63) u127 127),Z7200⟩,⟨(R u26 Z1323 26),(R u49 Z2528 49),(R (R (R (R Z4825 u63 63) u72 72) u87 87) u127 127),Z7415⟩,⟨Z1583,(R u126 Z2983 126),(R (R (R Z5472 u63 63) u86 86) u127 127),(R Z7732 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1651 u16 16) u64 64),Z3093,(R (R (R Z5583 u63 63) u87 87) u127 127)⟩,⟨(R u78 (R u70 Z702 70) 78),Z2083,Z3641,Z6780⟩,⟨Z1172,(R u45 Z2301 45),(R (R Z4512 u63 63) u127 127),(R (R Z7305 u16 16) u80 80)⟩,⟨Z1421,Z2669,(R (R Z5001 u63 63) u127 127),(R (R Z7460 u64 64) u94 94)⟩⟩,⟨⟨Z344,(R u102 Z1774 102),(R u126 (R Z3205 u110 110) 126),(R (R Z5746 u63 63) u127 127)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z2203 u110 110),Z3764,(R Z6852 u94 94)⟩,⟨Z1221,(R u109 (R u107 Z2419 107) 109),Z4600,(R (R Z7343 u16 16) u80 80)⟩,⟨Z1458,(R u102 Z2772 102),(R Z5225 u87 87),(R Z7601 u94 94)⟩⟩,⟨⟨Z512,Z1884,Z3359,Z6148⟩,⟨Z994,(R u107 Z2232 107),(R Z4004 u72 72),Z7129⟩,⟨(R u26 Z1311 26),(R u113 Z2510 113),(R (R Z4728 u63 63) u127 127),(R (R (R Z7376 u16 16) u64 64) u80 80)⟩,⟨(R Z1517 u94 94),Z2874,(R (R (R Z5326 u63 63) u86 86) u127 127),(R (R Z7659 u64 64) u94 94)⟩⟩,⟨⟨(R Z590 u16 16),Z2044,Z3564,Z6322⟩,⟨(R (R Z1090 u86 86) u87 87),(R u43 Z2251 43),Z4216,Z7246⟩,⟨(R u26 Z1327 26),(R u113 Z2555 113),(R (R (R Z4867 u63 63) u72 72) u127 127),(R Z7425 u94 94)⟩,⟨Z1599,(R u107 Z3028 107),(R (R (R Z5502 u63 63) u86 86) u127 127),(R (R Z7740 u64 64) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z7777 u94 94),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1620 u87 87) u127 127),Z3052,(R (R (R Z5531 u63 63) u87 87) u127 127)⟩,⟨(R Z612 u80 80),Z2055,Z3589,(R Z6448 u64 64)⟩,⟨Z1099,(R u107 Z2272 107),(R (R (R Z4368 u63 63) u86 86) u127 127),(R Z7257 u94 94)⟩,⟨Z1407,(R u113 Z2602 113),(R (R (R Z4897 u63 63) u72 72) u127 127),Z7434⟩⟩,⟨⟨Z175,(R (R Z1672 u80 80) u94 94),Z3103,(R (R Z5692 u63 63) u127 127)⟩,⟨(R Z748 u16 16),(R Z2100 u72 72),Z3708,Z6802⟩,⟨Z1209,(R u109 Z2322 109),Z4536,(R (R Z7320 u16 16) u80 80)⟩,⟨(R u26 Z1428 26),Z2675,Z5042,(R Z7488 u64 64)⟩⟩,⟨⟨Z372,(R u107 Z1828 107),(R u126 Z3301 126),(R (R Z5806 u63 63) u127 127)⟩,⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R u43 Z2213 43),Z3859,(R (R (R Z7059 u16 16) u80 80) u94 94)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z2459 u16 16) u64 64),(R (R Z4670 u63 63) u127 127),(R (R (R Z7353 u16 16) u80 80) u94 94)⟩,⟨Z1466,Z2819,Z5253,Z7613⟩⟩,⟨⟨(R u107 Z547 107),Z1889,Z3433,(R (R Z6248 u16 16) u80 80)⟩,⟨Z1016,(R u107 Z2239 107),(R (R (R Z4048 u63 63) u72 72) u127 127),(R (R Z7178 u16 16) u80 80)⟩,⟨(R u26 Z1316 26),(R u113 Z2515 113),(R Z4795 u72 72),(R (R (R Z7396 u16 16) u64 64) u80 80)⟩,⟨Z1572,Z2884,Z5378,(R Z7696 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z7796 u64 64) u94 94),Z88,Z88⟩,(R (R Z1624 u87 87) u127 127),Z3076,(R Z5539 u87 87)⟩,⟨(R Z616 u80 80),Z2067,Z3617,(R (R Z6598 u64 64) u94 94)⟩,⟨Z1106,(R u107 Z2276 107),(R Z4402 u87 87),(R (R Z7294 u16 16) u80 80)⟩,⟨Z1411,Z2628,Z4934,(R Z7444 u94 94)⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),(R u49 (R u1 Z1688 1) 49),(R u126 (R u109 Z3141 109) 126),(R (R Z5701 u63 63) u127 127)⟩,⟨(R Z772 u80 80),(R u109 (R u107 Z2140 107) 109),Z3724,(R Z6820 u94 94)⟩,⟨Z1213,(R u109 Z2327 109),(R (R Z4552 u63 63) u127 127),(R (R Z7330 u16 16) u80 80)⟩,⟨Z1445,(R u113 Z2714 113),(R (R Z5208 u86 86) u87 87),(R Z7577 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z1849,(R u126 Z3305 126),(R (R Z5851 u63 63) u127 127)⟩,⟨(R Z983 u87 87),(R u43 Z2224 43),Z3863,(R (R (R Z7067 u16 16) u64 64) u80 80)⟩,⟨(R Z1302 u90 90),(R (R Z2484 u80 80) u110 110),(R (R Z4692 u63 63) u127 127),(R (R (R Z7363 u16 16) u80 80) u94 94)⟩,⟨Z1477,(R (R Z2838 u87 87) u127 127),(R (R Z5284 u63 63) u127 127),(R Z7634 u94 94)⟩⟩,⟨⟨(R u107 Z557 107),(R u102 (R u70 Z1982 70) 102),Z3460,(R (R Z6272 u16 16) u80 80)⟩,⟨Z1028,(R u43 Z2243 43),Z4084,Z7191⟩,⟨(R u26 Z1320 26),(R u113 Z2519 113),(R (R Z4810 u72 72) u86 86),Z7407⟩,⟨Z1577,Z2946,(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127),(R (R Z7704 u64 64) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z7833,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1648 u16 16) u64 64),Z3085,(R (R (R Z5571 u63 63) u87 87) u127 127)⟩,⟨(R u109 (R u78 Z651 78) 109),(R u102 Z2077 102),Z3632,(R (R (R Z6770 u16 16) u80 80) u94 94)⟩,⟨Z1149,(R u45 Z2297 45),Z4476,(R (R (R Z7298 u16 16) u80 80) u94 94)⟩,⟨(R u26 Z1417 26),Z2659,(R (R (R Z4978 u63 63) u87 87) u127 127),(R Z7453 u94 94)⟩⟩,⟨⟨Z309,Z1731,(R u126 Z3186 126),Z5738⟩,⟨(R u49 (R u1 Z846 1) 49),Z2179,Z3760,(R Z6849 u94 94)⟩,⟨Z1217,(R u45 (R u43 Z2393 43) 45),Z4576,(R (R Z7339 u16 16) u80 80)⟩,⟨Z1449,(R u126 Z2762 126),(R Z5218 u86 86),Z7593⟩⟩,⟨⟨(R u78 Z486 78),Z1862,Z3310,(R (R Z5865 u63 63) u127 127)⟩,⟨Z989,(R u107 Z2228 107),Z3875,Z7087⟩,⟨(R u26 Z1308 26),(R u113 Z2507 113),(R (R Z4718 u63 63) u127 127),(R (R (R Z7368 u16 16) u80 80) u94 94)⟩,⟨(R Z1514 u94 94),(R Z2865 u64 64),Z5304,(R Z7652 u94 94)⟩⟩,⟨⟨(R Z587 u16 16),Z2018,Z3498,(R (R (R Z6291 u16 16) u64 64) u80 80)⟩,⟨Z1039,(R u43 Z2248 43),Z4206,(R Z7201 u64 64)⟩,⟨(R u26 Z1324 26),(R u113 Z2550 113),(R (R (R Z4848 u63 63) u72 72) u127 127),(R Z7422 u64 64)⟩,⟨Z1584,(R u126 Z2984 126),(R (R (R Z5480 u63 63) u86 86) u127 127),(R Z7733 u94 94)⟩⟩⟩,⟨⟨⟨Z158,Z1656,Z3099,(R (R (R Z5585 u63 63) u87 87) u127 127)⟩,⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R u102 Z2086 102),Z3654,Z6781⟩,⟨Z1201,(R u45 Z2310 45),Z4520,(R (R (R Z7306 u16 16) u64 64) u80 80)⟩,⟨Z1423,Z2671,Z5007,Z7464⟩⟩,⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),(R Z1781 u66 66),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z5751 u63 63) u127 127)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z2204 u110 110),Z3799,Z6865⟩,⟨Z1245,(R u109 (R u107 Z2421 107) 109),Z4604,(R (R (R Z7344 u16 16) u80 80) u94 94)⟩,⟨Z1459,(R u126 (R u102 Z2774 102) 126),(R Z5231 u87 87),(R Z7603 u94 94)⟩⟩,⟨⟨(R u43 Z519 43),Z1885,Z3392,(R (R Z6234 u16 16) u80 80)⟩,⟨Z997,(R u107 Z2233 107),(R Z4008 u72 72),(R Z7141 u94 94)⟩,⟨(R u26 Z1312 26),(R u113 Z2511 113),(R (R Z4736 u72 72) u86 86),(R (R Z7384 u16 16) u80 80)⟩,⟨(R u26 Z1520 26),Z2875,(R Z5329 u87 87),Z7663⟩⟩,⟨⟨(R Z591 u16 16),Z2046,Z3572,Z6334⟩,⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R u43 Z2252 43),(R (R Z4250 u63 63) u127 127),(R Z7247 u64 64)⟩,⟨(R u26 Z1330 26),(R u113 Z2556 113),(R Z4872 u72 72),Z7426⟩,⟨Z1601,(R u107 Z3033 107),(R (R (R Z5505 u63 63) u86 86) u127 127),(R Z7772 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13090 ok13090)
