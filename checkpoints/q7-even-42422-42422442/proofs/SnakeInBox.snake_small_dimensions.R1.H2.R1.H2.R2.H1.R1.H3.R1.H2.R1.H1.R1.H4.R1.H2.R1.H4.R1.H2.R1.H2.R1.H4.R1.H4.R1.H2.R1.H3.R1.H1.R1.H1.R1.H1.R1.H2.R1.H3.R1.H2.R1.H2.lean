import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 1144006674530418728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772278987) (lf 7822347334334842257472) (lf 15772278987) (lf 15772278987)) (node (lf 68726792233005) (lf 1044938479052324906) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84122371432581) (lf 13423370392) (lf 84122371432581) (lf 84122371432581)) (node (lf 95119232770189) (lf 1135043455740772472) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135043605) (lf 720652915320127496) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919587504)) (node (node (lf 26939175854089) (lf 864793393975787578) (lf 26939175854089) (lf 26939175854089)) (node (lf 2007205) (lf 8265006128515753967656) (lf 2007205) (lf 2007205)) (node (lf 1663131) (lf 96766418878476) (lf 1663131) (lf 1663131)) (lf 16846315707)) (node (node (lf 7969714099905612644488) (lf 7084261372214724771856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 15034024032) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 107764757299268) (lf 6778560549) (lf 6778560549)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 15033630816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 131954818023500) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 107763951239216) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 109962102816798) (lf 2885804043) (lf 2885804043)) (node (lf 1450033) (lf 116558836432926) (lf 1450033) (lf 1450033)) (node (lf 974871) (lf 7231862342004387381256) (lf 974871) (lf 974871)) (lf 16712114419)) (node (node (lf 114908697059465) (lf 954870336271843392) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 123156845821996) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 129751768203276) (lf 16980353237) (lf 16980353237)) (lf 1139544861982818492)) (node (node (lf 156136825323532) (lf 116557896908816) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953460897) (lf 136353669906516) (lf 12953460897) (lf 12953460897)) (node (lf 16040927463) (lf 7674593222366639472676) (lf 16040927463) (lf 16040927463)) (lf 3162419))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 15637749925) (lf 927847086555775040) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434573) (lf 87970326142988) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796814) (lf 1071971073140834384) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 81000834017446539126980612) (lf 109964250382376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766697) (lf 8265006123018195828766) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510288981) (lf 114358336749576) (lf 6510288981) (lf 6510288981)) (lf 1040503)) (node (node (lf 7674638247921714299016) (lf 139651063988300) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9224218816401005428890) (lf 1144024268058640428) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1013431976714764496) (lf 8707800029585975410702) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3350935)) (node (node (lf 88521357598865) (lf 9150449830861283524624) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377182341) (lf 9150449853951027707962) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789404873) (lf 882808892064038948) (lf 132506789404873) (lf 132506789404873)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 864780748316999696) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 136349643374668) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132506252353737) (lf 14966636582) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992432) (lf 130855843250256) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87420906365067) (lf 12885450816) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 9298275992726942973982) (lf 1466419) (lf 1466419)) (node (lf 761883) (lf 6272631652368769122316) (lf 761883) (lf 761883)) (lf 16712114393)) (node (node (lf 954846693886673028) (lf 711652313672171536) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956091) (lf 116560715481146) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892547) (lf 936838893184614436) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 303139) (lf 10604445726) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 9372062984415078187066) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 846774597621006374) (lf 7315742763) (lf 7315742763)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 1035920284480454790) (lf 94568201158700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 9371873836529263165504) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 107763548586026) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110512261111941) (lf 131951596797987) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318390243469) (lf 7084306415907579953182) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117540287063797563540) (lf 76974940848136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852679219)) (node (node (lf 44531361882121) (lf 107214866579514) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443023509) (lf 109962437689384) (lf 16443023509) (lf 16443023509)) (node (lf 6510321749) (lf 936852085981970444) (lf 6510321749) (lf 6510321749)) (lf 1711436586065756268)) (node (node (lf 3959676955) (lf 7084306408210998558736) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 13825065036) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 1540256) (lf 15638241445) (lf 15638241445)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 17046896766) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 1080987069293920352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291535) (lf 134152230699056) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624254603) (lf 954870333990141982) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446957) (lf 138549069316126) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777863) (lf 6567788562548890320904) (lf 1777863) (lf 1777863)) (lf 139104933028053)) (node (node (lf 88520417976457) (lf 1135014321366990912) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104751532957843482) (lf 139649520484396) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1040479) (lf 103364831592462) (lf 1040479) (lf 1040479)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777399822) (lf 138548129792016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 136354475212896) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 6567806592340562624548) (lf 16577847527) (lf 16577847527)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289417) (lf 1116998270905679936) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843434513) (lf 14966489108) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 15570796648) (lf 1974385) (lf 1974385))) (node (node (lf 79174300680324) (lf 1144021519011135528) (lf 79174300680324) (lf 79174300680324)) (node (lf 132504104607917) (lf 9371810767442782191646) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368585) (lf 846754804666581004) (lf 14564368585) (lf 14564368585)) (lf 17114783987)) (node (node (lf 3422724115) (lf 1144030866671910996) (lf 3422724115) (lf 3422724115)) (node (lf 139101174472891) (lf 9150512896649229615148) (lf 139101174472891) (lf 139101174472891)) (node (lf 1013431976446263456) (lf 103364831641620) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293449)) (node (node (lf 123705863954577) (lf 927851484065415184) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670170696942895236) (lf 1080966172667117626) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388457) (lf 1071960076413943844) (lf 132506789388457) (lf 132506789388457)) (lf 3490125))) (node (node (node (lf 7305658333200028598407) (lf 1008913528579162128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 1117005967487074382) (lf 59926672416811) (lf 59926672416811)) (node (lf 1080987069898670280) (lf 1004407182454145074) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 13577312604388730732592)) (node (node (lf 113810124955787) (lf 13826023502) (lf 113810124955787) (lf 113810124955787)) (node (lf 16308986035) (lf 11274911784) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608356753915930) (lf 7231862344203410636812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523849851)) (node (node (lf 10671562903) (lf 837753103238774800) (lf 10671562903) (lf 10671562903)) (node (lf 4228341791) (lf 138550948364346) (lf 4228341791) (lf 4228341791)) (node (lf 1990851) (lf 103365234393126) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 1351843) (lf 86871619764254) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 954873085050912832) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 1044938478783889446) (lf 15906726091) (lf 15906726091)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 1116987275789402156) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 9371900858127027437632) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 855787295105073200) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6198790635083801870468) (lf 138551552573564) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577741) (lf 900814494077648926) (lf 130304007577741) (lf 130304007577741)) (node (lf 729171) (lf 81372987424776) (lf 729171) (lf 729171)) (lf 2007157)) (node (node (lf 10035389090457605750796) (lf 1080971125435793466) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1581209) (lf 8855364989270316662824) (lf 1581209) (lf 1581209)) (node (lf 6241820749) (lf 1098981672567603212) (lf 6241820749) (lf 6241820749)) (lf 1711436585663037532)) (node (node (lf 12550627475) (lf 94567664025616) (lf 12550627475) (lf 12550627475)) (node (lf 106115691421873) (lf 16912449612) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547845) (lf 13959954512) (lf 16443547845) (lf 16443547845)) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289447) (lf 954865385785163834) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405532684431) (lf 1144052852273938508) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 1044939579771912254) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13624500363) (lf 1134996726899245086) (lf 13624500363) (lf 13624500363)) (node (lf 62125695639569) (lf 837756397210255390) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023635) (lf 846773496096096264) (lf 2023635) (lf 2023635)) (lf 139104664461525)) (node (node (lf 114909770817677) (lf 139651400097918) (lf 114909770817677) (lf 114909770817677)) (node (lf 138001394393259) (lf 8264979109117012951084) (lf 138001394393259) (lf 138001394393259)) (node (lf 2089183) (lf 846770197963816974) (lf 2089183) (lf 2089183)) (lf 1148555360443678942)) (node (node (lf 105014166282391) (lf 837748700628860944) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 846773497975144484) (lf 15503777959) (lf 15503777959)) (lf 3473729))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 10994736873683535806474) (lf 116561655562324) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192721) (lf 12617777247) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 15973449838) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94567664820356) (lf 109962706837548) (lf 94567664820356) (lf 94567664820356)) (node (lf 132503030800529) (lf 1144024267119116318) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950553) (lf 78074720927756) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466164312)) (node (node (lf 5704425477) (lf 1144037463741677664) (lf 5704425477) (lf 5704425477)) (node (lf 12953559213) (lf 9150593961442522431532) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 846773496901402644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162383)) (node (node (lf 123708011454617) (lf 1116971880478769168) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893181639) (lf 8855364999165921312826) (lf 13893181639) (lf 13893181639)) (node (lf 136904835670185) (lf 127554355527716) (lf 136904835670185) (lf 136904835670185)) (lf 3539279))) (node (node (node (lf 9740061023700435124228) (lf 1144021517400522768) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055082509) (lf 1117009266021957716) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 1728700) (lf 696403) (lf 696403)) (lf 132507192074449)) (node (node (lf 927820697673220230) (lf 16107724912) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466517) (lf 131952670539816) (lf 1466517) (lf 1466517)) (node (lf 2056413) (lf 91268860657676) (lf 2056413) (lf 2056413)) (lf 8523833403)) (node (node (lf 711652314142883974) (lf 1008889889079164944) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115691405471) (lf 113262583201856) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852597349) (lf 103365502828586) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 10773096719422698307588) (lf 1134993977717522462) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8560262142083443769540) (lf 1135017070146060352) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 127554489745446) (lf 16040943787) (lf 16040943787)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 57727649128487) (lf 1638552) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827885064449117683724) (lf 9298276011418640646208) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994218402152620) (lf 1062952877964492848) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7379454317793767399558) (lf 13087522846) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8707655931444491223180) (lf 102265185058846) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 680007) (lf 1044923083607834632) (lf 680007) (lf 680007)) (lf 68727597867093)) (node (node (lf 97316511015053) (lf 109964049014848) (lf 97316511015053) (lf 97316511015053)) (node (lf 2039961) (lf 105564659515436) (lf 2039961) (lf 2039961)) (node (lf 761933) (lf 8707800028486463782924) (lf 761933) (lf 761933)) (lf 1139548161054703804)) (node (node (lf 156132396138508) (lf 9371720687753653223440) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115691323553) (lf 131955220676686) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 15973220462) (lf 1892455) (lf 1892455)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 11879653541) (lf 1135009370880311354) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125265038) (lf 9372026969911710318676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 1062957276816310340) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3020038157) (lf 13087604776) (lf 3020038157) (lf 3020038157)) (node (lf 11216124826914660876304) (lf 900825489194090526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1630359) (lf 855787292420718600) (lf 1630359) (lf 1630359)) (lf 9298276040563618513108)) (node (node (lf 114910844559497) (lf 136350381572172) (lf 114910844559497) (lf 114910844559497)) (node (lf 7010609527555859234970) (lf 109962706124844) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348696) (lf 1044938477173276686) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104918) (lf 864770298393133072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565910645915652) (lf 139654889193596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 96768029491236) (lf 66528037642281) (lf 66528037642281)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 878296495001272336) (lf 10134560903) (lf 10134560903)) (node (lf 837764100167843978) (lf 138551888117884) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858284177) (lf 1826976) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695729) (lf 129755526299716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 17043571204103) (lf 12483584058) (lf 17043571204103) (lf 17043571204103)) (node (lf 1080961228892078224) (lf 9298113863140357341214) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711884953) (lf 103364831576076) (lf 16711884953) (lf 16711884953)) (lf 1693419988264484952)) (node (node (lf 10268876933) (lf 1144046259834699888) (lf 10268876933) (lf 10268876933)) (node (lf 1135012671898730668) (lf 9372062976718496792620) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1876163) (lf 12617678868) (lf 1876163) (lf 1876163)) (lf 3375377)) (node (node (lf 1008911880453079192) (lf 9298275985030361579536) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893165191) (lf 8855446063959214129210) (lf 13893165191) (lf 13893165191)) (node (lf 9150634525732254580904) (lf 846773498109362214) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473749))) (node (node (node (lf 84122371432583) (lf 1597592) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 1135030261601239136) (lf 97318390292645) (lf 97318390292645)) (node (lf 1990867) (lf 15571083368) (lf 1990867) (lf 1990867)) (lf 132507057856689)) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (node (lf 1548453) (lf 837761894768394280) (lf 1548453) (lf 1548453)) (node (lf 1728715) (lf 8707628891700623392780) (lf 1728715) (lf 1728715)) (lf 16980598971)) (node (node (lf 10805780629) (lf 1143997877900525584) (lf 10805780629) (lf 10805780629)) (node (lf 105565935583390) (lf 136352327729216) (lf 105565935583390) (lf 105565935583390)) (node (lf 7315693637) (lf 1044931881311469616) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 11611218085) (lf 109962438311976) (lf 11611218085) (lf 11611218085)) (node (lf 8560262142083443769480) (lf 1080969471202000960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 846774597889441834) (lf 1941613) (lf 1941613)) (lf 3539297))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 11543969836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 8855365002464456196160) (lf 13893197963) (lf 13893197963)) (node (lf 110016824881924623630630956) (lf 1062952877561839658) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 92918464454789) (lf 13087473740) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125925) (lf 1144050654995529848) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632900) (lf 6493884492663606050824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1085498367919390896)) (node (node (lf 44531361898505) (lf 878307492936286266) (lf 44531361898505) (lf 44531361898505)) (node (lf 2007189) (lf 8855301938875533361192) (lf 2007189) (lf 2007189)) (node (lf 2056347) (lf 846774595876175884) (lf 2056347) (lf 2056347)) (lf 16846250171)) (node (node (lf 1269787) (lf 711647911062257680) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 16644636792) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709733) (lf 114361827065936) (lf 15906709733) (lf 15906709733)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 16107372656) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028331806735) (lf 138551887888460) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574823) (lf 8560226095687728234544) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9597722763) (lf 109964250300446) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605737) (lf 123155906297886) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038938879508502) (lf 8560027915313891016712) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980549875)) (node (node (lf 97317584773263) (lf 1008913531800387648) (lf 97317584773263) (lf 97317584773263)) (node (lf 34638576115755) (lf 131952938975276) (lf 34638576115755) (lf 34638576115755)) (node (lf 138553499295956) (lf 130851279847436) (lf 138553499295956) (lf 138553499295956)) (lf 2089087)) (node (node (lf 1302559) (lf 123154966773776) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 138552693194836) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16577798375) (lf 8560036937906308562980) (lf 16577798375) (lf 16577798375)) (lf 3227955))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 954868684320047168) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523155985) (lf 116011094343692) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144046262788374734) (lf 13960183888) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 95117487743115) (lf 954870334661230632) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390276241) (lf 8855301933377975222302) (lf 97318390276241) (lf 97318390276241)) (node (lf 8120901717) (lf 134149546344456) (lf 8120901717) (lf 8120901717)) (lf 16712130803)) (node (node (lf 7674638256168252850316) (lf 1008922877850550356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9224227823600260169882) (lf 1080958476085723180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8302034753247350751392) (lf 114358739402766) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178761)) (node (node (lf 106113677910169) (lf 9298023783451228373008) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276696404162) (lf 9298023806540972556346) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789404841) (lf 936852087592583204) (lf 132506789404841) (lf 132506789404841)) (lf 3375437))) (node (node (node (lf 13355835527) (lf 878307490117713936) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 138548666662988) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 116011094638640) (lf 123709085524113) (lf 123709085524113)) (node (lf 111225344864161882050265136) (lf 129757942218856) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 113809185431691) (lf 13087801408) (lf 113809185431691) (lf 113809185431691)) (node (lf 7718002739) (lf 94569274638376) (lf 7718002739) (lf 7718002739)) (node (lf 1007691) (lf 6493992581253686394892) (lf 1007691) (lf 1007691)) (lf 16712016089)) (node (node (lf 253975) (lf 756688309945958416) (lf 253975) (lf 253975)) (node (lf 4362592287) (lf 123157785346106) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1044925284241702948) (lf 1990891) (lf 1990891)) (lf 3227925)) (node (node (lf 319523) (lf 837756402310529054) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 9372080998813587701818) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 8560090982201348735014) (lf 7449960491) (lf 7449960491)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 954857689203769388) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551710733) (lf 8855392024062220468288) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 130853293113386) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 110511187435657) (lf 131951596798019) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577765) (lf 9371702681051725103134) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406036) (lf 720654014831771656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577896691)) (node (node (lf 44533509398541) (lf 954870335869190202) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098981675118133396) (lf 1008916278968844328) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510321741) (lf 1044938477039058956) (lf 6510321741) (lf 6510321741)) (lf 1711436586065756252)) (node (node (lf 10671579283) (lf 756683907336044560) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 14227767372) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 12751994942) (lf 16443613413) (lf 16443613413)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 864793393237590074) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929432590) (lf 1135030259721961548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584177088541573222) (lf 1044938479589195826) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476787339) (lf 1080971123556745246) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 139648580960286) (lf 62125695672337) (lf 62125695672337)) (node (lf 2023641) (lf 846767998537875464) (lf 2023641) (lf 2023641)) (lf 16980582645)) (node (node (lf 97316510998665) (lf 1144021520621748288) (lf 97316510998665) (lf 97316510998665)) (node (lf 94905178124557991190806554) (lf 900822191598682156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778271) (lf 10738581518) (lf 778271) (lf 778271)) (lf 14093884494345342271550)) (node (node (lf 10551960982613777367054) (lf 139647641436176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 138553498501216) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 846770199440212004) (lf 16040911047) (lf 16040911047)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 15637749897) (lf 1135012669415194688) (lf 15637749897) (lf 15637749897)) (node (lf 62128917192781) (lf 122606553661476) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 1071986466303623276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774698310208405636) (lf 11544059948) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833297) (lf 109961766600734) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 7674485122781442850828) (lf 16711885013) (lf 16711885013)) (lf 17114783975)) (node (node (lf 7748434236364146507923) (lf 1080987068958376032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107373) (lf 8855392013067104190508) (lf 12685107373) (lf 12685107373)) (node (lf 843877) (lf 10738630676) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 123708011454623) (lf 1080973871396290576) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276495052932) (lf 1116994970222952506) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803273) (lf 12617809956) (lf 136905372803273) (lf 136905372803273)) (lf 3359055))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1144027565251346510) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322158224) (lf 14966734898) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 132507192107241)) (node (node (lf 113810124955783) (lf 14228676692) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089973376418857106) (lf 113260972589096) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827037) (lf 7674584201973245181964) (lf 1827037) (lf 1827037)) (lf 8389615675)) (node (node (lf 10268893319) (lf 864774701003046928) (lf 10268893319) (lf 10268893319)) (node (lf 8523341883) (lf 139650460008506) (lf 8523341883) (lf 8523341883)) (node (lf 8929278100447367282850) (lf 936839992696242214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391773)) (node (node (lf 1368227) (lf 1008893188150919198) (lf 1368227) (lf 1368227)) (node (lf 119311039013001) (lf 1008916280579457088) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 1062952877293404198) (lf 15906726059) (lf 15906726059)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 1144008873553674284) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 8855446067257749012544) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 882808892869345328) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379382255801213173892) (lf 139651064201342) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 774706002426953758) (lf 130303739076749) (lf 130303739076749)) (node (lf 729159) (lf 738678308946083848) (lf 729159) (lf 729159)) (lf 68727597867123)) (node (node (lf 10035389090457605750792) (lf 1116999922454822970) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 2040001) (lf 9150593959243499175976) (lf 2040001) (lf 2040001)) (node (lf 8389369941) (lf 12617613324) (lf 8389369941) (lf 8389369941)) (lf 139104664527069)) (node (node (lf 12550627467) (lf 6862963493724590800912) (lf 12550627467) (lf 12550627467)) (node (lf 106115691421857) (lf 17046683724) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547813) (lf 1071984265401319528) (lf 16443547813) (lf 16443547813)) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 11342766217) (lf 1008908581313708090) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092566125297862) (lf 8265096221399022469198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 1098982775300456510) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155085) (lf 1135014319085289502) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 7822257243650597011486) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827015) (lf 8560081958509419560968) (lf 1827015) (lf 1827015)) (lf 16980549861)) (node (node (lf 114910844559501) (lf 116561319460940) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015911276715) (lf 8855274919476792344620) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826975) (lf 7674638246268285353998) (lf 1826975) (lf 1826975)) (lf 1148555360443547838)) (node (node (lf 105014166282383) (lf 9150422809263519252496) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042086981) (lf 139654083887216) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 7674638258362913259556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 123158725328992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396716465226540220432) (lf 127558315409512) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856913457) (lf 16376103028) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171471) (lf 109964250415148) (lf 1171471) (lf 1171471)) (node (lf 132504104607889) (lf 1116979577060163614) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272217) (lf 846758103201513484) (lf 15101272217) (lf 15101272217)) (lf 1693419988264583272)) (node (node (lf 1243039678052057092) (lf 1117024659922944112) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980123837) (lf 9371954890327439704108) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 96766955749396) (lf 1892581) (lf 1892581)) (lf 3244303)) (node (node (lf 123708011454609) (lf 1143993478645645328) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503794375) (lf 8265096210403906191418) (lf 15503794375) (lf 15503794375)) (node (lf 9150666052579048063176) (lf 130852890460196) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342673))) (node (node (node (lf 1188972292462395396) (lf 89620802109470) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416805) (lf 1135023664531472468) (lf 59926672416805) (lf 59926672416805)) (node (lf 680003) (lf 1827004) (lf 680003) (lf 680003)) (lf 132507192074417)) (node (node (lf 927828394321764490) (lf 16643981347) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2007219) (lf 136350717116456) (lf 2007219) (lf 2007219)) (node (lf 1810587) (lf 6494019602851450667020) (lf 1810587) (lf 1810587)) (lf 17114833147)) (node (node (lf 88520954929289) (lf 1080947483117223952) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117051) (lf 116561118134336) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258181) (lf 11409817642) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 88255274378863047984037892) (lf 1144001176972279838) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7969930299079227113608) (lf 1144024269400817728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 6567833617236861780010) (lf 16846250155) (lf 16846250155)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 1245260) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 9372081002112122585152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399415980) (lf 1098981674983522352) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7379454317793767399556) (lf 878304192522305566) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8707709976289488486540) (lf 105563719991326) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 679959) (lf 10738532360) (lf 679959) (lf 679959)) (lf 68727329300565)) (node (node (lf 114908697059469) (lf 109964250579008) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711688345) (lf 13423181868) (lf 16711688345) (lf 16711688345)) (node (lf 1024093) (lf 8781587004781436207116) (lf 1024093) (lf 1024093)) (lf 1139548161054572732)) (node (node (lf 1279072873453092876) (lf 102264245534736) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953559217) (lf 138552290541646) (lf 12953559217) (lf 12953559217)) (node (lf 7449944167) (lf 16375873652) (lf 7449944167) (lf 7449944167)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 1144016570135068730) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092016033906830) (lf 9372081028500401651824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 13154877508) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5167521805) (lf 878304193193394216) (lf 5167521805) (lf 5167521805)) (node (lf 11216124835161333661712) (lf 864777994974527518) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2023575) (lf 936852085713534984) (lf 2023575) (lf 2023575)) (lf 2023543)) (node (node (lf 114910844690577) (lf 136352529055820) (lf 114910844690577) (lf 114910844690577)) (node (lf 9224227824150620029098) (lf 1008916279237279788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457348688) (lf 1062952875682791438) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3187075)) (node (node (lf 8191210140627843104910) (lf 7600923328666862616592) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 864793388137316410) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820840) (lf 846774597486788644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578930204834) (lf 139651399745662) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 132506252353743) (lf 116011094540324) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 130855037943876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43432789811215) (lf 13087752250) (lf 43432789811215) (lf 43432789811215)) (node (lf 1080969475564863632) (lf 9371900839435329765406) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9150593986187708924056) (lf 855771899526365196) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 1693419988130267224)) (node (node (lf 117108257235077) (lf 1135043456478969976) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564735) (lf 105565599039546) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 792723705108496420) (lf 1876131) (lf 1876131)) (lf 3457297)) (node (node (lf 1008911880453079184) (lf 9372062961325334003728) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 9150666026733141884986) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 7674638259462424887334) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490133))) (node (node (node (lf 92918464454791) (lf 107214867202106) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915728511147) (lf 1144037460855996512) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 15839518828) (lf 1728659) (lf 1728659)) (lf 132507057660081)) (node (node (lf 9346855575561) (lf 16912769148) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548437) (lf 900825489865179176) (lf 1548437) (lf 1548437)) (node (lf 2056403) (lf 846773496364531724) (lf 2056403) (lf 2056403)) (lf 17114816755)) (node (node (lf 10805780617) (lf 6346391609265000529936) (lf 10805780617) (lf 10805780617)) (node (lf 139650863194298) (lf 138551351017536) (lf 139650863194298) (lf 139650863194298)) (node (lf 7315693605) (lf 1071953479075741744) (lf 7315693605) (lf 7315693605)) (lf 3522847)) (node (node (lf 15369314469) (lf 1008898685709058088) (lf 15369314469) (lf 15369314469)) (node (lf 8560262142083443753096) (lf 1116998268757835840) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930637) (lf 8707664936990316838954) (lf 68727060930637) (lf 68727060930637)) (lf 3162467))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 92370185240710) (lf 837764098891923500) (lf 92370185240710) (lf 92370185240710)) (node (lf 1053955576127045770) (lf 9150512907644345892928) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016382146554406048989228) (lf 1098981674580869162) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 110510650499205) (lf 116561320018004) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460059277) (lf 1144052854018785404) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400632852) (lf 846753704886501384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1085498367650955440)) (node (node (lf 44533509398543) (lf 109964250529850) (lf 44533509398543) (lf 44533509398543)) (node (lf 12684927125) (lf 9298023796645367906344) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956932425629850) (lf 8707664920497642422284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072701)) (node (node (lf 253979) (lf 9297870661063897497616) (lf 253979) (lf 253979)) (node (lf 175926223028272) (lf 16913072252) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443580645) (lf 127555966599272) (lf 16443580645) (lf 16443580645)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 16644243576) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929465414) (lf 1008919579651211342) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 114361021104176) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403029131) (lf 89620801486878) (lf 10403029131) (lf 10403029131)) (node (lf 26941055115281) (lf 131951999451166) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777875) (lf 90169080578056) (lf 1777875) (lf 1777875)) (lf 16443662549)) (node (node (lf 114909770817679) (lf 1080971125838446656) (lf 114909770817679) (lf 114909770817679)) (node (lf 67623924949035) (lf 136350985551916) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 134149814779916) (lf 794719) (lf 794719)) (lf 14093884496544902529118)) (node (node (lf 10551960965571011592206) (lf 131951059927056) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1597507) (lf 139652204838996) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 91270471270436) (lf 15638257863) (lf 15638257863)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 11879653513) (lf 1008911879848591424) (lf 11879653513) (lf 11879653513)) (node (lf 62128917192783) (lf 14966423564) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341966) (lf 1062977068025610344) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 95117487743109) (lf 1008913530189774888) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030833321) (lf 9150449838557864919070) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967257) (lf 720654015100207116) (lf 8120967257) (lf 8120967257)) (lf 17114800375)) (node (node (lf 7674638256168252850312) (lf 1080980471888609364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953559227) (lf 1116987273641558060) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714764448) (lf 130851414065166) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211529)) (node (node (lf 123705863954585) (lf 9371810759746200797200) (lf 123705863954585) (lf 123705863954585)) (node (lf 954873085387358340) (lf 9371810782835944980538) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905372803301) (lf 1044938478649671716) (lf 136905372803301) (lf 136905372803301)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 89619861962768) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 139648178307148) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178546321) (lf 14161412144) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510795824) (lf 130857722298476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 87420906365063) (lf 1638595) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920815357025861650) (lf 102265856147496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 614427) (lf 6567779557548658819084) (lf 614427) (lf 614427)) (lf 1121531563521933528)) (node (node (lf 188423) (lf 774702708455473168) (lf 188423) (lf 188423)) (node (lf 8523358271) (lf 131953878499386) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1098968479770247204) (lf 1925315) (lf 1925315)) (lf 3277077)) (node (node (lf 352291) (lf 864778000074801182) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 109964048302144) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 855787294433984550) (lf 16040960235) (lf 16040960235)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 126455045701766) (lf 1008900884732313644) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928820162629) (lf 9150539929242110165056) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 134151828045866) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 110512261177481) (lf 131954482806896) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915728511117) (lf 94568603549726) (lf 103915728511117) (lf 103915728511117)) (node (lf 9002984002601856041108) (lf 6493893499862860808200) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880243)) (node (node (lf 44533509398537) (lf 1008913531397734458) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228276263) (lf 1080973873006903336) (lf 4228276263) (lf 4228276263)) (node (lf 8389402717) (lf 1062952875548573708) (lf 8389402717) (lf 8389402717)) (lf 1711436586065690716)) (node (node (lf 10671579275) (lf 8855193839290336739344) (lf 10671579275) (lf 10671579275)) (node (lf 21475369008) (lf 15033172044) (lf 21475369008) (lf 21475369008)) (node (lf 15906676933) (lf 13154648132) (lf 15906676933) (lf 15906676933)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 11879653543) (lf 109963646271546) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967695) (lf 1117024657037197388) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143666995278) (lf 12617924658) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624270987) (lf 1116982328389730334) (lf 13624270987) (lf 13624270987)) (node (lf 35737416572945) (lf 7084387480700872769566) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777815) (lf 8560036922513145774088) (lf 1777815) (lf 1777815)) (lf 16712114405)) (node (node (lf 114908697043081) (lf 131954818703472) (lf 114908697043081) (lf 114908697043081)) (node (lf 105016045559963) (lf 837764093791649836) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843423) (lf 846766899428884494) (lf 1843423) (lf 1843423)) (lf 115457101795695841518534718)) (node (node (lf 105014166282395) (lf 7084387473004291375120) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 139653010145376) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 8707628904894762926116) (lf 16040911015) (lf 16040911015)) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560081976655523119240) (lf 1144019868669952064) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750395921) (lf 122606687879206) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 1099008064067895404) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 94567664820362) (lf 837764099630121004) (lf 94567664820362) (lf 94567664820362)) (node (lf 106114751733905) (lf 927851485004939294) (lf 106114751733905) (lf 106114751733905)) (node (lf 14564368537) (lf 8707502790911056789516) (lf 14564368537) (lf 14564368537)) (lf 1144050661371822310)) (node (node (lf 1220629) (lf 1117015865977405536) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 9371900847131911159852) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 846770198366470164) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 106113677861009) (lf 1117002668415320080) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 1135009369000869946) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 8560226089090658467876) (lf 136905372803241) (lf 136905372803241)) (lf 3408207))) (node (node (node (lf 9740061023700435124228) (lf 1116999919636250640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 1008922874964869204) (lf 59926403964965) (lf 59926403964965)) (node (lf 1080987069898670224) (lf 116011228954686) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507192107217)) (node (node (lf 711647915559436422) (lf 15033720928) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1548467) (lf 116559507521576) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643)) (lf 8523833459)) (node (node (lf 10671546515) (lf 83572548010000) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705567) (lf 13423345728) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1044926383753330726) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 1400995) (lf 1080950782188978206) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 1080973874617516096) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 12617826342) (lf 16846282987) (lf 16846282987)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 12483493946) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 9298239982621621616704) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135039063399416036) (lf 936852088397889584) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7379454313395251101828) (lf 10603487262) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6936768500368374268044) (lf 9150359766565317345310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 974937) (lf 792721504474628104) (lf 974937) (lf 974937)) (lf 66528306159701)) (node (node (lf 79724190736521) (lf 1135014320964337722) (lf 79724190736521) (lf 79724190736521)) (node (lf 1384601) (lf 9298239969427482083368) (lf 1384601) (lf 1384601)) (node (lf 761941) (lf 104463000387596) (lf 761941) (lf 761941)) (lf 139104664527037)) (node (node (lf 837756402512576650) (lf 8855211853688846254096) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575601) (lf 116562057658446) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 15570567272) (lf 15369543845) (lf 15369543845)) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 15637749927) (lf 1080966175351767098) (lf 15637749927) (lf 15637749927)) (node (lf 8191291231262545068174) (lf 9298276019115222040654) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 12752224318) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140957195) (lf 1144021518340046878) (lf 1140957195) (lf 1140957195)) (node (lf 11215908654132547092496) (lf 8855274911780210950174) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023647) (lf 96766150443016) (lf 2023647) (lf 2023647)) (lf 16980549845)) (node (node (lf 97317584773257) (lf 123158389325900) (lf 97317584773257) (lf 97317584773257)) (node (lf 105015911211163) (lf 9150422824656682041388) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 96766553096206) (lf 1843297) (lf 1843297)) (lf 1148555359906676926)) (node (node (lf 105014032031887) (lf 9371783738148436525072) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412128261) (lf 138555109113976) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 8560081973902582349860) (lf 1908841) (lf 1908841)) (lf 3522881))) (node (node (node (lf 2617368583) (lf 1597475) (lf 2617368583) (lf 2617368583)) (node (lf 102815948431499) (lf 131954818351216) (lf 102815948431499) (lf 102815948431499)) (node (lf 123709085573321) (lf 1310803) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 130854635290686) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 17043571204107) (lf 107213927055404) (lf 17043571204107) (lf 17043571204107)) (node (lf 864788446778294416) (lf 7822347315643144585246) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711885001) (lf 81373255860236) (lf 16711885001) (lf 16711885001)) (lf 1693419988264583256)) (node (node (lf 10268876947) (lf 1117024662070427760) (lf 10268876947) (lf 10268876947)) (node (lf 139101174472877) (lf 9150666019036560490540) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 855787293226024980) (lf 1925349) (lf 1925349)) (lf 3293455)) (node (node (lf 864779649745617040) (lf 9150666003643397701648) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13490512007) (lf 8855392020763685584954) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579048063144) (lf 134151425392676) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375445))) (node (node (node (lf 1188972292932182022) (lf 107213659242536) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 59926672416781) (lf 1080987066072694880) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745107) (lf 1099000917376532542) (lf 1745107) (lf 1745107)) (lf 132507191877809)) (node (node (lf 927828394321764486) (lf 16644333688) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685041813) (lf 138549740404776) (lf 12685041813) (lf 12685041813)) (node (lf 2056415) (lf 6567806579146423091212) (lf 2056415) (lf 2056415)) (lf 16980599027)) (node (node (lf 10805780631) (lf 1116976280136253456) (lf 10805780631) (lf 10805780631)) (node (lf 140200686117023) (lf 123158187999296) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258149) (lf 103365905481776) (lf 7047258149) (lf 7047258149)) (lf 3408159)) (node (node (lf 10773348921001831055364) (lf 11275534376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560226109437932765320) (lf 927847081589702720) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 846773498377797674) (lf 15772246187) (lf 15772246187)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 13825671246) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 113263120072780) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413930598572) (lf 12617908272) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1006739467) (lf 864780749256523806) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 13423067166) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 974919) (lf 6125057697579801018376) (lf 974919) (lf 974919)) (lf 13724918087124272316500)) (node (node (lf 88520417992841) (lf 107215269232704) (lf 88520417992841) (lf 88520417992841)) (node (lf 16711491737) (lf 11543347244) (lf 16711491737) (lf 16711491737)) (node (lf 15101305045) (lf 114358605185036) (lf 15101305045) (lf 15101305045)) (lf 1139548160517701820)) (node (node (lf 156136825372692) (lf 105562780467216) (lf 156136825372692) (lf 156136825372692)) (node (lf 12953559201) (lf 123159530176596) (lf 12953559201) (lf 12953559201)) (node (lf 7047274535) (lf 6494001601647080685604) (lf 7047274535) (lf 7047274535)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289445) (lf 109964048924736) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 9372081032898448162936) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 1044949475376562256) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 42334217707533) (lf 878307491728326696) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124835161333628944) (lf 7600923336363444011038) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9076798002143725928598) (lf 12617580552) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523817079)) (node (node (lf 6493974569610265067656) (lf 138551552344140) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9224227824150620029082) (lf 1080973873275338796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457315920) (lf 12617629710) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 8265006115321614434320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 7600923351756606799930) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960349040680) (lf 8707664933691781955620) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (node (lf 1053936882281627786) (lf 123155503644748) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085573265) (lf 1004407181514620964) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 127557308317776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961376916589078724614) (lf 12885426211) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1080969475564830864) (lf 9150666011339979096094) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 761931) (lf 1062937482385784844) (lf 761931) (lf 761931)) (lf 16712130793)) (node (node (lf 14295441557) (lf 1135043458626453624) (lf 14295441557) (lf 14295441557)) (node (lf 4362592315) (lf 13423296570) (lf 4362592315) (lf 4362592315)) (node (lf 1925351) (lf 103365100175396) (lf 1925351) (lf 1925351)) (lf 3490065)) (node (node (lf 8265006124671624741008) (lf 9372080975723843518480) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 114912455614661) (lf 9372026955618059157562) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052578913616040) (lf 8560081975002093977638) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359063))) (node (node (node (lf 110510650499207) (lf 105564056256576) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292621) (lf 1135039057694261360) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 16376389748) (lf 1744981) (lf 1744981)) (lf 132506789224625)) (node (node (lf 26939175854093) (lf 16913031292) (lf 26939175854093) (lf 26939175854093)) (node (lf 2007229) (lf 864783492532666408) (lf 2007229) (lf 2007229)) (node (lf 1728667) (lf 7674638245168773726220) (lf 1728667) (lf 1728667)) (lf 17114816747)) (node (node (lf 14563942553) (lf 86871082516496) (lf 14563942553) (lf 14563942553)) (node (lf 1144019871287689374) (lf 139650862661696) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7852564549) (lf 11812470832) (lf 7852564549) (lf 7852564549)) (lf 3178789)) (node (node (lf 11611185285) (lf 1116985076766146600) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1135012667535753280) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 882808892466692138) (lf 68727060930605) (lf 68727060930605)) (lf 3195235))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455112851618) (lf 109962706747436) (lf 126455112851618) (lf 126455112851618)) (node (lf 44535388921869) (lf 9298086860234290741312) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091627) (lf 12617859114) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 110511187370117) (lf 123158389784672) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 92369580261406) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 7231754255613330292744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1085497268139327664)) (node (node (lf 26939175837705) (lf 102265520750650) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443220133) (lf 9371810772940340330536) (lf 16443220133) (lf 16443220133)) (node (lf 1810525) (lf 882808890453426188) (lf 1810525) (lf 1810525)) (lf 14020088513050675347548)) (node (node (lf 483355) (lf 92368640737296) (lf 483355) (lf 483355)) (node (lf 21475369022) (lf 17047289982) (lf 21475369022) (lf 21475369022)) (node (lf 15638241477) (lf 134153036365940) (lf 15638241477) (lf 15638241477)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3277173) (lf 872488965) (lf 872488965)) (node (lf 11342766245) (lf 16912679036) (lf 11342766245) (lf 11342766245)) (node (lf 100948774286038799349235726) (lf 1080977173689270350) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324303) (lf 127555160834096) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11476770955) (lf 107212987531294) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605713) (lf 136350046027806) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827033) (lf 6494001586253917896712) (lf 1827033) (lf 1827033)) (lf 139104933028069)) (node (node (lf 114910844559503) (lf 1135012670153392192) (lf 114910844559503) (lf 114910844559503)) (node (lf 11585104751532957909018) (lf 138550008840236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778319) (lf 792721504877281294) (lf 778319) (lf 778319)) (lf 14093884496544902398014)) (node (node (lf 10551960982613777399830) (lf 136349106503696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 131956428636256) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 6494019616045590200356) (lf 15638257831) (lf 15638257831)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 15637815465) (lf 1080969473886650432) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412305) (lf 1004407180440879124) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712696983758) (lf 1071984267280367720) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 774698310208405636) (lf 1080956277062393896) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766673) (lf 9298023791147809767454) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 6493893502061884063756) (lf 15101272277) (lf 15101272277)) (lf 16712130791)) (node (node (lf 7674638256168252833928) (lf 1117009268907638868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115557187757) (lf 8855364991469339918380) (lf 106115557187757) (lf 106115557187757)) (node (lf 1013431976714698912) (lf 738678309751390228) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227913)) (node (node (lf 106113677910161) (lf 109960827076624) (lf 106113677910161) (lf 106113677910161)) (node (lf 1026930679425286276) (lf 1080973874214862906) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 1062952877159186468) (lf 132506789388489) (lf 132506789388489)) (lf 3457357))) (node (node (node (lf 13356032135) (lf 107212048007184) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 1080977170468044878) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 14966718512) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488242360368) (lf 134156257230956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113810124972175) (lf 1597516) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824083) (lf 105564391079976) (lf 12550824083) (lf 12550824083)) (node (lf 1007643) (lf 846766899294666764) (lf 1007643) (lf 1007643)) (lf 2056315)) (node (node (lf 10268893331) (lf 10201726992) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 136351925076026) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 11007164452) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 417827) (lf 109961767223326) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 927851487286640704) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 882808892198256678) (lf 16846266603) (lf 16846266603)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1080958478770372652) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 9298113881832055013440) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 8707664940288851722288) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110512261243017) (lf 136352529318008) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812916909) (lf 7084324430306089467934) (lf 130304812916909) (lf 130304812916909)) (node (lf 9003002017000365523092) (lf 78074452492296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138)) (node (node (lf 10035389073414974177288) (lf 1080966176089964602) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1581225) (lf 1080956277062467624) (lf 1581225) (lf 1581225)) (node (lf 794717) (lf 1071960074803331084) (lf 794717) (lf 794717)) (lf 14020088513050675347548)) (node (node (lf 12550660251) (lf 9371702673355143708688) (lf 12550660251) (lf 12550660251)) (node (lf 12953575613) (lf 16643981388) (lf 12953575613) (lf 12953575613)) (node (lf 15906676901) (lf 1044949473497514064) (lf 15906676901) (lf 15906676901)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 102264782553146) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405532717199) (lf 1135043453861691468) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 882809993186279486) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476885643) (lf 1116999920575774750) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446953) (lf 900822190659158046) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728711) (lf 91268592222216) (lf 1728711) (lf 1728711)) (lf 16712114389)) (node (node (lf 97317584773261) (lf 138551888470140) (lf 97317584773261) (lf 97317584773261)) (node (lf 103916399583387) (lf 7822257251347178405932) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 846767998940528654) (lf 1827023) (lf 1827023)) (lf 140204310388927)) (node (node (lf 88521357582479) (lf 900822189719633936) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663171) (lf 136355548954736) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 6567833613938326896676) (lf 16577781927) (lf 16577781927)) (lf 3440961))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 13423018060) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 12617777235) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 15839232108) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 94567463469188) (lf 878304193461829676) (lf 94567463469188) (lf 94567463469188)) (node (lf 132504104607913) (lf 1117002669354844190) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101272265) (lf 9002650696090946486284) (lf 15101272265) (lf 15101272265)) (lf 2039929)) (node (node (lf 5704425491) (lf 1135030264486920288) (lf 5704425491) (lf 5704425491)) (node (lf 139100906021037) (lf 8855446056262632734764) (lf 139100906021037) (lf 139100906021037)) (node (lf 876647) (lf 93468420816916) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 123705863905425) (lf 1135017066924834832) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302181895) (lf 1144016568389828666) (lf 5302181895) (lf 5302181895)) (node (lf 132506789159081) (lf 114360215797796) (lf 132506789159081) (lf 132506789159081)) (lf 3457359))) (node (node (node (lf 1188959098322862084) (lf 1135014318145765392) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926403964941) (lf 1080980469002928212) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069898621072) (lf 1540179) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 132507192107185)) (node (node (lf 7600770206283894702214) (lf 15033983072) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466533) (lf 123156577386536) (lf 1466533) (lf 1466533)) (node (lf 1810635) (lf 846767998806310924) (lf 1810635) (lf 1810635)) (lf 8523833451)) (node (node (lf 10671546503) (lf 927825095786348560) (lf 10671546503) (lf 10671546503)) (node (lf 8523341855) (lf 12885524544) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 11141382182) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 1466531) (lf 1116979579208007710) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 1117002671636545600) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 8560226090190170095654) (lf 16040943819) (lf 16040943819)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 12886147136) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344237589254090412032012) (lf 9372026958916594040896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167084) (lf 1044938479454978096) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7379454317793297612932) (lf 10603749406) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709976289488486564) (lf 9371720695450234617886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 729111) (lf 103364831543304) (lf 729111) (lf 729111)) (lf 68727597867109)) (node (node (lf 88520417992845) (lf 1144021520219095098) (lf 88520417992845) (lf 88520417992845)) (node (lf 2039977) (lf 102266124582956) (lf 2039977) (lf 2039977)) (node (lf 8389369933) (lf 107761535320076) (lf 8389369933) (lf 8389369933)) (lf 1139548161054703836)) (node (node (lf 6241296397) (lf 9150359758868735950864) (lf 6241296397) (lf 6241296397)) (node (lf 12953575585) (lf 123159127523406) (lf 12953575585) (lf 12953575585)) (node (lf 9003074085041038983332) (lf 15839002732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 1116994972370796602) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297806) (lf 9371954912317672259668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 1044942878306795588) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1140957189) (lf 11275624488) (lf 1140957189) (lf 1140957189)) (node (lf 11216124835161333661736) (lf 9150422816960100646942) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 2023623) (lf 8560090965708674318344) (lf 2023623) (lf 2023623)) (lf 16443547861)) (node (node (lf 114909770817673) (lf 131954482479180) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001528610987) (lf 9371783753541599313964) (lf 138001528610987) (lf 138001528610987)) (node (lf 12986944728738600517712) (lf 855787292823371790) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148553160883421374)) (node (node (lf 8191075032088930599054) (lf 900825488254566416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940561512599404548) (lf 139654620758136) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642343) (lf 8707655926492527198244) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 107212585435152) (lf 9597689991) (lf 9597689991)) (node (lf 129205167038635) (lf 136352864862328) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178595529) (lf 1310815) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695761) (lf 114362363281476) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43431850270731) (lf 1008913530458210348) (lf 43431850270731) (lf 43431850270731)) (node (lf 1080969475564863656) (lf 9150512888952648220702) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14564270233) (lf 792721504743063564) (lf 14564270233) (lf 14564270233)) (lf 13872496543863466164312)) (node (node (lf 14295408787) (lf 1135039060579942512) (lf 14295408787) (lf 14295408787)) (node (lf 16980091053) (lf 9372026947921477763116) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 1062952876085444628) (lf 1990885) (lf 1990885)) (lf 3326223)) (node (node (lf 1008894837821472912) (lf 9372026932528314974224) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503843527) (lf 9371900854828492554298) (lf 15503843527) (lf 15503843527)) (node (lf 8855486620552901755048) (lf 846770199574429734) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391829))) (node (node (node (lf 1188972292932182020) (lf 1335448) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 59926403915789) (lf 1117015863091724384) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 14966833214) (lf 1728707) (lf 1728707)) (lf 132507057856721)) (node (node (lf 927828394254614662) (lf 16643981379) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443220147) (lf 139649252048936) (lf 16443220147) (lf 16443220147)) (node (lf 1826971) (lf 846770197829599244) (lf 1826971) (lf 1826971)) (lf 16980599019)) (node (node (lf 10268893321) (lf 1134990678645768208) (lf 10268893321) (lf 10268893321)) (node (lf 140200551866527) (lf 131954281152576) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852630117) (lf 936845490254381104) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 10773348923200854310916) (lf 837761899868667944) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262138234951729288) (lf 1008911876090331200) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 8707655929791062081578) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 14228324436) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114897932) (lf 123158724870220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399366828) (lf 104465416306736) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 2885787659) (lf 878307491057238046) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 10603823134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 581655) (lf 6493992579054663139336) (lf 581655) (lf 581655)) (lf 139104933028083)) (node (node (lf 97316511015049) (lf 954868685058244672) (lf 97316511015049) (lf 97316511015049)) (node (lf 136352328122520) (lf 113261241024556) (lf 136352328122520) (lf 136352328122520)) (node (lf 16980386013) (lf 127552744914956) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 156136825372684) (lf 9664299024) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115557105825) (lf 131955623329876) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449927719) (lf 846768000416923684) (lf 7449927719) (lf 7449927719)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 105563317436480) (lf 11342749833) (lf 11342749833)) (node (lf 53331750412365) (lf 14966390792) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 1062963873886077008) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5167751181) (lf 109962438402088) (lf 5167751181) (lf 5167751181)) (node (lf 91882494649641645356941328) (lf 7822284265248361283614) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1777753) (lf 107761266884616) (lf 1777753) (lf 1777753)) (lf 991351)) (node (node (lf 7674566190327676371080) (lf 139648916504652) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9224227824150619963546) (lf 1117002670294368300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622460577) (lf 9002866869972572291086) (lf 123709622460577) (lf 123709622460577)) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 8855301925681393827856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 7822284280641524072506) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803303) (lf 97867541135396) (lf 136905372803303) (lf 136905372803303)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 878304191582781456) (lf 10134610055) (lf 10134610055)) (node (lf 8633913990596238000266) (lf 131951596798028) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595473) (lf 14966620196) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992464) (lf 129756331606096) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961593089371192508422) (lf 12886237248) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8855301943827363070096) (lf 9372026940224896368670) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1007709) (lf 10738565132) (lf 1007709) (lf 1007709)) (lf 16712114409)) (node (node (lf 14295408773) (lf 1144052856904466556) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 12482871354) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990887) (lf 882795697656070180) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 1008911880453030032) (lf 756691609017712670) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128106595147973) (lf 9298276008120105762874) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 96768163708966) (lf 7449976939) (lf 7449976939)) (lf 3408215))) (node (node (node (lf 110511187370119) (lf 107215269855296) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577771) (lf 1144046256949018736) (lf 130304007577771) (lf 130304007577771)) (node (lf 64327403610133) (lf 5239505895649074839560) (lf 64327403610133) (lf 64327403610133)) (lf 1085498367919587536)) (node (node (lf 44531361898509) (lf 17047249022) (lf 44531361898509) (lf 44531361898509)) (node (lf 1351829) (lf 7822284270745919422504) (lf 1351829) (lf 1351829)) (node (lf 2056395) (lf 8707655913298387664908) (lf 2056395) (lf 2056395)) (lf 17114816699)) (node (node (lf 14563877001) (lf 6862900443329807499280) (lf 14563877001) (lf 14563877001)) (node (lf 139650863194270) (lf 13826064462) (lf 139650863194270) (lf 139650863194270)) (node (lf 7852564517) (lf 11946688562) (lf 7852564517) (lf 7852564517)) (lf 3195173)) (node (node (lf 15369347237) (lf 1134999475275661352) (lf 15369347237) (lf 15369347237)) (node (lf 5302231115) (lf 1144019866924712000) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 936852087995236394) (lf 62129722466349) (lf 62129722466349)) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p28078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f467dc86d49e9314a47a44fcf82be055c0124fcd8a421c7a7e5c0bb03353e86292850d0dd23e827e4c769033d3f1e41f882c9f8b1dbc3fb88429d0f3a1c0d34fa98a623ea27e1c4f109e60cf27e0c6bd06c23d227dfc779034d3ef621680f29f0b3e141c44fbb8a5a3e7a7dcc7d7105901e6040807900493cbe29284c50a1a3cba3d3c83f0f4d3ede7a8882a8fbb21243ee84a29f6b1b24365856a9f673d5c1c54fb189ce3d327d7c52d08c2133c2a047b58f6e1ed27d6c84f0f9f207c3e74fab9cd613940cf4fa98de61cca776c6b51dd93e9e05d8cde9f1b14ac1b78f8c9f4b131428785389f47149435f86f106d63e863938f530a713e7e23385469f3b0d741c34f9b8a660ddc73b448b82ba122a78dcf1b07113e6622f84389f2f1ba47a64f8786923e1a78bcf17108d3e562998f949f1b1ba47c68e6c9f2b0dc473b4f938a42122a7c8c849108e3d3a7b1c7ab0f6621243fb87730fea3d8c0d34ef188ea3bc23bdc7b70ef53e3e36386c30ad53e367428f4c9e3b3c740d34f8b8dd23d1a7c4c6f11e8d3e1e37c871a9e8f0d947a38f4e9f0b3c6c4234f838f560e127c0c3591b113dfe31b84329efb14c41ba81b90a061cca7afcf5f0ee53dee37e86fb0ad53d5623c86fb0d1d1de63bc8f5507113de629886ff06ee1ce27bbc0e708693dd623a848a9ee702cc0cf448788ea121a7b8c7f70fe93c162f2866b1e093dbe7ac85389edb061c0ce4f6b82de026e1ea84bc81330264004809a9ed3147c38d4f2d8b8a3cb2772c5a10b063b927b3c0cd0176344a7b1c4970a711a9e35086ad0ad51a7e36285310d3e1a9c3798f629ecb1bac3854f638e623d8631786330ad53ce62948f389ebf21243f64f398a721fb44248773108e3ce27a5c52d1e953d760c680e1036d3d6e7378f59870e3d5e3fa8f558fee1eca7a9c7ed1ea321244234f4f8a521b041b287269e9b14a4360836f0e4d3d2e265851d0a893d263938f47908e21243d583869e6714b47994f4587a20fe27a1ce930e153d0641f883c9e7f14ac1af8189034d337605d85fb19b93cf629486e91e321c9c79dc83d107e212a79cc1a709421c9a79bc6ff0d8a3cd629883730e653cce2688f229e6316843984f2f8e1614e4749ce9310793cb636285310b7e15ac37e862f0e613cae273870a9e531a7c353856a9e4f1fdc3bc4f25907e1daa791c51f0a893c863fa87f710693c7e1b18e7b1e3b0e1c3b98f1b90921eaa78cc6e90e153c5e42487689e2b05a473b461f8a5a187a0f9c03703e53c4e2018e8a9e23029c75a478780e21e1c41b87428b6316c42d784bc9e1f17c431f420b83d616c41054f0d814e031a785c7a10ef93c262c185d49e0f16142ea4f058b061862781c119018d3c062f580a7050e097a75ecebd0efd1c5638a858b0c393bfe057850481a3162c38d40cd819a002c0684ebf8b5a17c475f820c9dfb17ac12d4efb86be2a3277cc5e31de53bde2d382311da13a9625484ab1d493bd62d0863e9de702841284ef18a3a122a777c0ab04b93bb6290871a99d333a406747bf8fd61efa301c64b0c053bae1ea802487730e9c24083b89dd31dfc75e82b69dcf132425e4ee58cd6175a105c0670415201e41488069dc7064c0c880248e9f20e43a74ee18f2a1cf47584edf81fa0ad276ec19106793b6e3c388370f320ad276ccec905792036264848a8f4320dc3d046038bbe166c3018551101a20dc3fd47198e3213c439043cb87560f2a76bc5a10bad3b562d085d4904f1ef440b88269da73af4407473b8bc2079439d4ed180c2082275ec8390f35204e102820700261574130473b813e104c302880d0e763af23a0c74110251e2e41b87868e7b1cf43c548018aa21d044004ecf8c2a3b362f385e90a093b2e15b8ec98f0e20dc3cc4ec78f121e4e41c87929d8308940f48ec70402154c2aa8ec09d8f002400582090aba0972762c5eb04b91d363c8874c9d870eac0258595078d1e4641b87909d83082475fc01304b91eee41487ba9d7b1e441284ebb83d2012c2ca8200902320443c0c8290f013ae62bd803303ed3ade2fa80b104bd3ad62f8825c9d671e4441b880c8c3f147426385428c37186c2aa861e9d63079402a8202939721243b940f58b1a1c5a079c0f3002603d24e4ceb1138e272c22089c89d633ac46108443184d3ac6227844918393abe029859d04053ab62b586350c313aae35e86d91d530e2c753c82f10621eba752c52d0a7e1cc427f84328bbb14b426784630a85176e2ee85530bb53a8e1598a22994708641088ca29d4314b426885449d1b14bc7464e9f814e09f40634e9d87ca0f7c25e4e9b8be21902381c7030e0215aa1fdc18d00490fd61fd84a907e917b62f785ed0a093a663f787d7907e1f5a74bc50f033614dc74ac76b1d2720fc3f74e9187fe105a747c4cf0a5a115474584ef0a812d765ae8377170d3a361e884389d170f44296845508693a2637f87348c8b17c413046438c8a15743214e878e4e3a163bc87f710a13a0e0c3832686770cbc057825e86730cec28183389d0316142e94e7f8566113c73ec0bb022139ee29581851ce539e630586130ad539de0c781b89ceb023c1fb4e7386c639b2738c6510c9a3912737c5250982142429c4e6d82c6069a735c50b089a105a674c0a501521412650c1e103e5321e650802f0052321a650cce9004e3282734c0410191) (q (ReplayFast.packedGroup 6 0x2d0e7db86d4968300e40484b3d8abe175259dc6cb1e612cde3038fb49667168c2ec47218c1a1acc3904b2f8a663d72595c51b1ed92a5e0c28f8c952b210c3e4c7f70f912a3e2c485d6941f3ee436b40e181c203940124a0b87ea0fcc2c285a50ba925ee0b48f9a8a73149429c48d388ca022c0c084b907f1234635f86d4903b1bac79747f5907a1c2a3b9c52d038a3c523b5c82d0da1122e3b587f50916134426a8b3a8917234424586f30fea3f9436285310e6218841ad877316322b8c50782af07061ec440f881d11a6147c2a0843d0cc71aac37287170b6a17e433148d38ee61dac506483585f61c6a3fac773063d1dae3b9848b0de6234458c8a8f15c620d47f2835b0ed612fc26a850f0a4a2cf415783831eae14e23b5c6f3106a3f941ad850f140a3f8c1c187ad0f6620fc3fb876b0fea3db40a68f931cde282a41ac835055e211c508477391a22c645718773097e136426988d316a22d3c2dc82af071a1ebc418882f2035234e57185250a1e20d41578fdd0a7120d65aa8fe3108d1dce18c8b1911a6061c54788d1091620d42988ae3152a0abc590851f1e4607144bd835f07061eac42487731e7e125c59285b920192a5658c88d3151e234424588350a622b8c5aa8b4f0a3e3c8c0e281cf0a8225ec7fd82df132a10f41af9007070611543d88b43168e207c05d80db0eb60442469ca8f1632234424588350a622b8c5998b31055e3c8c0e782df13263ffc596483595c6143c29288351fc6211c7f0838d132e1eac3d687b3109220fc3fb87730ed61fd47b68539029a2cfc24b90311e7e2a52423c5251fbd20d62928b3516663e941578fdc8917280c41a848b09a6135c59d448b86322c642458187106a23445718b41108e2d645ab8b53055e16e481281c5152e0d7c78e84972019211e29486f106c23f044698b550a5a147c157838d1e921eac25088491e3a211c54a8729038a18942a184551691234e2948b51169e1af41578f850e4d122e4688b19151e2b8c59a8b33166e0abc2dc848b165e130c1b28eaa906b234458c8a8f15c6234c26c84cd09ae2cac5a5883516b12d2e29286f106c23dbc24a84c10e4e2d2c42382af1e35281e37b86f50ad5234e2878b190a6a23445478ae3106a40ac58b902916ae0abc1c687ad0f6620fc3fb876b0fea3db4737814d169920d629284c51f4a1fd43fb87b3106a234c814838d055e2d5a469cb33166e16e435e86d891a33bec46884d91405234677d8a070d8a23442e588d291a33bec50386c511a2234e35586e491a33bec50386f30d8a14c439885c50cd61aac38c871705da13b434788d311a23d82503cb19151e281c8198b1720522ca25a6cf931699281e50383191df51ede80583828ee31edc3b84b4196823f0459f4efb9df60c7a7cfc51f1f3d3bee58c8a8f163640bc77d9033a05a2c8277dcb250a4a3e943fa87f70f662c5c77d8386a05f3fd45908a8f163240bc592503182d207040458180a05f14947d287f50fee1ecc7ce8b16a05b147c7d7502b96a22cd45ac90298de20d847b784951e913f0629486f11f81409e36c882b109214a44238726a04b14b47914f6f8a1e14941b08f6e8f4720a43d150238d7a408679086d8a03f1bc4294836b0d821c9a80ec50f0de23ce60c3836d1e72125c24a8e869f3f14b40e48f9e9eef14cc1e884591eed406e35f86d8a03313342454f998a6618dc0738731096e3e6280bc0bb033d405605d844d1a39404e0c28fbea02314b42a28541201f119c0ea4ffd8a3e3ff27dfc52b1f7d4036295838b0f561ebc42488310ee620bc0d384a10db1402e79287aca00f2b8c7fd85db200e2cf2804c17b1965401e2dc8e26a00b16e459e4fcb8a323f2a801c1cf0bb940062658f929ff30abc1c54a8f951e1cfe78f8b18800f001c3f5873e89171ad42454eb583da3ad20cec14d033939b6295836f1cd93dfe1e88f7e963f135c0458147028a028c067804500820fcc548c4b903012a3e58f8ff915191f6e3fb87da92f72a3c2968ae309a615140e7897b055a2a4416f8a931fff033405d8d0095233ebc548475f8f6e1d7a7fcc51f1ffa3fe23e5c8490f953ff637c834d0d561c6a7fdc2af055a26527fccff5063d3fde01c80c69feb147c7f9c52d038a134c2a24ec583da3b127f8c6e51eaa3cb258fc34d163d3fbe27384df03393e4e23a8f929fdb111c287852507fe3fac3ac875b1092207c3e587f3084e124c29b4feb8176110c0884fe986ca0e1a7edc5251fb53f9e40f881c8b7f1b1c2df86e487b712f437285cb07b52c7e58f8fe715193f5e2928fd69fcf1be41bb818f067a0cfc50181ef0a62063c1bb8169037e02ac12e85f11d113f9629886c50e65203623a85210d6a203258fcb2916322c7c5464f938d523e4a7f1c2af16453f86156838d0f661fdc3fa853b089a2d1258fcb1f140614cc78a81c115c60b541b28991055a384258fcb21031e2c7a245c4750a42122a58fca030a1e0d6c5718fe31fca06cc29489910d820ab41c587ab0f663f8442487f7163e211c3fa872b0a76188421e8e8d16353f9616a8ae313220ab46ba4fe382d214cc0e081b701ce143c58f83871fc314a43d987f70fea14ec21f8b1c9fbf3e947eec7f50fee1ecc1c64fdb9eb23e927ecc4571d193f5e7d98fa49e3b14ac78e4fc788ea122a41ecfc710793f567a087ac9fa70db4743c5291d0d) (ReplayFast.packedGroup 6 0x1e6a693c1870a36067a645ccc51916041c69350d587a2115c1fc50d388a214ea854d0a907e1434639987350d922cdc7b090cf8d661c62866c5e10aee3ace3028eb304a1432e3c88250a1931ba41b68f311e761c9a863cf25033d43167af90a2907f113405d883ea1871a6436a50c189aa172c1f850bf9e623d043ba50bd8fc61da285dcf410e15426e84d8768a17302ac01250b78b061c6285ac7f121671ff446850b18cf61502857c4ef0a8142b6053825ca1573ec43f64b4180b62d02854c03f0795429e1d78504a14b3dc473750a38a1214da850c6370865427e742872aa13b16d4333509b9396415a84cc4bb037d425e1b481890fda272c78a50958bea02c412e50938d7a1b52848c55504b9423e2f2856aa11b1bfc19e505581b64154214508b81b6043a710c201001208226a9c7c10f0918ee71084811aa518e631d86390ad542262c683c68daf1afc36b507d8e621ccc310835b20fa10aa843c18d01d206da736c1851cd942163e58426a10706140d34f1b82c63c6a3ecc5111d221f6424150818f922142507ca0f090541fe37587e2a0fb1f443bd81a8a0f71da44e587cb20b341640d250799fd6193c20d50778b220f0a83acf710a7141ce37f8738a0e312dc1fc506f87a210ca836c4e3083541ae4218f710a752cde3068b36a0d30ffc3f15067895612ec0c043c5808a0f121e4c59107914196030820ca0c71be41a6871ea0c3045c21a505f8de6417636287309b1f1b047d145958b2a0f2a6b5cd8f1ad608546b0505b8f9e1fca82cc49f084d415e1b481891e29415627281a4a0a7179430c50519e4a066a81cc0bb2071413e1d88416a09b168432044859fa21212825c045078d412605180caa08f12ec0dc504588ae4032821c41b20831f1c3b6503f86ee40f637f873281371f3c3bb405f80be026a81dc6e90e4940e628c8f250f8a066c2728416a06f138c3924fb193963d447d88e6c9d2f131c74b5035880218c4219503390963d0479850318bbe15bc2de86050ffe20123efc6e90d7a1c923ebc47107f20fd41e683b10fbe1f5c241502f831e06fa815c5851d02157c35c4fe381563ad27a6c36f1fc63d32814c6f10bdb1af4393442f8bda10bc202500d87a210d27d0c6bd1f411f9e2dd87e71009401e01f83c49fff162c30b4ffb8146033a7f2c4d10a913f8e4288f2703553f8626885408e0f1ba43834e998a121a647378e9909053f7e2878539030a1fb44e581a4969b02345a64fd39ea614e25a6c4d50ba22d323ecc7c70fb13ee63f785369edf3dbc39c4fa58d7a3e8e37487269f2706dc0c7837a9eff17ec3324f6f8c4210aa7b5c35b0e553d8e2c883c69d7b328475e82be9ebb13942134f5782da052a7aac5ad04191fa63798734800f001c3f44f3f8b0e0f1a798c51b1ec93c8e37987309dfb0ffc2124ef3890e3dd40af83c69d7f01241e34eb98ba20fd2757c03b007e122202ec05d09793ab60a6848c9d2f14742a04ca38f961f0a469c5e51d5921262928f62907f149474b483989ae234a41bc4c51f451cee137873a9063115c7bf482f85463fea0f9c58103e520a628d8f18903f14947d248198a663daa409c1ed1025205e0f68efc902b078c779480f83da3afa405c21719451fde10d8eae8a7b078475c41a98a5606a21dbc5250a790b960f382e48407078c101425183ca0942129c1e504a50e9e1d383b687770e9c1dd41f783c207da213c527084d12162388484890711c4241453b8a4a14ea393c5290e4d069629581a4835714ac0d547298a521ca2392c5290e491cb6294872c8857149c21544258a4e1092214c527085107d60f081f483e307840f847e58fee1f923aec7f70eb91dbe3fb876e8ec720a43b1474790521d1a3f3c8390fcd1ee641c87b88eff20e43bf47ff9072203a3e3c81f0f8d1d6e40f875a894720c425147fd906220ba3f0c83f0fc11f1641f87c48fc721243f147a590921e923d4c7a910311fae3d4880a8fa71ea43e947c18f521f023aac7eb0ea91d263f587488ecb205c3b24551906e15423fdc83710291d4641b87508aa31fec2a847e98ffe15423f3c7fd0aa113a63f484e88fcb1f9c27447e38fc613a23f0c7e509d1128e3f084a28fbf1f7c2514f1b8de206247e94f1582c6069e29581a68a6f149429b4f1182d206e2395c5290e5539ce2958e72967714c459d4f0189ae40c277dc5331e293be62988f229def079477c4eef83da3bba768c1eb1da13b060f68f109d1316b474d468f8a623a22322c1ed0c890f0e1d583c287930eac1e4447b88f21a3a19dc1ed0675052e23d814a840307a4100420d83d6083212cc1ed04b1151e29685468a8b14b42a245438a5a150a2a0c52d0a8108260f58208840f07ac103420583d60812247c475091d122623a8488891b11d42464405875e10121e2c3ab07890f1e1d583c6886b14bc21a45498a5a1522130c1ed04c1096e0f6825a84bf07b412f425d83da097221bc52f086d10ce2978432887314bc21c443b8a5e10ea39cc5310e711cc629887308e6b14c439a42eb83de0baa0dec533037906de29981b69cef14cc73b41b98a6606e20ddc53303751cce29887328e6f14c439b4eb78de63f925acc6c91ea92d5e0f68f0096ab07ac77b4b5383da3ada5a8c2791d8106fe29981be969f112c2fd8e5e969b0f4422c83f89697186c2fd8d96969313545a3c5cb0dc9))) (q (q (ReplayFast.packedGroup 6 0x243e4878af919ee09b46734af984de37ca487cd0d1b8e09ac70148bb858e073450147d9921e3ea231cc58f0e310c8e7d4830f22ce0c8c1a986f30e6a0b8445d86390bca360a191c2e106a60ce419188db05c20d4c19c8eb70de61cd47d486cb0c720c3c8ae832322c63bb43ec9169166e0c444fb8af916cd2cb606682d921d92be65b285b91bd126c608c81330869264e1d190ed026241823ecc3530de61cd47d48639061e22ec2f28a0b0fb212c429886b30e26419430c866f1f710c8e37987350c7217948b188bb06a63ea419089931aaa38cc8a0832293270c8437987350c7217948b183531dda22ec1708fa90d961acc2c7830b061e0c4446682090646097c467c00b00360582466c009002a05823ecc8bb1c6118e68b186f306a63bb445d82e11f521b2439a8eb70e3a1c6428f8fc30d661f6406689b115f2264c71788cd119e2cb459886391ec211342368d1c95f30d4c45d86f30e3a3ea439a91630e320b847e186b31c662f1a4d8c8bb06a61bcc38e8eb71f521cd477691630e32147c1708fc30d661f647198af913622f1e487832295f322ec1a986f30e3a3adc7d487351dda458c38c851f05c23f0c35987d9019a33bc487c30f22cd1f6671986910d961b2425b84ab061e459c1918e311bd61f6431782d320ca0c04876913d019e00747b047d98baa1f642ff8af9179616e46f847d997922f54488890f17b62f6426180bf0c722f4421f87d9178e0ec41fb83f1027204dc1d143238646375a8b3c6cb040d458e1869162a2bb19ac784513d803e00440674e3383da17c48b7825e9c630c445014e2f932602ec5964d83a27a36726aac01700323ed2505c58f20ca0802489c58f040122ee1a98fa90d921b2c37988bb0e3a0c3c4898ded061a38d2191c3231bc9244e0f58209003239e245dc2e106a63ea436586c922d6282c45d8e7911870c0438c48bb94160c0450581f91f521b2c00c820903fe14840fe83cb06a60b847e1851f0a0e1aec75b871905160a0c3088f0905fe22ec718891311860c8c1868dd6918737947088d551c5e086424088c2922738cc1918e04917722ec488891319ea2432505c52105c20d4c37987351f52282c2f287130c2641948ae916694170d4c170916b0a3e3ea436484ab0de61cd475b87190d6645b400890651ec218e42f88297053a0b041638039008a11b45058d82a2db0d4c1708fc30de61cd48b68297053e17c40538260a2db0d4c38c86b305c245ac7e186f30e6a3ea416082c9058e45b414e85f10c8a45be00f8fb4a2db3ea43658eb706a637ec38c86b30a420f2c28f86c9096e12ac37987350192007c31c846d07e2360e4e483a11b0545ae290801d001e07a40f691690e260a5c14e82c7019145a60f48021001e459e185831102c145962268d6aa2c70d4c71a4e319c620c8c70051618ebe1fe28afc1c30371431626090c4a18f143c67a4fb984c633a48764f219a2609ac7034e0f83a240924d8c0bf017226c26fdd0b70ba937ce13b8daa8d63431c3ba40f58a421ac407a84869b7b3a540cf4b539e4a3ee219dcb530be20cec2824da99e421b626cec5f104b5341610d8d9c99eb13142dc90210a71339667a8ce504da09ac6824ce59b7a09bc6724cf59bf636a413b8cf49b5f37cc6d78e0f04ca36f26d7c26904da36ba6f9cdfb1be609cc6d4515d8042008c7da5065801e00447da41a18b5a41920ccc19909c206822d1c5a30d99456e8ad844d08a2297a8adc973089625b28acc4c50a71455e21484dd0a6d455639a87370d963dea8a9c5cf21a945462858536a29f01148a6c0a301913eae3f787c51e4a143c7d5514b814e03228a4c687085a1a021c7c38f1b11451e023804b091145162b085650c81450e2aa8640a283083436585ad0e71436e0b186bf098a0dbc86d90aba15614e289fce250262340289ec339067a064c12e50518eea02ec28c9050a277131c28e8544a273138c212508187fe189420d90810e4944de1ce8544a26b0aac66b513389e213cc19f509f86de427c736513188ca173c1fc512f88060092896c4c907f144ae1cb8d7ca25315742e940418082011424440e182da03821fdc58304990386070816d037a06ec0b783fa81073ed439b407b810601ec0125127814603c279ac6ff1e6944962de91238fd61e12890c1c706e20e8a88fc18f037543d604690f482db062c0b681b89aa7354c1d3511d88ca051a7abc18b1ead446e1b881baa2331b5441e8710a22f16f403891158e922022889c42d08d9444601c80c8a21f10fc886c3ff0851442e308871ca21311742a35107a08e15147bec4ab095a3df2882c4cf08c60fe2823c4f309e20dd482383750e653f4634c8fd0a207133c2318548a203184438c50ff8bf61bac38650fd899e11842a44fd19fa2120a87dc5630c3143e63f28842a1ef180438650f58b9e11941fa50f38c220a7a876d0ed21ea43cc6fa50f584ca09c467b50f384d633ea876cdb121da36aa878c26504e6380a877c26d1c3143b61338ce694db131453650eb8c220a5a7dbcfb70db143a626f8538a1cf1cac7a9853694db130c53645a58b4a168c25e50e58982294a85bc585216d438e0f2826503e52d0e3748b430e4d3c867908536a1c3002c12e50df88b6151a86ec2871d8942460539090a1b7138426f8e86a1b3095c2b5448589861a642898484a1af133c2a247938f26) (ReplayFast.packedGroup 6 0x15fe0218200896b048c07942e58d120b92017cc59070214b4299916718b20e046238c6722ca00ba0eec5a7040d00be622838103ba30fc0138c77005e2a2463981f585f20bec17682fd18be31246358c7d0d1205242bf82e51e1607d2017c38118ee45dc639838103ba30fc62284f709ea12d417c82ed05fa317c23d8343005e1e8413b8c7a83bb14b4299817b026a07723d0c5eb03da08841098c7918c2169c2c18a8a805f31140178c7718e60bec17682fd189231ac63e81490d1215fc0fb877d0f420d741724c47988a31641c08c7308fe14b429982f918be09c45718c4703b11d8e3b18794a31316241219187807a08028b6c23722d901b63c1874900d946163a487829adb157430c4c758ea2037a629c2671ad9313618a848a9897083c6258211043e31348b68c5298d30fb404a4c5d98ce311e62c8c5f02f6087461f473b8af21cea275c5e104a111fe299853118e60d441a5837d06ae098c17c82fb05da0bf48bb84eb094e3dd4298853318ba31d46238c690afe00cc344814903ee1df43d082e508fe3e248c1cf1f155511fe298852d0a662dcc5bd8b7516fa2a6c289847f215546062d68206a2ff0bbc19e517d80c208128bbd1750a6214cc8bb8b7ca2f72a6c5b880db133945e62ef8604a2ef0dbc1b28a9aa2eb14c4299917516d60d9c54c51758a6214cc1af8361155545ce02d8208a2e3016c102516f8f260aea8b6c05b22d7169c1044aeb8c4a2baa742ce850e5945a63c590049e371b0478d5167862a07628b2c5310a660dfa583c1d918b12a2e10480190ad52a26298853315162a241b68b06951714c4299835f06c22a2a79cc51b0dd63ce27dcc0531f71458e117805b0b5a08228a6c0a104a144f62f18250a147194c845c59b0b79418607c80c8a00b01547dcc59f04053c8629785310cd6190a764c5e31a0938ce02a8e2f8b3a080a715c0ab0c8937e626090a29be71d1c3ce4df18b7a37ae3f5878e9a0b028468282b49bd316b47684de389a615126f0c2651baf00a46504dbf8bd609fc7774811902218126ddc59b1b7535b604f8d6c9b7715d48928daf805e32826c1c3e31d8535b62f182b91a0b1e4c1284d0380aa1674672c2b91d92080a65bc54b0a9e1812654c7c10e95329e04f8250993f1bac1b4851b030a3c543ba8f250f4e3d040cf832904de1c3a64ec039022a4532613cc27184130762258c1c983f110460f4c1d888a3072613c43f184d2f462f286149793132c29086a9090d2cfe31a83d708652c2e221908a95f3022c41c81810b8e12e41e583f28c0715bc301484f80c245020adc84f10a21f3c7b88425092614da040c4cd0102056c0c048d78a1e3d6429c48cb99f636c413b8e18917f096c13080a7053d21d601f858707ce0f1a42cc5eb0b1e0a0c30c47d98b722c2a191c2810086033a063c6f30e6a0d4c19180c70fb2006445f871d0e32147c43a830f2282004400f82f306020c447e18645119619cc33a83a105920b4c0678ce511aa2b8c46b916510b1232e6d78297140521d67d48eb706a622fc06387d90de61c7428f85070d760c3c1888874917f0c4406387d90022159400f855906a61bcc39a88bf0c32033c501866f061e097410090ec917f22fc06387d90a3e141c7d486bb1d6e18441878875911e23bc4468cf510e922fe37983530e360bcc19183531c5922de29083ca818f031c1a9800f0ab61bcc77683ca818f07b40f481eb0ab60c8c1a98fa90d9612dc2558eb7018e22dc46582c7052a0e8c094813107e6174c1268af9132622fa465c8cb03da0d4c0f781e90646340c598c00f003a033a45bc1ed06a607bc19c856703d20084007801d06463ea425886f30e6a14c431b82d3080a0e8c0e681c7032a14142908161061645ac3898daf1405031e0f681e903de0c8c1a98fa90d961bcc39a8eb7116e031c8ae8dfb0ce636bc14b8e30818f07b41a981ef03d20c8c59880c71a06232a45bc30f116d2cc60f681e9001e00741a982c101920a52063c00f003a031a45bc353064607bc0f488b71b762be40f581ef042a378257cc1ef1c55282e2c685910e31264e4c989b1843e08641118c9c93272cc41108215194d1f66379835315f2155439a8fa90d921b2c3ec830f13620e8c25b84bb0d661c6c38c84ef09e6147c73c8b370c820c447188a0b13263b04596cb2d1c392cc66828c9e965b372c1388d129417075c59681bf01d209724d8c6cb0d920c0438c85e51cf2282a45dc63708d61a1a3ecc3531f521b2c3648af90fb239e486747d997921f6457c89b10de61cd47d486cb0aaa2cc425580f511760d4c32082cd15c642dc19186c9096e3adc35983110e361c64277858f0b1a360c59f8bd122663bbc21a813919512f465718bd105d600540068097195332646b682131ac52cfe5719005167d2f46571830b119a2f446df8cb7044208546544cb79bc6084c65b4bd18076025a5e4caf917922cc637983530e6a19bc86749b195f215541a98fa90d9612dc379873504c62cc459b858b0e3613bc5e889b10199340e6dd8df904d6340a6c1c4b70956360a5e8c3531662162c2aa858f17a22f6a6c1c45907e12f6e7908dca97b3370c1358d0897a31bcc1a9871b09de098c7d486cb096e1cd47778641086a2f1c5e4c30f05b12f1e09d8d8896630d4c86749b19362190257cc32306a63ea437987351f6a179438c82f31c59)) (q (ReplayFast.packedGroup 6 0x41061ff9041082d493e2629248a49b0ab41c6524b8a263d92584cc210b722c228dfc6eb237e1c2a3bcc2b301b61de2924c50d0a71491e3f1924588161c32921d06d21ed490628b870d09c6105291fcfc5033d48f62328686993735f464d821d1acd41ee06d83ff20f6067a91dcea312cd48e62338548a08702ec8219016a46f1ba47a4523586be0e1a919c2ad07152bee2dc8afa884f0ffc2135231898614442415153811e454a917c2b3174d3c361408f0ca45b0ab4577522b8cde1cc2914c58d0785489e1518384a44b1bcc911c3790e65446635f9118a1ef145c87b52218d661a8c2b5520f88b63a5a38fc3d108aa133c85483f10b22483c38f4a0f8986283a90fc80b15c53aa626784550a813a4675486d48beb17d420247e185660e3224dc4431d21126606d83ff0a2e14ac0c4835f0dd606a424c877509361f8290ec24f0651486e3109072a4332a5420e44278886109a90bc5530c813bc62638ef0a42b133c1e8845507e53bae1d68eeaa4270a9c5945211817a3482854c45507a2133c85491baa41f16342c183f0a41b1d3c3a2520b85662ec286fc44f017a17fc20d4ea58c6e116c86f8ea50a8112662958498a36f3d84398449987fe036c22191b7034a12643f08774a41309946e545d38b06174a903c3ff00ed472e28b91ca8f0f07d40298786a40b2e9c1578aeea4071a6438552018d961ce28ffc6f3221547f61278294a3f716c410451e38aa6478a8fcc5610d9b15a436691a8a3ef15642b085d2a18b15841d68565075e43128fac05701d94476045911c8b2b012c2ca51f387fe01dc4254dfb967637ea195c58b0805079e1f685da83cb07940f3832a9f6f1af47db85ec8acf156c2b386189f6f16e47db51f1840a081c03285b0a3df131c7788f63152510be1ea842ea1f7155c87d51ed8bd6097a8f5c1e903da0a5220fc5ff1b2d106620c84dd083d47a62dc8668a31b46344204f3f87c23cfa8f3c27f226547962f58614a3c7157430a51e181b6109a8efc0570121158e2aa85630d7147762c982890afd129e2538504a3b7162c2c6848ea0ff14ac83f51d982b61caa8a8c43f22a1475e12a833ea3ab17e414d51d3872e36228e8c6f30e3922fe14b86f7117d473e2c883f0a39b0dcc3474f9790763d447cb51cb8dd643da304c6090ad522ee2c388bb0d011c1e34c86010e0d472630080bd083541f606d907ca38f0f4407151c5886e10ec1e8846ea387180438451c1907a1b4a8dfcfd5071146f6004800b01d946ee26784551e8946e641782a715c546de1ff80db034a026c21351b5855e0aa457151b38e1a41b626f906ca36317ec38451af86c23e148c851ad86be1de28d5c6690f931f2441051a9875a11dc25e46658bfe1992709c0c3018a00920a5c2e70295059e2aa855d0bb1052e0b3814a9aa3384c70d84811aa12a462548a90a34f0fe41f991a58b0e0f2a36dc0570072025203bc4710a221f8203ac075000201da369c6d3092a1b6a7d6c6bd0c4a1cac7d6910ca0ff062483f48b1916222cc01251a388b240328d0c4cf08aa150a8cfc45d0a8612a425684350a0206da681c2191a0542ae28790aaa33b1afc67a50ff8a2e43fa80bc519202d3d360b18f4c880717ac201519b84ce329a613cc1d184d307e2228c1e9bc308746f050ef84ca43ba538ca6d14e13a662608e9889b314c426c519986a645da8cbc6e91e9d45762d0915ca2bf05a48af4323814e0c8a418c0ab04b107ce298883083c307840f9519584fe205a7bdc1691ef52a4e2638a929c1f134c70751078396441a8c9c51f1fc1464637883610bd9463e37c834d1dd944e61748b588e53189489c87288ef31de40d4512f887210dc1ec912ea31b3f9c3344f7b83863e52773c6cb0d923dec7b08734885f11d477340ad8a0a02b4217518b831e06da26cc477075a136436284bca2ef1aac38c5081888242028bac4c70a3a121a8b3c3ab075a15842ac84cf08c60fc41f9808d0ba945961d590dd899a057424450c58c7e10ea860c23b0401368e281871c995b23c463dc62511fd264e2328db49017264c63d880b1b4608746564bd997b237fa393d14520b9069e1b687270942069a850c3350a093dfe45f82969e171be438e4e7589ae0eac1d68e218b9e39d26eec6f90a0936d61d583ad0116135c1f94ce588be32ca57cc4d715f132ce1d783ad214131f630883570e3131ee4c98cb31b6a084c6ee4c7987560eb48604c778a1236f46fc4c6b847a1e82633d0c5034d100e13f861881c7038c201843498c32f4430a85e70e61317e2278f7e952714742444711817202ec54947098e12137c3884c5d89a63be262ccf53203d312e0228c498b1a0f2a623c009001603da622c8fb11fa15aa61fc5a7044a16247104a8b84b2096c0058a8a960f07bc0f683408fef029c86e44f788f615aa017c3810a5a00bc18a8533160d13d602a8ce483eb078c3fb402f83ea00bc1c0847f05aa04bc62c437d80b602420fac1f518ce13d418c8c4506fa00bc62f821d187e00e402d80910252312a27ac37d03ea0e0462e831e86fb0df4017847f09ee13d417c804305de0804848834083eb0df419081f4988b0df41908c4503eb31cc0fa82f905f6317c0198c48988b11fc6308c670422085c10c8c5f187e462463c437d870214c4299837d22ea31da489c04312252a2e2aa82009513029c12c47a18b12) (ReplayFast.packedGroup 6 0x4b1e105820900ca12f2962c3e725654b0e009800b01294b066ae8d75042235a295fc01300160242346c64f22f10eee01a83ba8d171a2c346830aa57b05fc1f7809882a705240a943e98dc60fa42ed52ad80564ab403852bb8f1e1e5c95cc203000a094295bd14f193a0fca95ac1c922054ace2c385d8a563118c26785409bc7073c6f152af86ea031a0c5c121031606da82cc7cb1396061482c47658a323bc48ba814d076241040cc44e188ba13820b5c16b038203940db43bb82a61d941dd4ddf842608746ef4fad88823eb2956d18503c130ae28c851b185536a62628da8a5573c943f7853a9fbf13147ef52a9839217728b0c4930223458408852a795de0a8c59052a58ae601d494fcca9074d467e28b80bb16a6349a8a0c051004e03ec03850998ade167432b85bca0f315cc0fa83a70f721e22834c24502f6024282ac0ab04c1339e22386da9197232c6734fc7815a4262427d141109e05bc0df45f3899a3f1a026c4c90099097e2f9825e876f13141db44298f963d442144d658a363c947a08b2b1aca3d927e6c76910762cac7988d65829a3f326afc433086e0f6407648cb9abe232c1388d0c9abf09dc1398cfa99cf371c67388ca9a8f35946a384811abd40de3798f68904317cc12d44dd86ae45da249c50b089a14ea212c81b10421f2c7b8853b076e137424984249f27149c28590688fa3148437987168f9f07140b48f93254910ae04791ba885310ac214849d206d138607384e1039213bc2798435097206da3bbc4470cca1fb482a919e8353111c94f87cf0fda06a20d2c3ff0886036c28c80bb030a06943e887750eee1f143ad9078a54b05a40e281bca5471bfc3984e93866619125f5c0f91d262faa950c3651f0a465a809c36302c6404a5a5c70516954a762338fe4a4fb0acc7ee90d2a3c317ac7774f5fa0ae3d7c92751578a1e20da41cc50f0a7106ae34c8f2e835306ac0d4849722ad19963e589cb0cc91f3e3bb88390f9e124c215519f8a760edc26e92a08db7143429d449f81b6272c3e5849f06b61cdc310927c8137127c3f6809a89c307248cf43db822a1b6a0d3c5bf07b506260c48f5113961bc40d3409b81b6111c94e83b709c2137424981a901364782950c4970fa14156270853a8fa3036c3e884288e73036c223929d0a760d6c3f6873913961f2c3109054a53f111c24f529d888e14ec24f87ec99cf09d4673529b8dd21c32699cccb020e34ca394c72b093a1ca21ebc3d708694a662bc80069ebb006400f83ad01da10d224fc7cb1396036c0d581a9093e3d7294bcc4907e94a562c781f90c31471e22c91c6a523171c948529380863c32948c5c10ad54a3e1598b64a14f11dc853528d88a20eda945c7811b5d3a4e4db845117d91ef6749870c8ecb1d943de52898dd64a1e2fe870ca50b0a9c1568ae2a507173c1f8527b8132176c4055055a4f6111c82a466581b649f2155c2ab0cc949f682a927b893e10aa400c693100149e65058a06a2af138429b505987fe036c82c48398eee272c3e787ed22ad14ae78f852b24f620e2936c5a50ba949a65ac8f6090733c7c41c8b748cbf16d432f48399e3e20e426290ab16f920e678f926916ea20e4936850f24fa49e293fc5b9203520e6936808b0a5640640d1846524fe48941a6852b24da40643798838a4ff135c25b906702b2469a93dc51f0bba2db2849c691212548d67ba848f09923b0a773cee70e6548ae6b382111add44767a49235070d3a0659d85d31d021c5a813c4a908693d8e3d4878e963f12247b18f7495f31af4813414b82aa052a548c2192035064626281909073135c045846515f205648338a9110721cc41f98673008a447257cc46509ae022c57c91a7060612dc58f922b0e3106760ce8f7483231eac3d98f511ee20642938c3870d7a3d2491ac7ad1e4a3fba424c35f0312212491a4b1f88ca31f458f4fbb8a3e3eea935c34d1b11478e35a8ef0a1773be42558fa89f9b1a447784f7386ae36225fbc1851e39291610b8fb8941f07bc0f6833890571ad47e647dd89e21cca295c52b24e11f5e3758513217514ae78f8b6f148a49b4507882b0d32145c0458463098611c4269852b02c61afc3eb86d50b6a1f72415ca0f09861a645fb8f1f1055283e78f8a0f16e52fde52291b924d9283e89d8a449057145c5f685fb22311f76507882b07621f741e683f2948b49ec3678f731e3e49fc5228bf7062a17ec5808d970b72478c93552818b1a162c243527fa4f6146c936927d862a3c7c8ce8ae6a4f749e47b9cf1f16ea061478f84c524921fb43f789cb1e4a058c0d280d316da146c7b9808b142d1f463e8877b034949e678f8b76a4ef13c491152758a36180493192739f8a1c32938cf1f16f549be23283f8a4db3c7c50b4f7388ca3dcc09f526b9e123652827c3ff209d49a678f8b6ca4cf1a6440e483d8986144c34c88d1107a3d92932c69911a143a61c4900b033d064687485ec829706440a5520ba41626a2931c519017e067a930cb9b01b626a292fcd9b24bb0bf46c4525b85523f7292cc2fb1b11430e26190c2a373134c91c51b585660e22417c82f237246d44c652578696362292ac0b9033d46b615980db2359494e154838ca28f0104064404d877e3abc020914700994946752863708b613bc2788433096e1cc28d9c5fb0a3602ec227819f0eda1dc43e388452365)))) (q (q (q (ReplayFast.packedGroup 6 0x45d29d4c51920854e9e06d8d42a74b381c70e82691c9d024604883f2a7472a4c18491748ed71c2c7a0876aa74314c428f86f31fea0652941c3ab075a133c2309282a73f03c40df4dbd817236f29cec8e90aca158432486250c7a11b4730539ba28a417a9ccc3ab0022008c00f801911522f24458469d8a1e146c28a869ca72f1bac28d8d2716561c34016809f0e9b03043a684ea988303e429383ff0a32405c05d80c90ed231043f1539592b24e4e86589309f2710fc7c987ed0db54e4618c8878a62b4c543fc44d982d21362865c46118f1253e28f84d12021250e2328c788d3b0eac34e48258f5a0e1a34ec94f1792250a171c70d05c6027c13785e10aee1a748658824a71f1be4853538d8d5e12329abd03f26ad1f5e86186990fae20b29c5c6af26c9429e299818f214d459628e9164a6cb13349b252e98a5a13448d45083838e4ba2828c18520a2420a6d1c4f31b454e1e37c9386a713036c3ac8feaa70f3f0c38e53858a42121a9c1c13101994e0605f80b913a5182630786088f53147c2a047978f521e5a995c5df26554dfe26886e4a6fb38ec2098d12a6f709e486053798bc2466a9bbc3511b114dd618a8986a6e71da480b53718a4e0ffc3f19360a2b3405c5c5503385fe39a414a4c8181fa32021c7c397071d3e967d2869920653d4e37885ed1ea6456231cc3010c720802974c18f0df20dc41a481bb067a0cfc9749120a6df3d44792936d9fde3d3a214c4450c4a10a2852d0a510a14dae0db85011eed4da698284ad1f293e0e15983650e523e0a740c6f31d013c5e80b8f1723214d669ac8492a6cf02ec2498e9503314d960ae848c8e533d443e5862508921ca2585c44316154d8e22085fb0dd24a6c31292df10754d863e1841aa233130c34c9118a1f343e4386535f88b615229aec6251ccb17ec732472d9ea21cb297cc1c92539485e0c292f91f9539ce2f2921720a51ac628c80bb030a1ac4739535b9d2e3bc48ba80491e7d4d6674a9016a6ab061473693550ee94bc601592f08bef18bc2fb47d18d6a1f429abc019004605c48d453559e4a405a9a9c531230247c427d905ca6a30b4c1d1534f839e4a723aec75d07054ba617992e8a69b081c8c086cb1e45065600f8023032a429a9a5c45720dd4d262c286b9268f157c2ec5345872e031a884c1d322114d0e0e792cca683146483d533f8e3a0bf438b533d8f020782807d13b201e3a5a99dc4611d2d3a967528637267313c482e53379dda0bec8f146178b0619ac30b533580aa3ac406e87550f194cce2f2866f0c31357e6af80f2a6630114674532f8b0e412a996c59d0b7a37ac758532b8c9a167c21180df0c5a1ea43ab53298ff618b2992cd8905f24c926f8c21b1be14c969928d669be31674015857920f207d42ff8df0a64f01640bb8090a5db167402a92ec85cb05241724f0381463c0a992c26d1ae54c8e2408d8ca643167497650c1807a430298fcd7304d6359a6b8cd7104d6357298ec0bf017225b298dd31919be35f41338d72a633098c0665317839e14aa98ac7b51f394c4e2878187017236f429d5311899e1154857906ea61f0184078530d83be076c0b4902ea01340246bc530b86ce06247c151c987fe4722214c4291bf13fc63628ff0a5b71b1496d86e496871a6435e8b42a6131b1481e4a95952a1c32983d26309ce43da585c0bb20b21d6458540938072024c97ac013019117462e892f4a60b072c812449b8a3202ec24d53038d8a40fa980c5210a094bfe7e28828a5fb063c0b481c10371137673c84dca5f705a40e0918a9e3348fc78c524b8b4a175a0c5c16903822cbc0c580788223044429d47e58dd611c434c87e51086492a83dc1850176110c83d52f9a0b21da2202c5ef08091d763ae87b2a5ef161c37252f589aa0fe2979c42d0c851f7636287dd1d414bc62b983a6a5df063c37f8377067d4ae62cf85e3257120563c587911d62153c40a52ed840637ac2dd52018d7a1caa643c02b190d43c61039181240143be30892d49fff44ec0bc8ef09e3b43b414a8b189ce307bc0f683429c970acc4d34e4799ae03ec64a4e4186c60d7454c4da784de369a71ec5631ffd2c865ad836915352c6e590873f94062c6c0e28a8d03a21cfa250c367030a1ba47a484a11e392d2e1819174963b147c37c834d0e352c6e58e90fd16352c7658e8b270a3e435c58d4b1d96462d2c58e4dc781a61f3a6d8cdb11ce238f43258e3e9b63390472386571c9536ae6d590f121de37d26d5cdb11b8e09a46d54f8d9f1a2eaa975c67325b537ee3798dfaa5d336fc38c52e786e6031a03fc07f010e475e0128ee323ad433e30690ce8c6318c483752e5838225ea971c1c5259912d60d984b4a5c305f40ba84bca23715ec13b8dae966f072c88d47218de6147c81b871d0e421a8c59b91b6a5bf1f2c7a88efd093a1c92943c51b250d3cee79d90fea3fb061c6938329016647f2741c6eb1d054b7630884dc9f4313147d05075892a41d28ffc35723fd447636083652239019e0338208a5b73cb437d905ca5b3093c14c442988521fb27e9c4c51fa6464296bce4f1b9609b470352d58df20d3c38e4eaf9d5e2c7a969c2b70f3a1cf48024ee19dc220528edd1db091e3dd4264904aa5a3169c768514d8bc24532967c40d074d4b362698548904f098c30c43b989020ee4413869ca59704cc06652c98b4e) (ReplayFast.packedGroup 6 0x21aa224c49f0022007c0e580c9004611247d38908893f008c481849f127621fa24fc1c510fd1256865891b2196008c4828449803e00640788868874b026c47c83131245056e04d88f902b623bc01183a5089224ac9818902889307248838425a20624c21d2d2f911d215942b087230c7a239c97c81c91e6615642b28615125a23c473288fc82b7026c47c88e902b60e9421283f71e664be447888fd0a2e4d8a212c1c907ef026c47743a5874a072449a43a591de3ccc7c5893c82b7026c01188ff02b624340e491031209056e98188f8813723e40ad809b11624c0c47f409b916223e404d815b11ce23a421f850b07fe0e9436083f723b10e961ad842506ca0e92212cefb10f10fde31288a911c90e960e388e2835310fc2858495093a14dc82d8efc82b7239c01188db11f2026c0ad81a911321b14474914520e60d6c21f850b0a761fb44e58886835323c42b285610c7a23fc47486250a6a23a421f83ab075a10946cc8e5b1cc204dc09884691a461354209865f07ed056e47c8885013723e401188e910ba0e9404d8943089218840ad87771135056e31088e9088e056c362903d06b606a445388b3221a416c673415b8c4223a42238777114e22cc45a86e902b511262b285690ac215646228449093e226c2e688b4893f127c47f85cd8d8a4a8a24fc447122e1b1424f87ed118911264a186e91e9a22620adc50b07fe056c96f87250fda125429b41138cda347407e8e248137026c42e853511d20eac1d6841508d613542e583f700d6250c38284470226229c9cc850b098214dc05d87f90ebe043a089c3ab1792111c2e68df916161fb43fc86650ebe1884087811301720a8422488d48b9b2c2c499441598f2239204dc8e910ba111c29a83ab075a11b42e6809b0e0a105406d88ab113e4e649cd82b31bf222d445187f30c4a13541f88fe72139105629a846d0032007c07788e9082a217204dc53508da006400f80ef11d2217422380230aca156430a87290fce1b1437f89431a82026c45589370a161ce204dc44710aa026c3bb835b2435215645385fb11651f9e2ac85650c2a14d42368019003e03bc4748447129225345a78d4301b622aa394c5590aca185448489151136244406d85fb1a81173629a846d0032007c07788e910ba111c01185cd274e226a2e6c53508da006400f80ef11d221742238f37082a036c455939d116910562238d42874b23e418988e311f2252c474885d088e14d40088565003e158428780c9074a11b431e84150a761fb42e6893706ca1ca22e6c447017632b468d44158022007c06484471282256405d8c7b1a350e9647c894b11fe143c42e88e9088e14ec3f68f51074a1b041b2872a874b143c474885d088e14ec3fc87b50fde1f143f68f510c9218a431385cd06ca3d3c91984e30dda239c1d2885508291736474850f10ba111c29d87f90f6a0d9491988e711f2004400f80c910ba1f9c2e585cd11811f9e05d8d1e882b1f9c2b9856f082925364af939d12ad252e98188b0929324dc9ce8940927705a400f80191275250e06d8898927703c48c5492d8c4a23c2464c6250d821c92462c4470756339c6fc89151792242a458c02311b522a64a188f0910f061478a488592862392436c6e90f7921a60c78b368fcb05349b3476b83a644ea011c8790622008a24cc011003e1564065820121da487a224c6110d010d7e49685b91181008e24c88e511c64e44474835f0db6061c434886d0a2a1f9419083ab0022008c1d6801f0032118481683f10b6a22144c984491f5e13c497192230d761dac437893d20f622c23b5c4c30dd61a643b54885a5060c7a436c88710da4cec442486d88c24594971886c910f061c434c88706ba39d44c988c510d20ab41c187ad1e4a24ea436cf1f11511f9626b84cf0db6221a048c3ab00220eb400c84cf250611840484449830e3f0473a89930892149c4a8902d22ca257c5c987e5129111262878fd310e22324156884686bf126447186db272223941af916711dd0d7e24c88e511c64e44474886d0892061c1af8869129a252c42b494d8a4e21c4378919123e6219a4a5c321274220f4437435f8a2a061c1af894b05660d7487480bb12690d7e1af8fc112b23c7c455888d030e0c84008801f274207144ab86eb188224da1afc1870a2a0acc1af894d098624f434c86bf06ba3a421afc4cf056646bc296832112aa4e849d6835e92ab061c4a68882928b0e3485987ae8893238c0c384491342251415989330a32253605d894786ba43a2224c86d11d2004400f8b4b129621a4224846d126a032405d8d1c9277405c49a48af8f5a3e72436c49911c61b6e98a881e89332394471939111d21b6c4a38499129a14244368955088a4c5429d486d830e1b6c4a388af10da111c63b80bb127522be4c9888e89334e4447488e311ca223c24c88af12a912660c38011003e264c816886d12ba24ec24c86eb038a3102457c1870c92459c4368f93038a46b44574f938c92459c4368011003e24ec0648fa68db70eac36d894d152645d40a686912756257428d8b2b0ee221147b246db911e061c80c895d0dd624ec7c9843f09221b6c8cf87ef10da3d044c990ff12a94ebe1ab873e96970eac3bccb4b15250d7e0c388b506be1de4449931710e14eb60b491f8893324ec436895d093222ba3f2c51107fe1f929d5c3ab0d6a)) (q (ReplayFast.packedGroup 6 0x3a2c90a81af023a47d23f9c3b70fe61ea426788e48fe70edc3f9802291330edc01188990a3e46844724899913222e647888fd0bf60edc01187f3120522661db80230fe63f9243cc023076e0eb41d785650ac218fc21987f388aa23921dbc3b70d3b239401184591b6a21e21dbc8e311e221741db82b1061e22e21dbc8ef10ba23c422883b711f21fcc069869d121604423f9c8ef10ba238c478888511ce124c3f687f313963f9c44c890511f90ede47188ef11e2217422883b70fda1fe43f989cb0ebe3f9c484889911fa236c482490b8176239a484c88511b7034c73e88e691334b9c95788db20ae2262482c023075e0eb421d862118be239a471c8f111de2174471850f24f9240e4788023075a0ebc219855917a2240c8b388e49207239c008801f10ba032422780bb1a3123a6051811b085a4c3a46ac675222523167208b20918300ac83c48b580564a92459c44d233d1dde01b87768c7b145c31e45f78dfa17da458c579259d22ae09a9068915309a48a648a783964da244dc6c526fd185e2f28616912301ac64346318236453a200c4010c61223612592bc910f143c6154871875e21c2442d0c50045220e1448c6a91030a4c48945f5816217d243fccb3004521ee67280228abb3b442ae8eee834f008c0d3471f8a3e1c7a383c5170e0d0aae22782aa90e33d74011486f811a44c2435c51f221521a61a98eec90cf05ec126485fa17e415a42ac44d22c1210628c884109ca138c93990169083146405d841b20861f1c27388410e191f9e0c292548f9b05a404080e08ef700e482447778b02354c0f04739871e0dea394c045189644b484447278af6328231dc63b1c5115f62be87271b6608646e64727842a0844711457d9bde376c10f8da0877315f41dc4725a2b625c453a844f14b90636418818c8d9b15ec6eb466582ce1a0232fc18724e918f622191c88ad3135c0438180831b06ec0c682588a17347472f82771b9d136655f86991589127e2ab8b3c89333e6c25d8f78892b0dc4073911e8893073c8dc41518a2a02dc0a8819a86bf0a8c423402380460d7c47140239e3e008a1afc31110f10c763749274841b147c87741738a3e151c3d4809b89a60752048c4650bb101de2558f22804701dc011817310f501de04d8899031e007c00c8077092a0c740b9887e80ef024418e88e900ee22640b9820d089212ec3679167228a3de4656891b0d9e47dc187835f1b25024603b889902e6083422484ad247222640b9818f063a007c00c8091123612560788b36863b22640b98495031e0c744498f8b11f9125644c820d090b12ec81f44498976063c18e81b1089240f444888930d7e0d9491b4449839621fa106c899003e006410683771f3640bc0e480f0841b22640c7831d0a6601dc36791f9097e133c263820d08923e5473b8929124224ac1ad8b428893072c48d420d82e60e0444c818f063a08320b9c8990a6601dc367816902e6026c26991f88137026c4774173913205cc44c8169013614cc03b86cf004615a42ac890d09a607148d486bb08923be448a91650a36242c35c84852232130c34c814d1fa2419c7f984f3036e242464e84131a4911262b080770d9e05a429984d30d99026e44c809b004621e47bd88da8613121c1848488884b120466a43f785e63f0a1d2c2f11f85026e44c809b11610cb6290938e8137238c196809b074a239c4748077098a45443fc87b51fd10e9644984d712610cb604d80770a661b3c8fc816910f1083644985650ad215842ac8c451f16238a0d2d30d223d05ce1bb818f003e00640b492e5273d026e37f90a70a0e0ddc0c78077098a23a481f8735097618840df80d30a721fb43e5910f06ee063c81f84bb037e007c00c888325ca03c203bc09b113223e41fb8173065a01dc0d2892b089208320d2c077065a0fdc47c8f372726069219ac1d3253906960b1832d11f23cdc03b83f711d225644a081a510e2074c212407791f20c4c03b40db83a6440a03bc3f702e623e4474891d00ee11041d2407782e60fdc06d851d1242061447485270a3e24a4374891d07fe01dc42587cd11f20cd41d2c44912490cd63128efd093a40ea06dc33502e623e41fb84d10a82036c231891a81b70cd4474817310c6036c00c809b003e03bc1fb88f9074a1126865891a874b1c8c47485650ac2249431e86251a890cd618988f8865b05cc47c80230626240a18ec52d075e11dc28f8ddc841b23e42b285610d8a1904951417387ee23e401185610032083446d817311fe15942b485610ab239ec3bd8853232e3ff462241738046236c47c83f709a214b447485650ac21b14951935702e6190447e934f0a36217483d88e682e71be41d783f70a5a11dc28f850511f2464c79984d10d8a4c2482f939b26ae4ba419a832d0ce219d49a7910b02e60c7424c415b86de1b047428e6c8137026c47788f90892056c0e2888d219622020adc8f9089207141d2815b004623a424a88931f06215a24ad30310f511261d2815b11f23ccc2248495093e192426c895f0c9200442b2801f0ab2032430a8cdd1281136675084f10e4d127e24a8023093e245c26c887a893f12549819394892b11244748f831e663e2c4ab90cb125d1126799802310be21bc9818f8b10e10e960ad88f911d215942b08559074a134424a849f220e4c1431e86150892219c438886f26ba) (ReplayFast.packedGroup 6 0x1f7c38d84ef167e41bc2ec4d1b9c3a33966728e069a33462434f814699bb43b47184b5781be1d543cf49f385a6050c501888f9c0e482470e46d7875a0ebc21980228ccb050c16986770cca04c4096869f061e36ac66e469f84821e82332c2d30cee050c1348a028287050c33281d3144119967dd81431441097e1738edc84b3029c5ab825f0e39050e1a981430e323464277869f03da0b4c447846504b2050c8cc82d3061e1b5c2f886648daf4b9c84181430e32346429081ed0dad096629a8d190a42050c8cc89330d3e0b4c6ce8683087a119412c850f038e280c29b87ed0fde272c7928a2d030e498c82b89e882871a7c40b87f70d3e050c50182d3072e27cc5964d199a321c7434f860718e231cc0c94d198d3e33fe37c882099e7415c7368a3a99c7029c6714c6798ce10ca66acf8f1691319e7f190950869294e870820082870b4c1d1869f0c0e1fdc12e80ab028611941878a5284b30c3c12c49f38df227ca529c25d0fee0e5c009800b0156025c09e45c38b8615aa4f9c30105de3f0c38d488f8d0633dc2f88fe308be488236fc3491e151a7e0f682d30c220d5438c869f2242083497392d504ae148451086d7943e28a416989e121b6058c0c2836f18ce10f467b9199111e488234fc1ed0d3e0d5416986d7038e1ce41d146d786aa0b4c0f6869f0dae0d6c1d183550c221c64169830121e6029c0988cf28d3f0d54308871905a621ec34f830f219e1a8c1808f6119aa3dfa36bc3550c221c6434882d319fe1b7c18090f3014e19143418681087a119c23285b51266294c28785370fe21ff44f986d7146d27ce28785370fda272c4f946df8c221c6436f86810be234361808f7e99ff0d5430886b50e3127ce82b89ef1ea627ca67cc81710421c7267bc6830b421a1a22fc3ad08be008a679c6450d0533b6293920699cf386c68882671c0933961338d128fbf13fc59f8a0684d31f7c1348ce504ce3432672ce0304d309d41348cf6801b006c00680ce99c700e406746478aaa191a670c4752601337664d8ae2906348ac6be4259951209644188143027a004c0058465012d117e22f843499ab1a0c340846502cd2c2e08d80cc84cb09945854cb384b220c4057c0af036d32b6290848e990f17943358ef496172c2c64382771b4d321e671826d19e531ee0c4876898f317fc8404c77854204340808d3298d70dac7d24c5f86e60e8a622cf3706e6175476a86cb20e501de03b90249883457c2798ff298570e6c6c44b4f86220c3c04c4b4b9e76407a5a3c50d21fe112c83547678c0a1d043b34937889e17ec49b4b43862a2b9259ec1c91e652cde287927d16c9066e24084e503352c8637f8342961709946db8df704d633fa3fac5130dd21af434c87f521852a5628d844f017617ec49b90168f6f1edc92a4a7186c60d7455b425b8722031a0c9c25d212a096c0c9850494db12c47e3449d8d7612747b749c789aa1b145a34993a2ea3afc778498b88b63f924afc39d1af910561bb841492bb015c216812112ad0e9e3259178806315e401883a692b3192c8184957815603c24aac4d505fa1b924a8c6730cea0fe24a6c575044232824a5c009079525262a98d6c9287086c3c34941813e084c13582508f0f009c3c3493d8232449a27bc1ed1d2613da3c9c269020222a43c982b89277143c9558198926f13942738a95083524d635b8f74926729c453684c114ed24c60c3851b247e3cc2497c3a11b11236e46d85da81071bec37e8f61010524b68248009224d24ae05992d8806f00dc75e492590ee3cb2491d0ff272d24861d6802310f612d431b843a923b0c346b7491ba5021a042c2c5870b0a121a48bc00d012924560ec8d88922705a40e281b892234ac40ea43fb8b1e0fea486c2ad15e9242e2fd918d21fd24263788361070e3d2483a87b28a7b15ec408853c920b2bdc1b78a8692070d945d948ff81fa13d247ec64f0bbe104c30248f9843238ca478c227230112be23a84af094a3124914803f07f123be114917291d71d243cf82b491cf04748ef48e5807e3122471c575042a16742de44778b4211da46dc58707e511e627684a5216111de23c84770b06423a45cc051020201c2253c4a5094d015607f80549157167c8028f630c592266207898b0b9e271a3efce1919f609bc6fa426584ca09c413a82671b5909963ef8ced04ca33e23efc26904e6338227dc5530aaa18fa25ac019003e03b2218c05711550e6621881b3073212d409181db03aa116c43c44318fbe06cc09184b50a5e0e640ea81db09f6134c2a084ef09e22264398843125c1226625b872f086521e618a82dc90bb13bc219484d909a345c72b84111cb121364268e5f081e3482426c40d082634723f9c0ab01d91f7e0d9839906fd07c60b981da80e700a40f8918500e513ee27d84b109da0e6409181b303aa076c26987311f7a1502128c5e31f723b1c1284337866e4282368c027021201c202ac055013a4caa34ed22f1345156614782da882b063c84643b7878641dc97b41af804606bc1db845711c90ede34e83b711de2174008801f11ce032480a43b7835e0edc011845b08290ede0d783b7205a23921dbc023035e494447f88f90d7a0eb41d7845b086618842ac88fd0fbe21343fe8b4b11d61a6426186d10b6a42a447241af91ce1fcc45c889910f20edc36292e911ca008c1d583af003e))) (q (q (ReplayFast.packedGroup 6 0x5e33081b91d4a008c26886c50702005c0d1901109da13c4279905d0c5e18cc0b88856802f0e0418b801700421ab435083b710ee1b147528023010646dc1ad84f11f5e27d415683830f5a3c945168187202e286a1dbc4d107021b1442b92f912cd008626883810d8a005c42b92f91d4a008c23e802112ce21dc44d86fb09a21b1423e89c7076e0c5c75280231fe24b6c97582ed05de18bc7bf92850c75005e752802309a21b142e6903f0c5e18cc80888730d4e13b400b4857a4ee404237dc6770cd64ce47f0402185e23fc4007802102c105c600b82fd160e1a9a00bc6c5207e3a9401184d10a62226c89c8f2d002e00840b881a68dc30de404141b9837219841c080f903be4974245c9c7143106e60dc81a30dc2390424546e18d8a40f41ad848b9eb628820dcc1b90915140e1d78920891736347208922861b18dc01141b98cc236341c081b91d6e1aac96e835b138e0c5c24589f905460e0c3d68f25145a388c50d41b9862e06e417982fd0dc24d4c5108f5b1c5a0c346f641b9944e271c87288570d8a0e0428a8a2124923d6c3f787f906b63d043da8733071a1b9c28186fb05421c342fc89250dca1a1c2568ddb037139ce7a1924890af21ec42b4d8d8d8a40fc81e835b12473d6c551482389fa06da3eec4f3036d198618c86608e6f3f1438446638dd6061c1c487ab0f5a1e947928f4106524a2449146619b1a3e1451184d10702198c0ea8ef90fba3a841ad84f120ba188491d8a270712198450d46678a3e417c37986ab1ada1c6c38b8e8f06ae39ca331d23b0cce464c21e905f0c423adc1ad851f0de6134436283890f623f9c3314667a4764c0c333835b07121eb479283810a2a3e9c50a8f6d029a1cdc34891bf144d1cde26886c50a620c5c16e8c651afa18ec0d885871d3a492a333d23b09a21b141c087370e6618842788541087a3e9c2da866710461ed47cd4fa791360c5c17e82dd1c393e9673d89609f0b36347c28a209f370e241ae8a149f0b130428a85390ff21ed491d838c9b1b37547c281c9256a363259dd05d11360c5c59d91430bad363626886c508fa0edc6c68f9b0902497a7cdd2591a953e165108f8514453e4e7ce8a149f0b130428a85390ff21ed41c682af0a470c5c4fa40ad8a4602b27b7cced0ee935b628f905f0de61aac44d8717062e3b92330c5fb0f5a1ec47a08fe7236235b43304dd59e3e27826e3d08701d6009256dc2f905312b661a690d095ab2e7c485cba1143e3b747858dd515b6242c4d08ad515421f3c0698ba506ca46d43d8875b1cfe2e2a56acf0b1dba287c6ea890b13422b6c2698aa1038a25ec77c8b61016e2e8a485cadb09a6073c4858ad909c2117456a851f0a852b6656d890b17162e945ca8aa106ca371c7d6490b95b2134c0e78ef917162e545508ba308824b9418a8b6115da0abc2dc890a95b74c5c4d082b320252b662708aa095ab2b6c5c5851915b24d0c9b1845d15a93d8e1c487ad1e4a45626eacf0b143e2e7476e8f63103e1fe43af87b50fda272c5c58e7b154237544d091b51cfe0d6c06981a49bab4b946ea4f638db62d827aec0e500d1251e0c389469e9b061c0cf40b78fc21eb47928f411e9a1eac3d2851b030e0d743758b2b1a4e3a0c05b83289ea70ddc0d240b78e1a02dc3b1c09f09d61d8c0a949119222435a536c6f90a3e29b23e4c69106ae40da155c2ab0f92437a54ac7e120162a527a6c51b1b4d3cee0e484849e173b745b94efd9faa494a77ac22320353bbe8a582969dcf4d045ca4c41871e310276ec311143d31ee63d8d2694a340b45284ec79a0233440828d1c9d7f0bbc14b431d830a0c7274ac00925e93a4e05d851907fe41649b04e8b88aa1522742c3471b1139f60c493729cef074c9bb4e75830a061c5594e65819a344a730c0bb10a9397e8e2846c9cb704ec0978d1c908317ec22788409cb313fc280833c9caf3d0479293069c6713bc27f871a9c53075c6c44e23830e498a70dc0b919bd06360c693248107020c7734e198dd6146c9438fc524a924ae2fc892a9c2f0b6c70e4e0583823622701d24f1d2a37726fcc37b1b1537de28790d29beb02e415390e89bdf207c606476786520c9c2f0876702a5212628788489b27364c8694ddd830e49526edc1bf024a077a6ecc2c906aa0e8a6eacba517420d947ed4dcf9f162e8a6e6cb2d1b6f1fdc4474db59e4a3d040cf870d016647526d9c1d924d536b612682f922fd369e92a84e7250d12560e38494890b12147cd4da18dfe29b26ccc6eb23f929b60c7853306ee40fc536868e9b270acc7d94d6d8d2216d444d4d539f0a3d3a6a2c1870dd649d26a0c29f052a4a048f243378bea0cda198cec306110cbe198832f0bea14120c0c4d3038a05a40c04d19997a372c1108e4893e7344c727826f1c0d230e37c8f8709e60d022abce291baa0874661404188ea010467441438aae4d1a008c31105a600441aa814321d61844461413da2fa45c409e401186a600444f98043219e0c3c1004cdd861e220259fced91c651f7e0048013019d1a7e029859d222d0046008814305a63372332c6f906810046187801088bf0ebc22f4011a19e080400482050022433c100803d14060b4c0a180f919ca34046588dd91286385a008c14305a642dc33289f303d2462468c81c714061a7c120814104d20804335831306020024005801101ee) (ReplayFast.packedGroup 6 0x8a1d5d2411fde0ec47564151877a123206ac01701aa2e2c0a8831914de29cc5a38a3082a3005c5ce40d5a5ca287a035c4ad036d005e03580f9078624841d58515002e128472580d5176a244c1ab8d87124a07e445f40d592a6145400b892100d60f0c725820d07560d9c0c286c119e63ec40b187590ed21f0c7438151175e1bb437784e306ce0eac28a862311e623dc5c780bb089e39fc828841720da036406a814f2531254e250896e92270f0c1b3818500d60eac28a930b21d202ec5e544a18786128400bc3ab154e299c4a983c30756244c4908017038a0e046fc495b8e7e0a9c616495392a60eac553834b1242299c0e28d8892a701ac07c83c312420eac28a8923185922fe308886b058a22fa489c36116cd01ae78f8a670756269c1d58953154e24840e784d3002e0e0403584670a8613cc1bd891280d724840e783c3002e0e041b2837b0f9e05b4035495387562a9c0a58921039e0f0c1d592fb1df603941ad806b1f76198c7c5895a8cc7073c0b48b2f09c2008c4e6406b9242073c18a8169165e138401183c30756005c321866307121eb47928f471fde05340c08f0100d6048403c811f0bb640246bb89530ca235ea533c3ab1449273603c802502b206024b7c3ab1769253e0c28187156d24864908acf078524e60e08f728607368c0b5830292430eac5d4452389ae454a1e1c3ab002e2eda1d5c3190756148c00b8381124228a449c894f0785258e95383829243148c1d589210702253c6d949399272128451349399f1627c2481c2ad15ed224e0c387a7243a36d21d5c31907551ede1b290e916be0e22390d21313550eae291801707564be44e68ffd0e4240b428a92dd062e1cfc9428a29145a061c1b087b68e431c848c9845b12f225a44b78365030e1bc467692dd062e1eb439f922712c51c8628a8a65145e25b40c3836125ba0c5c39f92850f6d181e7c58a268757148c00b8721075628a41e1ca211cde1fbc79287ed1ea2407c5178f4f09ce4b749318a0485474b7418b8a13140202fc15190e88757148c39080171126288473787ed0fde3d44792818f0df211f4355834d219e2c1c38c86071ca64db42408e3b075633541e14893831e1be4355834d219e1c64583860711263e3c5a48a5a8e43005c3904523863224e42918aeb12063ff48c98a671e65240e00b89390a462bac5d98b3d1fea14541c086ab1ffa0dec4818e9312e52bae49c8523002e352418c91931e660e040ea845d0c863ccc8c9838103aa04ec22e851f12223ff41bf8e41170e387c72a82af062e2baa6a4c52312722cf47fa80171a92259a291c5230632288a74ec315150d33ce360909e8a470c6400b8a2906ca288473787f90f6a3fe42914a67802e0e0453f81d5146a11740c386f114be299c4f68f6f19e53a4e71a83570e7e0a9c3734e4b830a0d9c25e4d49856614546a486ab0dcf147c616836506ae0e2438d87ab0dce3e426a4cffd1476251c05d8a64897b37d439f4067897a16c403349cd939a289a616c3650e7e0e246fa8b5f8f56139c7c84af39f162eca4e6cf8b13992b761ae8b6a95af33b44254acf86ca3d6a4eac5fb16bd273600b8a2892730c64490ca271f16005c456c319145121de77e92868e43288473787ed1ea2289c8cb8a288d370d3c88046638d362eba0cac6371fb1005e00b88770cc6248462e81c515e61bcc298851f032a145445689cd13aa39ec3588775179624e46168f250e4237749d749d595ba40b456749cd924231740e7801713aa40b44e648ad90ee24843318c5d038a005c57986f30a62147c0ca83810a2a392c4568e7b0d621dd45e589391e4a37746a448ad8de614c428f81950a2a22b455b8ad3030e405c3b687c71a92437c1ff8acf1d522b5a725c8771242198c62e8017039e269a6a4c73f06ae40dc38e86b30c163ed49124b258cf60b6a579ce9d10ed2b6e066835919b1198e43b866315b6005c57989251d252bce18a892095b7248400b8449062a2b6c78f8adc95b73a4c34dc2af15e5198e5928263124221dc00b85151b1a36043318adb1a922d9c0c38e4b128e02ec05a8c2f07121eb47a087ab0f4a1bac8df83290e1a1a6c2f08eb29c97248400b8ad89a9307144ea90fd13992b6e3318017124221dc6c68d81038a2c9428a8bb51c960e243d68f410f561e94324838116ce061c375894706521c34059824f0bf20c5416e8adb1ae9198e49088771b1a005c2248baf124203e400b8d49176a005c6c085150cc62d9a6a4c2af062a2bca592c8771242005c1c08b250892248c8098aa7038a36347c04b2590ee005c28a8e9d1b022c945b38bb51a922eba74ec921002e36346ed441d89021072749d013154d376e78f8aa69b1b07144bd4d49830e37d4154866290ef005c6a485151752130429c87ed139639ec55347e986c606146fa430385960d5c179830106063d5c87590f303da384a186c877061a1fa26c3ce4b175d35266a480171b023d6c5d44d8186ba2d9a6a4c921002e14549728ad9175213047ee853895b30c54492c9a7055a2bca491c9a7054e2c92490c017144921de37f8ad890e7039c3658e9a90af12140ef81230b991ab66a48d810902361a350c0691c2519861a592ee8c8b0ddc34745cda07e0ddc25d902e876f0ddc0c783428373110c749417180724b0c06440178632005a057c6451c5602ba010c2ad12f9)) (q (ReplayFast.packedGroup 6 0x7246ea4017802e170a07ac6b52276147426384750a5a1bcc3e8903701ea0d5c30c90531d9a06b439a42e38a3a11d429685050bea0d0c17a833e802f0e240248bb5002e01246c082e316cd005e0248bb5002e0124272401789ba005c28e8da085eb0bd417b8ef089cb3e2c5db44dd89ba012427286b1171d13762748049134e171400b43ab85f60bf477842e78696350206ac6b522ea478c0af851f0fa22444844402f829a478a00bc3ab005e137400b80490ab6061c9ac8b8e802f012400b8ba100920b9c06a815d0c0d035606a8389a0320b9a06ac0d510920e2206ac389005e01245388ae101aa2b4a1c4c049005e3c7c55b402f89d20b9c1c485c300921c8c80c802f0b922b6433245c9899a063c0b4814b03822cbc0b5808123f2199a1c4c3ab00921b0c5db837707120d2c71a438985ce4b941bb8169205e034c024892307121ecc7b885c9132e124c5a246c387560b9c0b4835b205e4bf40248ad901a6269c7308b8e8b9301244d380b910aa2e3a2e1c049002e2e82173c049144901ee1bb86ff031e39c443d834b0cc2105412a825705ce0ba403d8e711b5a17242e140b18c1e02c2193c1870a361bac693832912561c32171c6eb030e146c00b83870f561eb43d28f251e820c9c1948f4d05c63d92333c8f5004919969508bb48c0f3c045c1455b8092269a274c0491bb513960248aa689bb01245b343ab80922ea21c1c2b313550d8e1ab8e34855f26849ac8b8a854706140b1920b06c63efa14cc20b1015069e30080bf24ea43dc272921882af3b8c01282551641012618c804881ab1bac0c3850f0a4a13a2024c0491ba902c60ff82988093005c06a80b102ae147c15186a9034e3ebc4c9855b0091069e7fe870b200205349d582af0756069c0248bc9076240040a69193087a2b741c18759127d01268008bc900921aa49d5919309a23cfc37286c7266e0bec93c43aba002464c26882a1054e0eac39f801d03da0d5c81942afa002053488e82ae875740045e480490d523cfc37286c70d860c5c26e882e855f40040a689b513ae0d7415783830f5a3c947b6851913a50abe1578317131d0a8e7fa8a511ffa3ccc1518eb70366199a151c9a1054626843558f8917aa3d1c15984df0dcd0a8e61c8bd705660d740c38f6282af0c6400b80d50162055c15183ab0e16147433289a90dde1abc3038ef08eb340e43d646ef97c630ec0c382b306ba0e0c3d68f25202e30c21d5c0b10546005c06a83ab0e16055c3b28f8b0a3a3f8422d843d0ddd0eae38581570eca0eac3ac928f25410eae24583aa8ecb1c2c4d5875913351c2e357935b11351bbe5328a6b01761abc3b2448b9aca22ba1d5cbdd152a2f3a151c0171746005c06a89a10162055c5c580bb16c2349c79288ae82af0a8c0ab83ab0a3a122c332cfaf1709188e22790388917482c3578ef1029a26a41b28d530716139c3d68f251f962e421d5cf8b02ad0a8e6e78157a606055c5d281c51e9506767928f411e56405a0abd303145102c606a801702ae02c40ce8665054626845c5862309250a8e33282a28163055c06a8017016206720d3c3650dde0e22058c0b106ca122c4d0419d82ae03540ce8f8b034e0d943858b90834f3e2c4d4419d9f162eaa0abc0d5002e06741d58819203220d40d38156906b069c5d64819934220645c58c3717ae061c9ac481993423adc1ad848b973a1c2c5c543ab86320eaa1e1c0bb1f56124a1d5c0d5033a0f0c1d5848b12f22134532448b833a0f0c5d683ab81aa206418c83ab0d5e122a1d5c3ab166e143c1ae8d931d46297c265c0bb128d0eae265850f12e60eac4b6481990322d8c1ae8bab0a36061c18b922d21d2209605d8b8c903303544d143c3802e0f0a385cf590925067600b819d0162005c06a819d104a206441a844d0176146498184cb09264d9c3f7814d1e4a1f147a0901709ca139c20b83b1091a1a443858bb8909b02ec265849326ce1fbc0a68f250f8a405c2728e6b07624e3241ad303135520969818b9290334c0c5d643bf877e1232399c0bb126e46ca0ced3031749035600b80d5033a072459e92f922761cca3acc3611aca2092399c4e117162e8c28c8b9f26c62e520cec0d5002e0f0c332819c8ddf1eac9b787ac8ccb4004303c14d223906761e1819d0632181c2878f8b121228e2303cf8b14f1067605883190c0d060e279818303390cb620587e281630cb405846238ff21ed41c3836116c10a8e7c48bd281ab035415185c5839244ea250c47525023b3a151c0d5002e2e940e484e125f24ad475084f11b120bf459d4157a002053428784a114762994792818706ba1fbc151853b089629fa058c6f9031e0d3458385330a42063c23a86f90a0a40045e480490d52132c1a6906302ae422476692811f1e206401280b105e2199206ac0d5115913a67ce88d70f5a1ed42488f251e8213a49228d2689433db451d41b19cae1eb492940d5802e03541e181a78de6148435488352001035600b80d510f64c0c36283c308ea132c3578319138e1b942e28ef309e241747cc87330c5e19c433586731436069c997848d05f60bfc1788f7f16623fc20d3c6e50b8a14cc42683c710ea00240a381b1034d0f0e18c8a1e81ab035418c84cb110e12841e183191435128618c8a208787288c1d5c44b0a761fbc79287c51e82289c8d886910bf60eac38643bd886a) (ReplayFast.packedGroup 6 0x35450f81870a2a005c261808706ba25143e484bc883b0e2c94780d5143e021c379851f0702107434890370e2e0d5c2ac873f0172340417d8c4b0c7510763e68016871728540c3808701aa287c28a851f23fe0d7425e43838cda4cfa142ca29010e3fd455541f1869e4b545078e7881df021c0778383041a0a140f88d8d035a25f21c1c73f0e420a9c154897d10b626941bfc37706190a160778087041a48ea0f8c3831765066e24f85a281df021c1c080ef03360d6c271419b81de0a1404386f90a3e0e041a68ff503360dfc62e81f10e3a2c9470e419b869a384420e82da81df0a1404386f90a3e0e04106834f01de0d6c3b98a0f1556317481b8fa90e6a07c496a86cb1f7a179491086411d1e228a077c087069e005c07784c303360e2c4d5419b810e0d3c00b80ef0986066c1c5d0370d220a8e35f8e9083370a140778087041a145400b84c30a3e1afc748838b0d221eb48318f250f8a17e45c980bb0546106c0cd84188547134c21e844f0546150a271c34d1c2e10761a68a0f0e7e0c349c081b6850b021c5148a6d13c106de1a68e6481df021c06a80ef143d021e78f808681cb02ec1b28515002e130c35e8e911d560e2c34a87ab0f5a3d4479287c51e9e480427384e30c0610747e54087836e1c8c1c082850e6e021c0e78aa911f61f3c07286630eb205b2043c737050a0e04043920b1552071443c8d7c810f1cdc14289a91552134c0e28b9102d2005c06a8ba3098606bc47d81b70e460e043e7836501a63e245b4814b062a2434755875d0b6a2e6c5c28dc7010e43523aec75d1fd51d660a5837a8e6f289c142cf8b036f005c3bd87650e6e1dec0db87b30ef61d6439b8017050a130c5b48bb1062a2bd41ae927f1d4e3fe23d9c449130a071487e89ce8eb3005c3bd87590ecb0e0498b87648ef71cdc5134765836e1cdc4d447598e6e06dc5dc89a91e762aa239bcf1f050a06dc39b87b30eb2112400b86bf09161f5c4ea8b648eb3005c35f87d713351cde3ac8285036e005c39b8d8d0eca11242458a9f0bf62a923b2c7371b1a25f239bc9671e762782385c38713562aac1ad92fc855b17f439b832e836f3c7c1428765055a1c2c55481b7121a0c5451341b7944e14540db894701762e420dbcbcd017606da385caa91b1a289a156c2850ef61c2c3e882ad1d391f4600b86990f9b130c4a2470b802e1a6438547b3802e20f450a477b802e1a6428a84c31436067441688d08ecb2ee43acca29050a005c34c8aab0e17071492f428581aa012456a8a1f050a11244d04285850a1c2c06a804915aa2e2c9288ee6850b1c2c06a8b8b0176287c55081b781f20e040b481c51b1a3fcc6c48cdf15b613cc1468285036e327405184dd03011c2e06a8ba48d871f747f940ef81aa3fd455040d581de406406a42a3838a2b7a07ad04f1525035607a82a301a9188e91d86c314290a8e7c48a1481eb035415189e101de1ad428e906301aa1d6426384870762478c0af814d0e164224954923b06ca0e2c50d89670c461eb206ac0ef070203d406a8a2881eb03bc38580f514510cfe86c833e8eb3288c385c0ef098e14747d786b523c6121c77982fb14151bbe0e087cc8dcf110c90b43b98b3e18b201ac03507711b9636b912e874f15bc1d3439b8736257a36dc12711a91b1e42380168d8746bc00b46b184364262333c44320b119967eb8016876f1bfc1db46398db6005a303c029129900c620980308b9304543bd45c5805622c22e1cfdb002d156e0228f3e8803115c2004505903e005a024c6cf009113a6319862f0c6e008c2b544e5824e3ef226ec2fb206501fe507807e89431bcc86841138cde044a24bc2f90c71122e28991188713028499a4343a1f61c62198c59b12b10cbe28d87e685ef002410242f59916391c0808c8085cf0bf42f942b38a3a131c14f8297014e451a077c0ef227506b61598aa481df03bc15182e7035a071455442e781de06b400b86bd0a3614742f9869106ca3cf2077c1ad01de07148c141ad835a289a171c365002e1af44ad84df1e9106b60778f8b1451059e21188aa81df06b499d8e9708ce03bc17181c502cd0b8e0778a2682cf273c55486b1184503be0d68e9708ce4944011933b098e147419882e3038a17cc0ae86910d6e1a947578b1f05ce0024005800f06b603bc7b082f702ce0bd428d8931237e041c07e8c8e82cf005c36792a31e3e419418a816705fa346454342f78a3a17cc35b925100461a94263933b02ba2c7c0078f611d5e0cc400b8e9708ce1b3c197848b05ed0cbe9519065062a059c17e8d19130d0b8e0d692510702403c171848b14290b9e92880232676131c28e8935163e003c04142a386ce005c938838705ce2fda0d6c2a31e3e06b40e28aa485cf05343d784971de21ff484942a3835a07140e782e705460acc8098aa885470a8c4c242f79e3e25fa17acf1f155d0b9e28d81ad038a0b9c3998f1f153d0b9e0d681c5039e3c7c4be41b192222b420d6ca27091628540d881ad144e2bcc28d873314350b8e0c786ff06ee0b8a0d8c2e713520b9c4d28381035a0b9c0ea852d098e14740c784a103621ba443b82f51c9e17ec4cf42f5869626420d8cb930bf606c4727834b13310b9e74b851d098e14b423a92b108ba04ec098833105ce186c39f8265065e232a173c51d098e0b9a0d6c51d070206b46d081d4835b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec02480e5002e05cc1af83150c722b920b9c5050ff21ed40d1817301f24b943854173862a005c28287f90f6a0d7c1c682a7130d0396024807b02e6039418a92e5010e098c9538b8d0a3202fc4a38b6281cb012403d8315010e098c1c082d5016e03940668d0081cb021c05c89a2816f0a9c4d1407fa1120a7a024c04900fe064403d8639016e14143fc87b50fe21ff400b850f035e266c58b86bf033a03940cb419d91b206bc00b8b69070e430c1ad86ef16c102de31c85050fe21ff400b84c5162e234434880b7033a31f4947419d802e0d5c46c81af0a1e19941ad84a1032f2d948ce8b42816f005c28287f10ffa131435f88d10d221fe43da8b69249a430c18a80b6832301fc0248add0b8501fe024807b00fe4b940cb8191002e143c4d2919d26e906460c786ff06ee213c4bd85050ff21ed43f887fd002e131435f924d0db21f841c68af10b6a2c8c1508190832f063c37f83771ce20c340cb86ff06ee063c427897b25ca14143fc87b50fe21ff400b84c513220d2c35f86d9071a16d40ce89871dea08640bd8caa833b0b140c841978a0a1fe43da87f10ffa005c26286bf11a24934348831515ea430c05b419183f2219a05bcaed26ca0ec41e18ae880ff01ec02485050ff21ed40d186c70e160c54481404980f602dc03f8049070224e462640e586ae18441818c7c8093005c03d81c1010e01241c08191030e3e743d580e518ae31546c4831506b20bec17c82ed240a3c046a58d671afe35f42ed828d04f60a3c6ca8cdf1ae6365c3ec8197064a1784196853c81cb3e743d68f411e4a1eac3d2835d010e005c35f807b0382192407282cb1756146c375832705f2224a072c7a5030e0e041ac8b2718a2313c28d86eb1a4e491c0724191810e2d8a05bc07f02e6021c0c8869d00f6012405b901915aa14544d18b63104a251a05bc0170d7e021c5d389a317562d8c3eb80b683232c6c03d8087032247fc283831513462d8c5c6922d0995064600b86bf0c92021c4d18bab16c63e740c3835d0f561eb43d28f251e82405c072c187002e146c37587d701c901fe03d808700fe4b945d64173810e2eb203fc07f010e1a741c687b10eb60e045d38bad13463d4c0698e7f171901fe03d807f010e0c541c6922d134501fe03f80ef862a01ea03fcb1b01de021c03f834f175a283c186407f80f605a4077902f01a61ec43ad87af0ffa1eb40c78087002e1afc5d686ff1ce22eac0d789a3218648b45ce8b81099a05cc3488b8d0cc20d2c89c814b1fd6095c03f8b97252243520b9c51b033a2e32077c08706ee2eb203dc381010e03bc0ec807b036a005a077c01701de0d940b981911fd103be0e480ef036e05ca077c0ef010e07245108a29144614143f78377031e1bfc738830d144e395c50d407b80f605cc28287f90f6a494c0e441b7a4b6141203dc1b70362021c03d8a0d12e202e41538f4709be1eda0e4c07b140506de0db81730a0a1fb44e58fa502e6143c03d8a030fd227820dbc1730a0a1fe43da8f93010e0e040ef807b1452288c4b38a031ea6126442b8637054e02e44968cd6836b14ac4f041b186ca170a03dc1730a0a1fe43da8fe901de021c1c0807b0c9228a41a58915090a173481f86450cc221cc0ef407b9e3e01ea0d6cc7d0d22234203dc07b01df03bc0b9c087144103be00b881f0ff21ed47c940e59656349c798870d005a1a5c3b3407b81ca28a403d89ed0b9a40fc322866101ce1b2c12b864080f7278416586ff00920e040c78377109e01ec18f40e5810e0e040ef925681ab145428c8b8a815f116c0b940879e3e06d405780ef010e147c06a9003153903560578017036206d402480d51216130c07786bd01ca1cfc92987af0ffa1b642dc8e9c81cb098c04380af0362192402480d5121603bc382897d035a225c44a80e5153d06d605780ef13c106c605780ef036e06d40db81c909a602bc077808701aa005c81684490f52116c1428aaf159606c45664285802e26845598e751e2e2e2a0dbc1c9036e02bc0778aa4836f02bc0778087041a112439f81b70e2202fc4c141c9815e03bc55280af01de021c81689e6836b3e2455a40ef810e3fd407741b1830e1bc456b919081df021c28f80ef25522862077c1b501de48ec04386f90362005c06a8a1f098628644b3834d06ca3e0c7558a1d0b6a1c7a0d8c0ef010e147c52a92a912e6035450f870505c6098c91d81b0836b03bc31141b1911622240728a5e81df021c7cf8f89010e40b45168087041a1cfc98e81b6815f021c28f80ef1bc6278400b81b1010e147c07792a909c20d8c14286f3039201dc52a90bb1df212b45978405094e06d419080af06b6012474080d515aa130c07c8d731b2a34ac2db85b9071235bc2d686410bca1c5c6cb86910cb20a8a142c285010d0d8e07781c9010e0d8c85d80870a3e4aa45ae4363810e03bc142c51f25522e1a0d8c0ef010e0e042338f9f0f5212ac1428321244a06c2142c0ef010e119c3d484ab1f3e06c443d8f230c6618bc54c902d163a228491041b181de021c7dd81cf1f3e147c1c081b081df021c077828507163fd44be80d5009203bc142841d030e0e0c56a8515010e0e2c7fa838106f239041b14383810e0e2c7fa838109a61bcc28f87a906f20e0c39a441d850a03bc043838b1fea2a621c5c38b12cd0d8e043836309790e2e20e838b1d46) (ReplayFast.packedGroup 6 0x13de31b80230c6618bc7da84f701051f9e08681071a111f862d085890bb11f3e3e78d2886fb00f41be47dd804e01c2256c1c509591f66642810b19811f467658a448f9f040464b45c38b4e1b8c2e147cd8006037a3e4c9a5089a2e9a3dfc57b10221b323dbc0f901d91ed640385bc8b531cf40fa44e58cea139427192f30b5240fa3d9c21b11e237b23d8c8c11c751ebe13c85f114a51eb63dd874700621b4471d83e11c851eae16e8797874230aa3bdc5f10ef51e56028810301bd1dee13e90ac83ef00a42bd8b551a7a3bdc3ca878103ed1dde08e8d888ee703f4681470385023b02090c057024113d61f687028573196c08284f505723b4c65b471d80b608dc38e46af88421902346c68d148a0e9c2bc85771bda392471d8e530b4e08ac02583e125661abc1e4476782f6077a0b3c58f05164ccc72883230086220444187651c0e3c0c10782251c92390c2f18d3d1bda19440b3476582661d7614880cc826304c4066475b824636223acc2771b751cde2098e3b0e430f84761462d884218b2381c6710e051c7e0928d888e2303341448dcb04fa381c1318535197a08b472183e90d9a1df43c88711229a34f2388c0cd04c60a246e586cd0f0a1fac3be87910f1615ec13e8e070db6394495c8ded16aa0f9472440018aea16744718803100a1e2c3bf82030002328228bd13d00063282283c5e50d0911ae65e8e3b07d700ac2b988b9222a428a0bfc17f23f50ee6107803918e231cc0968f0d1c0e0ee472482191bda016c993809507d647ea1dcc5e1025a0fb438e846f08d60f6c02d86490ce2108469e8ded1ca222a43cb83b88197387401c8e4f025a360c71d85791e1a381c9d2850707da032c7248d3d0cb222a499687951bda201c2de859911dd141e01c812d1e1a381c70e8e4f08de11ac21087111a7a145c4548e490d021e5431a873d11de141a28bc64904861c74338805b0a2e394238ec039025a31a2377c40d0eed181632b8e428197393c724856f1c3a196402180a30236032c1408e070bc216dc6f688e91ca21a04851859b08da200c21093288b6f16742de87eb25750fa66e58cbd18e231cc1078d19042619f46f683e923e10f96325908a845b372c65e8c7118e616dc71d822d041e3464109932f07ca47c46f6422d808a10f42bd8cbd00521b343c187850e921d043f586050dde154c2c38e490cae1ac40388ded009e08b410446ef808a32f482583cb099201c4027805100a634f46f68b551e8a24f2302c0f9089a114474f86ef0c0916de6e5857b197a00a42db85c48e2f163c14590c08243048404a4711807a015c8a4824301291c2e09b8d888e0716841218a8e8ddf178470346c784c6181a282c09f013a141470346c3967230842fe8c228d2b390c7278687081a1a5234ec58d20951a569978e3a8ccb045c6c44663826a3622330c1291b1104c60988d888c7310442098e4307c638ea311c17b2599180e4a08dec8b871b7496345b78f7e1e0c0fb45699c9e381c2f0820f04c6092411d822f1c920a746f68c9d0b3a3b8469e45598fee2204447453d9d8638ea28bcded0bbe22aa283c8f91bd914166df8d3c89c710b474d43998732362226fc1050202390c65e808f08dd132e1098ae2897b133c74544ad82d21b0a253cc1f184908b61078247048a08e41168e49197a372c6f685751bae448c47144a186d20c3224fc26b1a25098677f826088bf1a648e043678a2e4a6a1b0cabb0bf62b1a183cb93060e2ac41b08aba860f0d9c1b68bba860b0c1c1829234883b005c28c851b17f90c7600b8c0f17160c7455f440594861a645244189802e349c49884050ed21a640c48ac4880b005c78d8abe871b2efc5e0869917850e2e28d8f188713005c60d893117890e1e00b898101762aea1c2c2711ab90e0e13182da8703085c6d243658a3a131c89b436386c629f43008a5e86c717f42ff8a6286bf4d04600435da5fe0cba1a7c34f0bfa17fc5fe434f982a18045fc433f802e02e405f89b8865b1dc442291c2864f24bc70e4325830a3e32186d1d31c690c0e00b8b7085f31ccc5dd42e3a6823012151cb770c4a2dc2147c01716b50a36381833e850b0b1c1a3912084f73d4446441c98dd21bac5f041bd802e2dca0dbc01716f506d600b8b768363005c5bc419da2763b720cbc01716e903be00b8b7c810f17ec51f407b802e285a024d2751719008634886990be62b5200bc0870a0a1fb44e58e7b010e18e407780491532005c0d88086802f021c28287f90f6a1fc43fe8017098a012403d8aab0dfe0e1c1c6835b21e22a1c1af901b1dea00845468a9d04320d2c0458caa832312ac9124173811649ba043cf1f010d03867928ddc810f021c0248aa2816f120456a4049809206c4024807b01c2098c00b808706ca02dc5b1919110a60c543da8962816f021c3918169031e052c05b81c1165e05b40b588ed004a05642b48b80816f005c0438365016e0e143d58f510bda139c26f8df51345038602480e100f505b601180e708be2212070c173002e1c8c0b4808707020d940c8837b035e2c6c4768b6313461bbc378919103822cbc5ce8853037a05b4070807909861ed418a81fd15f20e14577917d136106460b98169010e063c0a581af11da268c0e08b2f02d600940ac8f01170105ce1b280170d7a3d2427383870f5a3c9480b80871719039634c89308093)) (q (ReplayFast.packedGroup 6 0x16740f182810602381c38c8e530bc24aec58a88012641025e70e8e4f04c64e9413a80759a2642442bf40599c9e387432c8214806b00cc6f6805d1c3a393c01a8059197a01d4578865b0c9e390c27a8e5080eb016465e8e4f1c3a084c02e803515c6372c14f80751c860fb4096817080eb084c03a83e70dde38ea03ac65b1619016602e8e1d006a393c109801700b201d472180791ca217bc1f08e3b012e344c0838663195200c204bc0751c86005c109803500f2394457182811c0e178404a8d3d085a046c23640958202341203ac0350426005c32d810d057e1e743a3807480b3393c70e8213006a016457140798c9e1f4202cc0531c3a393c6e5829700521b343be87830f161d245228071117239440868d3d0b42138c72140358422085c6e58cbd06020bfc1778e531ab238b434480790d9e01641f380351c7501e66ac8e530bb60f9c1f78e3b091a02da02ece1d1c9e19240a486cf00ba392434386810b3a15bc10c92ed0b7634f4401878b0f2201e42bb895d0196381c9bc8d1280f307d465e405d9c3a393c00b85cb04260164571805d197a0e643388e43077647ac14f8d13053600f420882b91a7a015c0558e2b012e02540a5831b117a01e21ddce431c3a393c1ed8d3d0d2a0ae202ec5cb00b2084c32487d11ca219c4721810d057e1e743c087bb0d9a171429e8dca80b331cc6388211042e372c65e8319007a1b8c36e809700b201720a4c6491c3a393c0a48e490d0e1a042ce8219077615dc0658d1304ea2b8c14d895d11fe34f22bbce1d0432393c00b8dcb04e62b8c14b895d1a7a13ae76588f8877719240a48e490b3a387410c8215197a393c2b783bb081b344c08380270d3d0eee70e8e490432393c2b7859d0c9216f419187eb1c0e4e9440c4215997a393c2b78e1d1b9609cc89286068293387472780170292084c10a8cbd0732168433892c51c8638ec20682b91a7a1ddc7278e1d042619c472185a1258a38ec1dd803d23be0c443388e431c9e16849628e3b081a005c57e43bb9c9e1bbc6e543999c9e38741098ae30c92005c3418e5107da4b4c69e812107b600f414f421584262b8c32480530fa239443388e43021a0afc3ce87990f021d1c3c886cd1b961f843d680711a26000c14084eb1c0d084e131827504e6344c3d08dca829338747278211042e372c65e82ff05de00f42c483011ab238b472981490aee084c67b8e43258a38ec20684810775084e6398c7107da1764385888d264e169204fcecb03e900ce0198e4f0426027c10a83990c660b1c57191770c0a17f457a46059a260b1c57180bf161d09e607c805300e1027e10980170066344c6f68e4f042a1c9c3d5892f1606027c65e882502721814724409f804e03e400b8b031602198c3a187450e9e1ee40188e3b1d76098c13c8e07013e20540608d3d0896049c7214727842600cc6898ded1c9e372c88d87830e920e6407c882d0cc7014c3ee43998f56085610980170066344c10a82cb05a62c6405f8afc842b393c0198d13042608546e587270c92344c6f68e4f197a009c1cc8e490ade18cc1648ae301721a7a319c01715cd0e66689867d0732390c0258109113238ea1ccc0170cfa1624721820102120b244c44215802e09dc57182cb0592262405d8afc8427393c6f680331a26085441782130436009c6e58e490b12362441080f90276048c7218d3d0822027402a8e510f5e381c137874c842b08540198ded073232f4331831302210e666898e4f0436392433e86731c86394402a8d3d1b120e84091831903bd08560198d131bda393c3d986331bda08541cc882f997a198c393439983d2086c724867d0ce61624721887f1ca2455402a83991a791ece0198d131bda393c3d98633904218cc416c663197918ce109821b1b9639243198e511b1204ec0918e4300aa34f2412c58903ce18cc2ed937b1c8639441f38e070c9a1cec71d4821925e0b723d9c0170066344c3d982cb05a62c6405f8b6e8f6737b43d9872719791ece00b821b1c9219f472181091b120e844e089c5137a1314811881e842b37b46e58213042a32f4724867d0ce6390c72880551a7a047c393cd8907421d9a2d5c6ad1db9132e84a86431e1e3f8c2d541bf82d206fa019c7b300661dec13e8e4f1ca2132c08c81331a7a390c84a84230c9a10dc5cc44cb84fa0b62019c7b300660464099812b1c9e37b47038d3d1c8632f439382c70996372c4418e490ade086c32b932c899709b426547279bda005c0958cbd1c9e1c9c6e5828923ba2c6438c834e8e4f084c57340338f66393c70387971bda02cc15082df04c60a246e580330426114665e81118ece3622019c01716062c044c4850f08a2044449d881500661df439341bb83be06ea3d9c7b30ef609f472880171042046409982d31a7a390c84a8423086e2dc2410c27d01991ece41088831c92005c412813302560b4c33f8cbd0f662b9a412c289019920864978e4f1bda381c6e5801704da2b9c5ba8b19042a0b2c724899d0cfa390c2268b6e8bdf162476b44fb8b42190c31f84fb0bde403476b45ab8b5610d240cc5e125751fa63f48e448d4f1a9c71f48119a76332413b8d2c900f1a3c41087348fd337141368e008fcf2e244cf844717191a9e6ff826d1b8517d60f48f8f0d4e0bbc23d43378026002c04b42618bea0cdc13047d98fce1f62319c5891da9) (ReplayFast.packedGroup 6 0x5c7278e1d1ca2193c5bb8e4f000a3874728864f006e083c6e58273002e00043408237197a3ba436640379b96393c0028e1d04e600040368ae3053e00dc70e91811ca2193c57840379c9e38742bd8273230239443278017006d01b66e5806d1c3900de340868325a2156c38e8d3d1c7632f40808036800b372c0028e4f000602443bd8d13000208bc65e820f016d024600082311c92393c72885df0c9605dc04882c1059a04420bbc001046239247278e510c96083c001817702fa1d64689417d9ca2192c00b827d019a425408c81331a7a390c21b8423180505de00b82d1058a033403c8b18800b24bc0024111819a01e613b8d12800b005c573800103ba45c468c40039c9e0004001800500f2387432c8e490456077203cc005000619247278001044a077472486571c8624bc1128bc705b900160018e071c9e00046e5826d000a387414b86591c9208d4571821d22da32f2002cdcb0006393c0008005041e08c41178e49197a192c728807905820b340668d13016f085405b40799b960004002822f1c0e393c136801716320a74161871116e900164978e071c9e372c13680030c92005c0008b19053a01e458080051ca2458c16e8133045a390a002c26d000901e600b8e071c9e372c1368b19053a000403c8e5122c6077468c40799c0e393c6e5826d00060004002c64b0c9a3924721871d03ee32f2001c001000a089c002820f0006393c70385e1002e00046e5826d0af6024470e80cb00f23942065c2b70f3a1e643c087910a2d01e6119820f197a01e405bc1a11a7902563ce87811bc10246107822f05820b341678cbd132a3d9c3df40059c0e005c72780010122001470e93a5016e0a6c0888de91a7a22a406587911c921e6415b82bb044603e465e80951b11044600280011c9e381c0488e1d274a02dc14d80171ca2032c724856f0b36044415b87b50f39044670e8c7318e200041118cbd0222016c0bb817e82230004330837c8197077400040b79d762b8c71d80b70f4215fc7248553044645cc65e40b78e76344a048ce4f1c0e00046e5826d000a387414b8ae300db087410f8cbd22da3922002c92f0007005c0008003041e0014112822b045238749d28cbd163201e414d8d3d00da23a43438e43021a19944df406d8d0206d2002c0031c9e381c00b80011b9609b458c829d052e08bc16282c30e22304a001ce07002e393c00080b700da38749d28b190536000c6f48d3d11521e443cc82b7057604040828cbd0772390a001c06d002e4e9458c829b1c3a381c7278e51012203e415d879d0f321d1c3c8913d1152000c0028d3d022a01bc65e4091802e000405b806d274a2c640488e1d18e631c44df8d8903be1d9c0ba817d197a16c40808ed11a79024614d8c7318e21a0434185a70b1245ac2e180911d2901b60009181016e381c000917d1a7a06d400b8e4f0196344c1378b19059601b422840cb91060a2433f813305a902de00b800116ee005c7038e4f1b9609b458c8297053a0b2c74a8204813f46048e68812812b05ec5a0406d81f6016201ac26304b9000601a830f000100d600b8ded1c9e0004107806d1c9200d470e8659012a344c13a8b19053e08fc00b8cbd020e0afc2d4879c812b01b47248e4f006a387432c80171bda00041078095013e02dc14092930b9203e459f8d3c816f393c70e86590ade381c9d280b6813f02540368e491c9e00d470e8659002e37b4000820f1b9609cc2758d3d022a044204ac06d1c9200d46f68001041e32f412683231c9e387432c8017274a027a01ac001048a000465e8239006a344c0368e49002e37b47278001041e372c13b911b16321e1416282c3053a1d043f582150d6234f472180cb1ca2192c1d380bb006500d603680171c9e000401a812b047600e474f8dcb1c0e09b42b48b18806b39242b78ded041e00d414480431e0634f404a86572596390a04ac59d265a16f470388030ef61e2c8028e50806b32f47248ded041e372c04a864b0cae3944721877b0db6381c01a8d3c812b06d416882c5019901e670e80171c9e381c9d285e1012901b600b82b91c3a393c0368d1304ea000458c8241053d01b615c8e1d1c9e000403686490c9e196c7288e430482156c71d85a11c3a005c7278001041e372c13981e116321dfc14b879b09c634f415a8d8901f2137c0ef406d8482393c6f68e1d066234f400b820f1b9609cc58c829700da092c65e406d8af609cc00b802900f23af4728810d1c8619c40364331802e083c1988dcb048632f43c981011c0e0af43ce873d148a1c0c7284331802e09cc2bd82b70f3a1e046eb81e1197a21d471d42b9848e000210ad11b03eb1e0c0f1c749228100d6136803482933b6452241218f9e35d2065c4e51c55025e36691230d6101b62d084e280bb00a403686cc80b3005c4ce4035902a1df43664033802e26fa000c0331c9e37b470e805d006a392432c821900b2000401e809715c6032c689829b02921dcc69e895d0242394431c83308293387410c8d131c9e1964721810b1a0626343bb8d3c81973874724821915c6393c32c80010ade0a0470380b78bc216da04bc0331bda017401a8e4900b238747278001007a098c9d282750402424468940019c3a086472786591b9609cc00040599c3a086472786590ade167465e8059012e103410c8ae300a6393c32c88c70ade))) (q (q (ReplayFast.packedGroup 6 0x1862051ce07014209f2027ce1d197a34f40808051041e006400b8001009e37b411580a31c8602543fb8141019726fc4de844b137102566e58e1d0202005c703888f1a0a0ad42a680948147000470e801701463a243fb84211a262cb411440a39b96387400b8f1d111e156c15a8e3b267a1e72027c0011c3a32f469e810100a2083c02780910146168400085e51c3a005c70380cb04c6223c30b81e90221032e101854f1a09013e70e80010bca32f40808051041e092c02780a39e0a018600b800104c60a1c1418203056a344c6e5854b25161e72027c20f04ba01d200cc92f003100de08180fb1c861d946894005800a0002015c0010eca344c13581f51b5d006665e80170002387400c864900c200ac10e82231b963924440866b0cee344c7288e43009e00dc69e81f71c0e33942f1916f194d00de324801700a2027421180df0eae1d443e98799057602fc229402b80c200ac01b80610032192470e8cbd002e000408080a31ca204c415e879d0e8e032c724846b05ca0a0c75d40cb80a2000433b826d1c85028e08080510c92005c000866d1c860b0413640618032192470e8cbd002e000410782bf0342394403080f9020e04346898e430c62033433b8e3b04c60a1c1498e490ae6381c0658dca80c30684728802b057e018410780190c92387465e80170002094472486850b360ae400b85e318a60af468987990146046c3fd862d01e1068615f81a100550afe10780190c9238740158cbd002e34f408082be85cb372c01488b885831d243cf82bc857f0af43ce8747117200a41138dca803300ac187917d061e387465e80191c92088c0158017000234f408091811ca2194c23582bd0b1a1e743c0813105030a0400041319c3a0004703813118a6220468942b99c0e0ade8f081f704c6027c6e542818bd6216430c86c71b9509c66898263045302745ab8ede80eb387400b80011c0e028406f87510f320ad494a888e803300ac6398c710002169c2c18019041e170c2ea40198056169c65e801900ea08a47688251846a00aa114ce1d1ca2390c32a80010b06169c69e8423046a2c4474685d680eb169c03a8d3d046a3b4203ac0191ca200042c185a71c3a005c08082350bae084c3a4879f056a098c03a88810c3217ac098ce1d002e381c4478ec88033000411a8018805732f40008ded005604c4169866f0cf60b3c33c8e511c86392410d82711a7a36fc70382510452344a138c103130d04c601586491bda32f400b8e1d042e0a041388e510d0a29143e8878b04c61e6415e81070262344a138cded197a00ac70e82811c92167410b864900a6005c000866d1c86043459f8d3d04e2080a140c217002e000433586771ca208cc721425184360004282894104a2372c13180bf1d761ec213ec0df04bb1084234402b925e00aa114c00102321d720f1c0010eca344c7dc81e30f1900ae1878ded197a005c70e821704ba08a4728859f148a08cc3c4878d0f1e390c3bf87490fd600ac72486530fa209f42b690a28057387410b8053002e00042c1827d040603e4015427d84c62c2c03ac075000108a66f6830f04ba32f470e821700a6005c00082291c921674138827d1c86043432e82bf1be609b213ec21700a6005c10180f92225080e76d820284e3098c7f1888f19ba3392114ce1d042e014c00b80010b0608a4721810d045e23ac136c0010da201c468980291102372a12eccbd1c3a085c00b80011a7a04041368e490b0609747288a4504661e343c58e430e921e6410982b50bae09be131894880eb346c03a8b2c84db387465e8101042e005c00088f90f1a1e2c3a48799056a156465e91411a25097600085e51a7a387465e858322ba3b942d0824b0c82024426a85e507a210d48298bd107e638cc0c986a9189647aa125c101042e005c00082130e921e7c15a823784c63c12119c10d029108be000822d84c6414a015c00108de0f8471d802b00e2041c6c48d130fee4e0c703829321c6372a114c5e5085a4132002c0050c3508562c19332829319540a4421387c222e40158e3a83ef0a0c8f041eb830e4ea20f0ce79019900668b580190b4e3c242c185d709aa07ac2f284771e423e3c96341939e5238ca0bfc5eb0506163c529417d9a6209ac69641118b1e04442b54177984e30a2088d2210685034660e84a6816f02648ef84d5007e0fc204fc57500523af2048c3ad075e0ef202ec5eb00ba205a03ac2830bd6294a036cc5b18c609c4621405d8df2064a02dccd31a0e1204688404f8fb232c467d81091c29001672f800509de13fc06840058c3217a472f40039ae23362000c001000a089c00091810002000c01bd17d1a79000e0028003000200dc1c78e4f0002000c0028b511c3a39443278017006e016c13182811a2603f415d879d0f46013c04f8e3506020bfc17783111ca6356471682e506d629fa02dcb511c3a005c2ae8ebb1a7a38ec03a85790c9e09d407e88fd1da60aea027ce4f16a23874728864f002e1a0434192d1042645b469e8cbd02020aec3ce879b0e7a1ffc34683230e424df201bd18116a2387400b8e4f1ca2193c5bb8e4f16a23874728864f002e1a0434192d1042634f458c82811a2603f415d879d0f361cf43ff916d197a1cdc3464005806e0c3c01b820f1b96393c0028e1d04e600040368f550342013c02d8d3d197a040402e406d800a) (ReplayFast.packedGroup 6 0x1fd401389a88143005c4ce8027804e0d940138311004e028407c8351019a298405d8cdf01c2009c050834506a2298450181c90396253c93a41679a964c8c6cd40e18142009c0708e0f187a383c61780bb03a2134c07c834506a22f7c066873f18822b849a08167186a0e449af9135175d0386050802706a62a02050c0270622009c1a980e1143e009c07c8351019a028454286990312284a050c0f9004e0d4406680e10176287c0fb80f9004e0d44066834519be072c1c980a11a2907de34c873f031302f412e40e1804e0d4c5328b8b004e038435e834514c61a648648a2e81c3009c4f48351039603e40668e1b0e7d009e0d8807b09a6005c0138bff01c23fd43d48ac92682302422a8bf281c32ffc60d80e118223a5c89d81c515924d04604845b1082305a070cc1b0d322ffc05d8c1b17fe09c41c48ac90696061458c832d24c5009e03d8027203201ec0138017069a0d5c58c84d30f523fd406a80e103124d5455c4189a05a11541099341030a39f45de40e197760c1c0708220804f0eac03d8017004e09b405d80f916f609c40c481f7155909c625681c50056327466f426d97762ff46358b8a804f005c03d80f906962c6419f80cd19be071418e802704da061480b8771108a1c1c5bd426d96322b1c26c825c804f2ff40138aba84bb18046928d2104a7158c38a4251802e2dba126c0171831092e00b8c06846b005c563423385fa226a117c01717d908ae27f933e84530eac50f4213957a2afc5618511042508865ff8bfb20522eea109c3ff0c4a0aaa101c6f1065107de35e818503ee43241c589ad01762eea0fbc6cf0e0a1a641c689a1171602ec0c440e181c2212a0fac83d177617ec24541118c92044442f81f482230684088819883eb005c28d82f883c7005c55f41a1802e26b20ccc0171301064e00b8ab88303005c4db416786da336a0a4c3510e7d04c628d8a4915aa10142389231081241fa017c02f033d046e4f2852b149100be0cc8515005d0086367802082231b3c82b885f13961a647e68ad481bf061c70c40dd88be0012065c5552251030664a8d790442356a043c0871495028e1b68a9a814328e41b689f0813f0dac7db4095869a2d6a017c02f15a9024654b89e480eb17ec1b340618a562ae2027c105021631fa01bc109198d00ae17d8180804f1a641ae40058a26480a000c04f0002001400c875b05b90006002804f00320b5c65e802b1c8600dc724804f1a7a009c02880050002098c1458dcb1a32181c8c2826c806f01847288cbd009e001400c82d700020a4401b8d1280c300ac7218cbd009e34f401380050032005c06585a100023b948ae85e50b06024400b84fb0c821b148d18c6111be064a015ccbd009e000469e8027000a006400b802b178e013a01bc00104fe0a2c70381dd0c06372a015c2df13120a2c1f44005809e006465e8017000a03e40138d3d00c200ac7218beb02120fd48a78d128057013c00080050032005c3b28d1301762dba013c037000100160278019000200146df8e07004e08946e5807500b1009e6f6802b1c8632f40298005041e013c00c801700021d6c4df89bd05b6112c13182911a26141401380c1241a1f7203ac0170586046424f8b18805732f4029804f000200146df8e070eca049c689802b12863922015c017003200043b28d13041e32f411e8dcb136e09ac1f092ad1c7500160278019002e34f403a8ded0462392404a8e51000a390c328842317da3a346014005812a013c03a8ded046239241128dcb0aea34f4000802b1c0e09fc5e38004812b013c03a8ded044a372c65e80291a7a014410780010bca16b43208421012a381c050807118ea1d0a04ac27f101d00ae027820f005632f203accbd1a7a0144107804f00c2392403a8e51200a078c3c68e430e921d5421187cd00e101d669e804f003232f400b800100ea381c13f877b1632344c05f88b51c76163420140758b3a01440008eb10f0e1e3468981670e92372c014807080c3091c027c04f1c3a006465e801700c239241118ae680c3013c0ee8cbd1c3a37b410b8019002e2b9c027c019009e03e46c4831503bd013e027820f1c3a32f400b800100ea390c0308e490cba0adc04a80751c8638740308e490cba083c65e8017044e372c447809e812b000403080751c863874724865d0032005c65e8bed07ea16341078ded049a08cc728822f163202541418e0680c308d4000858300ea390c1078e1d003232f400b8ded00a608cc728822f163202540308e06812b014c00b8001056a080c3ce87990a96153c3c087911bc2466c6e582931a2501d602780190e3e0162027c04f1c92387465e8d3d020201441078019002e000403a8e510ca611ac2cd8c13057a16343ce87990f021e443a887fb0502381c2f180a104a618ac80e80dc80eb025470e8cbd1a7a0404028820f002e000403a8e890fee203c210827080eb16b400085e51c3a0404028820f0d5e01d204ac04f1c92387465e8d3d020201441078017000237b41fd8b3f0b3a194c101822d1ca1013e69e820f1c3a006465e8017009e3944051822b012a390c32a8b76812b000404a85eb0b06037c143861881bf38740808051002e344c5968edf04521e742108747042611a2051ce1d1a7a39440008583197a040402880171bda40140a4859f0f1a390c10187490eaa098c10980a30bd6)) (q (ReplayFast.packedGroup 6 0x67c58c8409069641fc0d040b7810e01040d1802b002e2fe45fe8699262e26e41568b1906960442043c0410346005c043851f122228f2043c51508fa01040c286cf0056005c0fb80e10d32291c04387091076210c3b787db24c6067c58c8131069628aa020c6cf0056010403ac3ab15a9010600b804100ea035405b8ab881ab005c02089e500eb4ad40e440418a2a00ac00b804115862aec0cc80750a3e0d341ab8aad0e7e37743b687c721be064c1ff825c80eb005c55d85150e6608d2020c02b004e01ec7fa801716f606d46c6801703e900ae0208149004e005c015823304da172c48c402b802e2de400b804116320d5c1a5802724a2008c01581a301aa134c224825101e201d428e815d267624d48f7800f0dc103c6013802b002e010458c835706960354128844924a203c45f3801704a503c6013802b002e010458c835706960354128824b0d3211f422484d3034649442308faf09e245ec0799223118a0de425b86c91a7e1ae42e391ce81ab068c20e9251002e403c50f8471098607dc5258a4114561a641ff86eb20fe0352015c01700822c641ab841d0696009c928825101e211240158235157a2ab41c38199088606440f1815d1526349c1d890408323061c1ff852708e200cc7e4402b889200aa078c22904a2005c0208b1906ae10741a5802724a211c423e84c3149629042028a2b0a4e0ffc375803301ab1da43ea883b09061c3c2098d2680574b8c230802a8083010406a8edd08e20d1410980bf04c6009c92881eb01e2286426981d108921524066843d032218045bf81850a324d049b886eb135d06460139251220e03cc1a99261198903c6883831113cd03560208353068a0884013404184c6009c00b804101aa0d648168d6d17dd03560208213017e098c0139251002e0d3407884491b1a0334079917b01aa092c3008ccd03221bec1194191802e0b8c4e040f1802e21f41368a4881ab005c44e826d15890106131804106b2009c8168213017e1464928801701aa068c0c281910892067c3b489cb01e2094e9a089b681e3415c5de40d5a05a005c50b8ff51571010610980bf04c6009c9288017069a03c402081a301aa1124066825280eb005c03a40d584e2290a020c213069a03c401386ff017e098c92880170a5a099406a89e503c6134c224851d0082094e079917b19a103c601386cf017e098c928801708fa03c40d1824b0c021a6403d8449019a03cc8bd8ccd04a6333a125d251002e092c52593410892270a078c26324a2099406a8abd13ca11240c980cd033203cc8bd846101e103566c68f3b0b9a1914520896b01a6188422180d484cb08d46c68a4a8427094413d821304ca0cd4432826c84cb298422489d0842709441a2827b0426009c883827d04ca426c1974213804e49440118bcb120e084a13ec02724a2008c56988a5042509ee1328251068a09ec76e827d0d32327c1888a2e84fb09440139107153d09ee1288345004e0994382822184c63a5c89d84c70a3a0c149c1839f07260882138c51d1b42403a136c02724a2008c109c213046509961288353172109767548abc845f0d5439f422184421cd4403891b0dfa187413242218cda367413240f18886332a015c02724a212b4015805701e20c5496141918a3e064480842139e5a0bf41768b5883d70e7487e40338dd600ca06ac63d19464432050c3631a4100ce0c387e2804f009c1898027002e00cc8c980a101aa118c5f940d5802e028406a8ac917fe00cc28f89c5268230247548bf281ab005c05080331fea2932050c03303d6147c6f180a101aa005c1ab8b1903ee2ae40c292631f621da20fbc017147d07ae013803301aa018479940a181aa00cc28f80a11221035606a81c9802e2db206ac0270066147c754902d167a3fd48c9843d002e3ff41ab83ab163203540e481f7181626846008bbf0bfe0ffc0f541f78a52005c23881f7137606841ff81870de242f471141f788e214a400b8a4114560ffc0c386f1217a37720e4c01713722fe45fa8bbb0c4a1bc41b58ddd0d821cb43b44033806603ba05bc463268501d61af89a08067009c18c8017004e00cc05b8a4b13ca28fc5238f9700e902de00b80b7039228f205bc01713ca25ac9aa8a3e806702dc01984e1256a07dc00b8bf10dd208bc03a883b04f62f9a0fbc01717c900ce00b8a4b12d628fc5238b4b14560d2c0668032816f005c51e802707564be426884610b960c5c17e89550b7e12dc1f883f9007e239405b83cb0cfe3a3c32341c989a24be49a7900f08ce4a742e58955096e0fc488288e5026a48f20c5c45b131613442e5817b1e89028618c802680c30c640ea40339632186c1a79210804f0184013803301b60c4452b402780c20d4c019802713b200cc01389db0dd22744030834506a226cc32f899680c306c4019c017004e01841a9851f006627149588bf2806701841a980270066147c6f1807a80671af41ab873f069a0d4c00b89b903420cfc28c86f10302147c8168ea9006631e44dd4061814201840c580db0622296a0c5c0610142005c52681cf22062fca030c0a100c21dac76e87f500c206261888a2680c3028403087f50452073c224913b15a9018600b89271252028407081cf2686440c030818b0055038600b8a4a8143009c050834506a203844ee89b5133235144e940e1804e03841d589a081c3) (ReplayFast.packedGroup 6 0x143405b40d181a205da0b9c22307d5054e2b783e482a3135c0b94131805620aa08dc02b219d0446015868a81cb009c43540e180563bb206fc02b0615036e0139036819b00ac63940b584361a7a051c34911850256540919d13fd021e15889f4809345f4102816f205d00b61d1802b804e00b40158353032d00b600b802b06a60254015835306ae2c64016901906322dbc7118f250fde39bc6f7402d80560d4c50b402b805a009c5d5802b009200b45dc4049802e00b40518087005a01245e1915704990126188804881470d145bd408786320126513802d805a009c0158bad014600b41a88b1b010e061c3748027009102c60c3851b06d61ba480f884b1e4a1e9c7a090171a4e080c414870d016a4332051c02d02a502468958e1e805b005c015802d16fa0c4400b802b01220d140168a4c81230384016ca97002e033400b802d01460c445ad402d802e02c41a2802d012103361a2802d153502c605180b101b62d6a058c0a3005a02c45ad831312d2278c51b8185019902c6016802701be02c41a281d90235036e1a88b16805b005c0728345005a036a072c02d01c3028c0158b6a805b3e2c070834506962c64374850d005a02dc3008b6e805b03841a2802d16f103860518b5b062202c60518a14805b00b4374850d01620d2c1a28b1901be4e2c1d881a701c1037e06f80b081c30d145b740df868a285a058c0a306262d6a016c0e1016200b41a583451632037c4d08c0d01ca2e2a06fc3450dd2130406f869916f100b605880e10dd2028c0888a2b005a26b2088c6e9014614341a88edd098204440b481c31cde037c3f786991e8204c459a411189821ba406f8699146d02c607086e902220d2c1a28b1902a202c497e835b1b1e212c7a08be9000a2fba0a8c6e9004e287c4998e6f01be1fbc34c8e5717f5044607086e9014604445e0838d1e5d044605183511dba1ba428681ab166a39bc0c6886c81c30c6405183131456290c1a58b1901c239ba051c0170056060c5be801703063ce40888199158a028c7d04111830606640888187029213144e0935917f50446015818303260c840e080b102a204440c841998632064e00b8a1703070c440c1819306a200ac594419383060c4c1a8850d106e28420c1c32104c60d641888182826304c494d418d838e0e3c0c641838056060c514418d84c606320c8cc59249104c6131813083071b041b58fa310963d048e58a1a82bf005c5604153804e065a0a8c2e706f613cc788413199664c9206dc02b16f900b65e084c501be1a440a8838c8057005c01680db063600aa088c4c117d100b60158319005903c60f781ed076e2402015ca17062600aa06fc50d1ce500b65bc8017004e1b3c06d8b75002e00b2058c2fb1e0100b636780db16f6005c08886cf01b6037c58c834b02be493c3f78f250fda1e94286852516b6231437581871ebe207493381311656349c0788e8303ca0ca405b8abf113a227c34886930d2e02cc01682e102a6093c2f085f90be60d845ac876109de2b0c2a885f7059602c42cc856a82bf2c641a58b5b1ebe2792088c1110d9e036c06f8b1906962d6a0a8d36507620f0c5dd41118d9e036c06f81110a1a493c3f687ef1e4a2cac0c3819f005a1e9440e86910dd602dc93384c502a20d6c7418763065105465b9850d1e4a13340c18f11038205265b788b300b104c61d484730065044636780db142d03c692787ef1e4a1fb44e59057070e349a06fc01701be036c5bd40e5a49e1fbc3e2850d0c0202f4226906d016d037e00b80db01be2de205fc601017e146c29b87ef0f8a3d0492140df81be131406d8017107203863f78e5716dd037e00b80db004e2dd206dc3110055035626290971071033628d8dbd249d01d60af804189920efa015c3511406289c0158345142a0d1403a80cd144a0bf417d86bf0fae01044f040cd838e278c0c386eb24ea27a203ac345142a01d47af8a24816f1ef492740a1a64a365a020cedd208e3df47ba402f91da020a015c351068a009c020802b164e28345088a0512ca1314459402b808214641a28027017e028451b8a77150225d445981870dd61494226860100561244931937114ae1da40178a688143010428c8345004e028453c8977147213142268b531c45028605080271a8a28ca015c0270e4a0d140158a75262628d2050d24f1cae1fba043c027068a2d8a020c3510082282203bc4c902a101064b68345004e010203ac027144101064438a5d14c228bc7018a62805f00cc1fe81f28057146c0158df70fde3c947a08da68057009c1a280df1465009e0178313005e0d4c015802f004e0d4402083110c36036c39f8a5503a6107a020cb8f172200bc013876b1dba0d4406d802b0d321b0c020802b005e0d4430d802701b61dac733902b062a2c247314041805e009c06d8a4e804f009c017852d0082147c379834906aa0e7412d822f0a8a01dc252833b263501060178311005e0d94020802f06a20334015861b140602fc0504041805e0d441a28edd14c2298c5178a09263a0392017c07b063206c401586cf00ea01040c286cf0056005c28a808709a602dc28f83570f52378c39f843d067e00bc3b687c716de2ddc2ff841b07fe2dc47548b6c816f021c0209317016e06dc34c84c30a2a010401581b50bf62104384883b10861dbc3ed84830a2a11c40c2801724c6)))) (q (q (q (ReplayFast.packedGroup 6 0xe946228f0700ed02de14a829f04ae185204aca97145101364428125009902063529138806700cc0408311012a03540198313150102565b4803381d603a404a802b249e1fbc7928d270a4a1fb437580b70066035a04ac0e9012903ae0028a9901d30c4401581850626001428785350a4a28543758d89003231bc0eb81370252390c68980e90822101c87c40e99ebe298206bc005153d02560028313154d01061888a28802b005448b4007862200ac0038535000a03e47144007800e00961888966800f0254189804100223b7473787f10ffa001c79a83110d7628948618a26800f0c440038edd004a28a204ac31100820c4c06b8edd1cde1fc43fe84c1061e289404a8a7f25ce234434c8a7c812b143c35f919d21862804973809481af001c0128edc817f00ac12f40078622001a020c311142a0c440204081800a2aa2020c0071dba425c7374025898242aa003c9e1000b01ec00384cd0356046c0b280172032057400280f10292009431b8f790392115c20081f310fe3ed42778934804b01ec0039019000a052497281650a6a3d4c06981e5103e1fb43e586ff06ee00940c38447093a0c543fc875f021d00960b2800700f64064002853502924b947a980d300564bbc00b815d038627044e189bb098a207c3f687f10f961ff44db89b911a210fc05f910d0d222c64310807712ae095c6aa8f78800f00940d5811b02ca005c00380f106fe0522012c02502ca052429a807b000a4b947a980d3002e0c540f2881f0fe21fe43fe875f00822e2c0c98afe8083052403d800502ca14d49728f5301a6009402081ab0c6e3de400b831503ca207c3f887fd0d76035a020c165002e2dcc03d831502ca052429a807b000a4b947a9808103ca207c3f887fd0fda1f2c262802501a61bfc1bb80170082127406bc0d721862c1206bc81f0ff21d7c3f887fd002e0594861819317f902060f2881f0fe21ff4262802502ca005c2268447171601069328c06804b05940a4807b000a4b940e18017138226844e184c5103e1a6485a400782b2001c03d81d909ae05240c785330346010437c8ce107fa0094290850f0926113405d87ef0f8a105c1d887e50911001e0b2801716e601ec0ec80070102148c01281a31cde1fe43af87f10ffa1fb47a8814902d2059400b8ae703862de435e819301a63f6481786211ed5020673787f10ffa130403d8165002e2ddc0e18b79062a49fc573402582ca0942003c165002e2dcc01281c3034639bc3f787c50fda3d443f884c108e207640a4807b02d20594292801716e22dbc46e88e116f2126c35e83b3076a020406980d7205e0d6c2f6872b09ce1bb441f814f000d02060b2801716de1fbc3e28b7109360ec43fc875f0fda1f2c03d84d7084e043c1e68e20804b068c07c814902ca143c00b8b7116de0a8c5bb81a9004901362b085650c7e1b5a020c723000b059400b88df0009001e3148006804b130429a84290c4a111406990e706b60692002c16501de059400b8b7b0292001404080f90a6a05940e1807b03623e841ad81a501a607640aa80eb01d213340b485330056052c0ae91f9004a01041fb804c82ab493c3fc875f0d7a059403d8315021f143c00b8b7116de2b9c22380bb1fda043c1118da8800b070c0b2801716f6059437481b1249e1fbc7a080050379020600b816502da01ec0aa8149133a063c0b481c1165e02040b5814b004905560b2807b002e05b40d089c502aa2fca0d0c1ef0342059403d8017034e06b40aa89c2835b059403d8017214a06b20d0c11b02ca01ec0aa81a083df059400b8b7b002e059408d8b5b00f606b48528be8835b267497e835b1b1d069e0b281bc830f0594181415982ca03ba0a4c01702ca2d6c08dc1e50292046c03d9019098a059400b8b6f116606da0a4c165002e046c03d9019034e270c0f284c50291046e0f281a70356059428780170236007400781e903da218448f9267103e249c3f78f250056377458c861101920a7208dc1e5098a06ac0b2850f002e061c0d6881f0fde1fc479287fd1bba2c640ac8c7d02361a4435181ee82b305640f241ad830e079426281a70356059400b89b9103e1fbc3f88f250ffa388c0d68b18830f07940d3818702ca0abc93381b683df13a479186bb0da9068e00b8165034e26720acc165002e455c5be415581163c0426b816903822cbc18a815902aa068a0d8c165036107ae0158e4283b3005c0b28b6c8357059400b8b7703ca01ec0d581650a1e005c18a81eb03b237dc3f887fd098a406a0f5d19d131107662dc8ae6835701ec0f58165002e3c0418a815902aa06aa0d1c1a303b106ae0b481c10356008c0458b2f09ae068c46f81d883d701ec0b281e500560c5436780170bb6392457d8bec83cb059400b81c316f1078e777829e83b300947758f5c83870c6403d41ab81ce4daa0d3c07b005638120d1c53322fa208c8f84165862201ea003c627000e05941e784a2833f00ac6c4407f9d8601fa019cc6f081600ca0b6c16d10c501ee0c6807a833300ac2aa81ff0c1e3dfa0cbc02b06e2283c37f841525de3cd434782f305e2095425584f7091a183c03b88ba832702ec22684c51cc23bd4087418d80560c3c189818c83230dd40e39350831b14d400c91711bda143c51284c50a720c9c3f887fd152227d20c1c21913e905de51b919d13ed00ce28d8032816f) (ReplayFast.packedGroup 6 0x43f45a7812112cd013600e800f019247aa019c311142a0c4402683970066441c4f040338dd60c44013820f06d2384402f8edd01aa00ca02fc02718da14b410784c71d2e1de48f88de5042e32e41f18b4e809b1bac013913b1dba083c01980d51ae900ce4b989750b72037200fc797003d00be1b5830c803f00ac8e980130066007c13181990c9200bc5b18bab134602c45d6402f835e00ba019c0130065007e009801f006600ec1cd40239af205545d4401f802600cc01d83268027004c032830f13e9004e1898023003e004c00882c70df20c3c1a3847f0602013428f81d30bba442496a83a3204a151c2ed860b094a098414a812d00f9013600f8013061e008c17983010d460b1c02f8011058e1be4973834707463f0c72c80bf009a07c4034801880fb03040ac8c930446358a032c013039a3a12011c311003e0d1c0118f870a42147c38c839700260c3c074806505de0a0c05140659dba0b1c032917103ba081409e88cd189605a2032c2c71061008e1898347003e019438c8f8722660a0c7e185211c66004c00892e7009a074c50786f9061e02fc17482f11cf203a476e804d03a60b1c1a3802300d345c409b811d00d2176c2be83d701a1008e05681dd040a0024624863b004603ba034c08500fa035a032c11b0027007c1a38013072a0b240a782f30d660ce4201938680270c4c188847f003e1be418780130a3e3e1c07086a305e60c04032839721ae2d3c64d89f880cb083445392e701e2147c7c3869125aa1be41a38e59067a07c427e8065120a38d2032c3a30bf23b74032918122e207748be820b23e210ec267853f1392397471282231981019628f927b015a133c75483d30f52190c21e81e70b661aec4b3816b09861b544198fe71446021c8f440138026007c37c830f01c203a202fc397106245c464d40138026007c024c6b50622001c510401386260c4423f801f0df20c3c1a3869b1f0e38cc38c80e109da004c8c0917103ba08148be91f10012397c94b84da8027007c00983470e320e5c03482ef1061004e00f86f910d2007c37c83470026063c19e82ef05e20c3c02483111dba1a6c38c8157031a00ee4d182b1174d004e1a3801f0df2004c5078313062211fc973830f03ae376401d813101e201fc72c833905060a1c06f8fcf00be081c8c0917103ba45f403285af238a397c0ac842f01a2358202fc47524f613241ea9385016e47d4087805e816f49ec0eb80b705ea0f8c43a8d6b086a1f9c22787c8816f269c4d189ab21b625f203fc52105e20bbc406848f23b649ec17b807e80773b741a3831103ae007c01d90631f860bc4177829f03c60114356403b803e0c441a386f900260c3c309803b0672137417780ea8077007c309831103ae1be405f834700260c3c14180eb02c2233401d80b7000e268a075cedd03ae03ac8b881dd040a252c0b440eb83ae4b02056c0ad01d6377c1c0416b94c225d453481b913dd055e07588e50c75053e1a38f8723ce1c62087c19b101501a605182831061007e034801f03960d1c1b88c2b0745025626791a680d301a418889e080d3062400f8069068e0b1c0e98c5f06220252034c31300d103be6618cbf09023242056c0eb194a08446574069803e3a140e88069015a2782075ccb51bbe36e206ac087144501a600f8e8503a20c3c1a38397141e0e8437f903d0e6a43c400986cb0d9201a428180830c5e18240ff829f0566444476e89f510164a449a48a27144a1a642ab40699d0a0e5c1a3801f03a20c3c1d089f5207a12ac37f87350d9603ac36484b7097602fc00990f1141e03547de84550132176c034880b05de07f40d7815681d73a6c32083390bca3afa06aca0f0a8221c427784f31f8644cc14682ef1d3610d48fa88db101502de0768e6905e902b604a8a26804708741118dd0803f007c0118f7b1441008e002801f803e008c1898311003e02b45dc8aa921b62a02056c31101de2782011caa3064a2eb200fc30f068e0dcc37f8f370046004c075818f082a053c0568285109e0bcc17882ef003e065c06a80b681d70dcc81e86cb096e12ac37f873500460d1c79b830f21e2007c08782c70746073407580d502d605b440589fc82db04740948137052a3a6c21a84ef1a8105ae17f830105de3f0c7ba410f8622075c74240ad800a2c4a00fc0231e6e001c5d44013803e004c005801b01ad008e1b986ff0a62008c087818f0e6a40f42e684b1015905a66a381598182087c10e8c9882ab16e45d3410f80463b741b9830f062203ac074903d0d76043c0038ba6821f28842848cf481d3001c5774023868e0dcc37f80e9082a02fc17982f105de008c0a7903d095612340cb92ef04aa043a0a7c3a1090902de1a3880b169e1324087848c80470d1c977825706e6283c0e38191058e12547ca8499004619040b785531c2602da074c311061e03ac18780e8824b27ac4f690c713bd046e16383470745035679b837301aa176a074cf371442143c074410f821e0f0402280b6821f03240f1858d016d03c625a888481df0c440158033061e0c4c04a83730dfe43c481e86bb144a131492787f10ffa1b6419381831bd903ae164802b06e61bfc28190f1207a473450780bf074612ec25b86cb0d9213a40eb860903fe0a7c08b81290d4103a64fa8a25233a288a06bca0f23ad03562648313061e00ac62285530b0a)) (q (ReplayFast.packedGroup 6 0xc0402d851d1f5e264a02dc061000e287c2ca82ff00b5039628f8007004e14b40d686df08f20172057c0f92631026e01a800680c3346c07e40379196046a00ac433087206cc72c4013802a00dc00b801300c2062c5bc4061806e0722009c037015e005c5bd8037002e49445be80131535005600b803703aa116c00a806101361524055c4ef204d018605591f523762db2027c4a90a9100de00a845b004e001c0cd81ab09520f649af87a90fe610dc2f883a126321a1c090858f1659005622d8015000e066c0d584a907b21ea43f984370be219cc01b8589061e070a00ac45b002a19cc100809b015613bc6af4015815e116c9288027002a00dc02780ab237a01046438212809f116c02782110869013e00b925116fa005c54d8017015e0f44086862117e21ba40ad4037840a081a00ac01708b64a4c00a819b031e06ac1ec83d10fe600dc4db401581ca116c0f6815700c200f402780151d1e1f8200ace8d002a1b92030d293002e116c01b899c809f01844c54037806e3304027810481cb090422d80ab01da018c81a9055237a47d40ac858903da080c07280eb0d0503962c4855f0e0203940a14203899e035c8d382030c3d084e6af821189de026e2a0809b0a8d04160828c8c821b116c1004037821a00da106cd75070a3362103c0272632232a102c5eb0b060482101c1d50d4a3ffa100c439086e12a485740d581aa0d02027c04f18ee33020ffcdf119e107f666f8d9704ea35f2027cc77009d03ae2d080ea83f3069c0a041f796fa2a6c54b8b7a83eb2e2c4d0844d088630ca082c10501fe320a086c10303e900de699810d006d07d663b8d3301f633f20d1c001034638720f9c02b1ca107c60158c7083df0c3c05141e780564e920f2c02b1a35078e9408120817f098c05f41e184c633fa017c263005d01060f18040800f001c02041dd84c608520ecc2631fed075e13184ca839b098c671405d84c601720e5c263230d071e1318ec48387098c52941c184c633a20dec2631ff50036131800c8373098c59841b184c61f7a0d7c26304b106b61318cf88357098c63341a984c62a2206ec0dd0081069e13191e0834b098c99941a384c643020d0c263266106761318e3c8337098c84a419984c6205a0cbc26321f5064e13185668323098c61f418f84c646220c6c2630f4106261318a8a830f098c7f1418384c63ad20bbc263209105be879804082db098c75d40c984c603220b5c28b008105a60fe804082cf0a240204165852201020acc2830081055e0fc804082ab098c100414f84c60b520a4c26305ad04f613182d8826f0b2c0204131858a0102092c2630c350486131861c819f098c067411b853e0102087c60f008103f614a804081e70b0c02040c381860102062c0c50081028e0038497000e0c04015800b0e323b1407982ef0602028a079c00705fe3aec1808cad00560104079800b00861c648f68edd00b60e84356405b99ce354402d82671a9a12046fe40f3800e125a078cd5100b609d46ab8e3909023932075c5f1018d03a60d781e081cb06bc2fa40e1835e49a2041c1af010503760d7860881b706bc91040d7835e4a4206ac1af1dc503460d78a06819306bc46940c7835e15aa019c1d3006503060038b2d008102fe75a8048816f005c55d409f8c76027c13380b19a4a109468b409f9c1a353c2408e088123362c48e8d7e810f059c76e40858462077203fc0271ed101f6308804080f719ec024407983da07a48f590ed008101a614b8dab008101960d781ed2171017e0038d1b00810136134829b0081012614e890f0083005c7188b188027058c1b78012807711142258b88805f3aec18440259c9e01e46e540239ace365c13b8cde803f3c4c8884013830a1af43748e86800f001c73b81650045001e187801f000e004c0128311004e00bc5004025803e441c0098027000e0c4425089de8027004c003831113ed007e003830f062201ec4fd40078026007c1aa80070076007c00380250082147c1898311009a017c02489ee80bf004c18883131e3628da026c51f06220134378836b00be3c6c4f681cb21ae295202fc2b10b722be425f902507420242026c31100262852024c1cb21ae295a020c013003e001c0128311062625cc4b489750b721bc41b5901f15f2214425f8f27260a39b44b04025803e001c012804080770b2430880e518fa1bdc68640258a3e0c4c188820f018e4d149a680db072a435c180927a800f007c003804918f9008e1888a20800f007c009800706260c4410786c100460094378803b14ea29dc1b5901f0b722be442584bf1266148435a84871eea0ec40a687252072297201dc149203a04944f74025946628d42878176804725a44ba897312e21bc40264007803e0d54003831306222a0c53f8a7b004a25e2003c313041e031c37993451bf60e5407080070076008a026c4c5013d009635f84c50b724084946401f803e00941d08033804e3622012c313004a00cc00f8013062225dc5b48a8106222ee402f901f10a23c9c7368a59009a27c202fc6f114fa0dac15885b91c3e2be41cb84c3033901360e590fc804b00cc00f80130622009450a8739004e0e8c0e58311004e083c4f0836920ae38443ba8f250f4e349c6cc810701fa07f465c88e71a6d00ce1888a270622007c8838027002600cc9288503033203cc0268083072e) (ReplayFast.packedGroup 6 0x1d201cc039237601d201cc061012600e422d810f263204a42a480cf0952038a030c45b00c2043c74b80aa80c3116c08a806103d21c5c34285e50c6a032406d812080c304540b8866f0bca0184036807c82e3116c0b8411588b6163c08a817184021a146df8230822b163c337822e81b707a437a851f01b6098203ec07d024102ae854807480fb14b403e851f00b9024e22d80930133045409485490156151a049c45b0c46116c74b90a9012500fe22d8e970d0e19fc01f859721520264024812b263204c40b8409988b6060c1088013026202620c1c13708920b4419b8182807f116c74b9007007e12f42188e8e836b08140d98189033207ac084894280cf12e4033419d80062dc2015c02b04e1057e18c81428117022c03a415787ea01d20aac4ef0455052600181f6811f023c03a4143802e028a09ec6672711046e08d8e5b227d046e6be8d910266337a083d06f00e903f6001852a81e307140cf40eb800606fc0dd40a7826e1a0a051c00316f1021e001828e80b3000c02c4075802e000c5b6405b80060e0a01ac0030c6500ce001815e805f088408381b2805b000c140401980060522006c12f033d001e0da8003801a001c0018019072a077a00cc075000e0c3c0b6803305de0064134802d05fe0c0491a8086805b00bc02d830f000600cc03a800d05de006401683010445003603a8007001a029c01a855502ad00360178007001a070c00680fc80eb1e5c03a4033806600ba03ac0750136001a04fc22f013500be0cf83a1005e001c08d8216813708840a18252805f0c4c0174047831a077a017c11b0396001c187816d27463b7401780a3008e0a0c0b6804d020a067404f4047833e072c0e88007061e05b49d1802f014603ac09e8edd000e05b414280f1008e233c0aa855501350a1605180070b26158c0aa800b01350a0e003830f027a00be01781cb800e0c3c141858f03950a0e003879703ce4a4c0ef4223800e05b41cb82ff04d203c42478edc8137026c02641cb8396088a0d8c0b9036503060d88d0080b704d4060402b8056016a140c02b12290436015810c818300ac060406d805601b213fc02b10210056015801484fb00ac3f4427b80561a9a076c02b01d9035601580d4835f00ac0d740f1805603c20b7c02b02dd02fe01580be80f300ac03c404180560102026c02b009909d60158db0806f00ac01b42738056282a138c02b17b109b601590b680c300ac030426980563f0a133c02b19dd09960158d9e84c700ac685426180561c6a12fc02b1a0d09760158e3a84b700ac6fe4259805638da12bc02b1bcd09560158d0e84a700ac6e5425180563722127c02b1b810126015804880d300ac034424d80563852125c02b190909060158cd8846b00ac65d4233805634ba0fdc02b1ad107260158d38835300ac69641a3805633220ccc02b1c9106260158dec82d700ac69e414384e606b207ec02b274a001a00cc02b0286001c00c93a50352072200cc14301fa0624015800704060064095823b062205aa0c4c02b01fa001c150818903f60b3c0d140fd8056050c07e800682871e5c00381990056001c0a18d1a846300ac5ed400180560002117c02b1b9901d601580748453005c017899c844700ac00c4221805638720bbc04502ed02669718098843f108c3ca421d881e4a7c8a04219972e11045c6421780562cb210ac0cd19c105ce015866d0cee04b471d8e1d1a7a392472881731979084e0158d8484234c64012420d80561c62103c02b25ad08160158cbc804b00ac0124203805627ca0efc02b039107660bc81de82d74afc0ec40e181c21cc2050c13b014103be09480a0816318ec07781070161017e02f816a8303117422a818083df12ac83841d388c60f1a0e4c1b11c39071e11f81ca838704bc050415f800a2dd205bc15f089602da0d8c1b1036700ac68941b184ea06b60158e4e81eb110c07a414d802e0d3a07ac51901761b9c333814d0f8603d20c5c04302ed05f669580ff19bd058625584b707e62cca0adcdd31c1609ac69140bd900a20243dc874925e202f43314159814e033a0abc04302ad009e013851f23a1039600b917a8183074c00c405f847a052200dc67710b1000e001839d0036003402f8003073a03042f580070b1e07bc09040c180060e8403ac00d0181006e1d080028023002c0e340038056000c2f58007002204842c7800d125e0832008c311002200ac00380030bd6209c2c6858b0332071c8c7800b00363b740b086ac8023000c2f5809b00560c3c0088311257e01d4072801880eb000c2f5809b001618340ab802b001a083400340038056001c001858f061e055c0b681050602056403a85aa82b30c4450c4003800e00ac0014157800e0c3c0aa4003801a000a0a1ccdd111d00363fb8007001a4c641698cdd012300ac447400d801a001c66e802b1b6d0036003826f032e049498c802b03620e541d082cd0fee0824006833922660bcc7c3400d800e0034175809082374c64003410d82fa3322082c58f008e055207ec02503524b5a076c1250bd238cc2c5882680f7002c01a402f862200bc87e8a1880b701ec030402f800e009c0e99319074200bc1808b2c805f07440e9800726320e8402d8027165a001c013802f143e165418780a305fe03c4075c5eb0b1e0482017c007098e1474187802e80b7009c030804d0b1e))) (q (q (ReplayFast.packedGroup 6 0x340174023802e0672000c011040a009c448803100460124025805503520004027815704e2160c116815b013a014407d821f0ea61d1c037404f80aa009c0008049040a012c0d480fb00b2013c017405580aa0006011803100010156018802f00ca0124102804b004e043407d805904d6004412d8581112200bc10e8271009f04ec98f404b804600bc6df80490062009c02d8123263d01260178049034600c402d812304810126018802f009203e402d4049805e01640278205004e00440118031112200bc0ab805100320214107826700e207743a1916904a9008e01882050022009c448802f035a012c01181570a1617143e0874b00aa017c024827f00a20194038405f96aa006402d8267041e09e202ac1ad0b8a1f043a582770212015413f8b5500320994107866280ab15e4032821c8047009c018802f0046016a027c13b0481012e12f8277049d00c601380250022012c0174027802200bc0138031009719ec33c8156806306cc01782050096009c018805f002200bc0ab805b01f2049c0e48943046500c6102804b002200bc07d80590062055c09d81fb01f6250c1094031804e017c0174027840a012c0088027005e06b40ab804f0062097c12b825900b603e44a1403180b603e4093805500621f043a5807b039208cc10d866280f700c43e0874b22820196107801880ab07fc131404f8022009c0ab802f0cea06b4025820500ca09740cc81b3031207cc05e8152804f080c0d6804b005e162411e814f0f5e009c33e81b3031207cc0f5805500fa05aa013c027005d012e017822516a2053c02580a1005e00440c88156809700bc11280110032064433d8156800300bc00081250656078403f40298cf6016a013c23d00310046014802f004e053c0088239004901260818109034500a698c8027802200bc01382d102da00a40228159040d00a6017802705a205b40088024804f00440178007004e0114099812f0002187c02791a5035a09d43bd827b0cae09f2013c011004e0834008814d0359009e00881ad029a1644013804b0d6a22dc04b83c8804f004401480270001008e09d8022805300440248591000e000435580290c8611740eb4029809206b4044807b0a161934014407b88c6074c065807a811303fc13a402984aa09dc128401180ea004409280a7012e00a2033c69915a900a602d802e80230224017867b0cf212bc01480110b2a08c2014c67b0cf200a40d980cd03d60814084807500b207bc26482d100ce0fe2044c02f0d3a022404a867b0cf21ca204ac12504de065c0c980a7012e03a2044cc4b08ea1a74022858d005e12cc1ea83d307be0f441ee8089024a064c05380d10381022649e8029041205ac0f5820505a2040c02c402f805e02d405c80450d3a163462584c90372033c05280a90202022406b84b307a60f7c04a8ce101310406092826f01a2085206bc02f016a02e498c869d18961324044886f0e5206341174089805e02d405c869d08ca022205cc0b901ae000201dc03b0431035e05c80b5024a02e405a826f0202464c05a80b9014e055c06b92b10ba5040606b80ff88c601d205cc0d7005e01d423280b9013d035e98c802e8173055c87a818c816b00bc04f832303cd00be01781de814f147c00040998a0e048204ac4f10bce03440f1402f83ca00bc42c8216805f025401780570282061c3424097a562000204ac5830bd600bc0d381410cee209a017c059005e02e4125408980b20884102809f0202062c0b54029805201960cc820504360622014c1570c92019407c813705a205b40cc8253040a00a40c440658112053c02c8199040a06240f581090366059c0328253012e06b2044c157026202240bb81b480230044624408980b208140f5810302d500a62ba8029016901f6091819e80d301f4105817902224b82032c14f02c9015e2328074809f187c2ca404180ea060442e91a0807b16d421580748073133c03a4037802e043a00fcec7003e03fc0858d34803f044c6a14015802e038a009c45b007200f400a80130452007c09b8099006d00fe1e88074803f116c0098229007200f400a801f039a066c01b81ab026a013a00fc06902560122009c07501f2005401e803908b6007c024801325c600fa00fc4cf07a24adc00f403f80ea03e400a803d0072010495f9111006e00fc3399310807f00e401e8015241e01d426783d108b60fc48548591007d010603a80f9002a00f401c8089042204c4020401580ea0054907803d0072116c1e884cf242a469c4a88045006d005602b81ed08b60194009809500ea10041e884cf1e8a3f648d080d720aa0ba400a406580ca0256277934b00e9019601c845b00ae00f4032819b014d019621984370952150c0918117006d015e22d8e97007a00e4024845b00ae0f1402283d10129015e90a8074807b01d40dd80610a3a1654277803908b60f442679045242a4d2c1f88057007a19cc1218549009a239c715814b00c906ee030851d0b2a13bc03a9045193a4852001c00303b102de00180b680bf000c02f4181800606020a6c003029906de00181b681cb000c07241838006076a0b8c00311bd053e001814e8253000c0ea411580062902087c003147d038e0018b6e81b7000c5ba40c98006285a055c0031535024e00189e480fb000c18f406d80062df2030cfaf00e900e601c866b2622) (ReplayFast.packedGroup 6 0xd40a18005000e00642dc86d310663f9c01a82b1002e002c22780e28017005c33485fb01c5002618c8143062a00d40028009000e16e400082b1000600e4296902502ea389c632826d24d9002628f80608007000c00e8017002a00440554003800a004c0038049003e0034000801d002e165405580c901c6019c05d844f041e023c00180090016011466087b7199633ac06c8072803f005400e80170156001401c8011009200fc0218047000a004c03b800080230a84000813d0045003600280170a3a003486e80c8801b000400e8005002e00340328093006e187c07a8049004900361d89019036e00141508001003a005c05580e3017603d40118013000e019c22785fb007a46ac20c4001800a0004018802c800700e401f806e8003001400f8017005e0074002861f0066000c0008053008200440038013001a017407b803900c601ba008c017000a187c071803900de00fc01184411b21000e0028003036e147c038400380b2003400381430006015401a85b900be034c1508017000a187c07185fb007200440118c4707fe11040378669079a421440d4011800a00e401d8021007e004402540339fca0012017c05b0191000e001804e803b00b40788004801f0074007906100f100b600b80c8800b005c0718017019200cc05580db00ae10f4226844b087e016c003802f0046003401f804300960ec401680a3103e0014785806f0b2a3a640228051036d015e00b8057006a0c540644057802e036c28780330a761fc43fe80ab0192015c035807b000e00340028f0b09820c640518ef500ea0932002c7ed1396001482b808680d7005c019806a80af005c019805700d701ac0cf4057802e032402b8d9102f608d202bc05700f7005c06d850f019246740af40778492019a01dc03f0076010a038c03900e1013e02781ac80eb467402bc057000d01c600f854280df012c8d2804280d703e40c1406781f21eaa032c0f9025101660a3805880bf04fc02c405d828a016201dc03b00b1015e02b805880b7022c02c405581e60162029c0c300b101060628058801b003402c4021807e0102001c00302990016002802080a3000c0b7404f80060492025c3f900e9011e1f8807480870fcc03a403b88b201d2016c5cb00e900ae2e080748053171c03a402787aa01d2012c0170229008600b8021036e40640644021802e02ac0c2816302e21c140a48081004205740128143098a493c7ef87ed0fe2272c3fe8f1506b6009c014907309d21adc03b80748053034c25b901b00ea16d40ca815101c9009e0a1850f000e467418a8034804b0c64010c535005900660a1801900cd007e03a846300b1006e23080748033147401040118b0e3b52001c0110032000c99f86f9003606bc0f3401b8036006606680190fee007c000401b8022000c00d804c803f009c00880908033004400181f100ba0792008c019001a053c0288019001a0044001801f03c24cfc33d81ea803f4c6401540198002091400c401b83c24cfa008c07500224c640d880588023000c958800d000e000c01d80110246468c07681548023003400d8019000e00ec8d1850109fe13e41e8852f087a02345a6813f02860684008806b07e5006e00680070076039c00c8011169a050a001c4ef0a3e006c21e802500060034003803b00ea468c7bb83d10246047c00880190ba2050a001c0750036007c0148001004a13bc28f800303fa047421e91a300761a1c0034003803e000c0008025064603ba014c0750006063c012801f0a42165400d843d0a3e13bc01490f51d72001c0a1803b20de468c7bb818700960042014c003003e011a012c01f0a42000c2ca801b087a4c6403a81df029e08ec014401f8a42000c2ca801b087a147c2778713004a4c6403a801f029e1c5c014c23d07e9007e02c8595087a079442c801f0d0a4d2c0c785cf020a02c40fa401f83ca061c00f40258006006c28f84ef004a010c11f858f0052079421e81f88087147c001802509de006c2c7802902fe0792014c43d001a06940038107007500960018881047e0002001c01b0a3e13cc2778029004a1c4c0018043025e08ba021c231042e36fc00680070076468c03a4003a632060c11882171b7e03ac8ca83330006037a012c01b0a3e13bc012809a8053027c00d843d0a3e13bc0148043001a001c01d807520de468c0d28237023e09cc1fa404380b24c641188dbf02f900a600d851f09de0096108843d001a001c01d807520de468c8e38119017d006e00d80b3005200940f58043000204e411d814e8087006c01480b303bd00a60f5801b01660004014858f038d00a610b867b0272016a00dc01b2632000409681ea8037147c00d80290306337a014c0290a3e00ca00dc04f0182006c68e81e5042e015c42c401b80b2340468e81df03ca085c15287130036216401a8d251a3e19b42b88d23047e089c6448cf100a638bc6f590a28053010c02c9319054e3404021931900aa00a468e405580864c640128043029e014611d8000808706cc028800d013e010c191871303cd010e0068521013e08342ca8043037a00340b981ea80a3001c154811a809f0a8408d404b822e0132024c45500e900c60e78058805f135c03a4027847e2202008c00701fa02da006c137033e04d4000c02f00020044006815702664c62006c02f001a091c0a7400d8002)) (q (ReplayFast.packedGroup 3 0x400e800300ca067a001c0050002000c18c83150012001c00d8035001e00e40308e970a9213b4278817902f6002c0158029001a020c008801302221cbc06e8682802700140098001003a14b400b92e1079a02ac0718023030a110c83e40118b2a0bbc180816101c10036000800306320c540048007000a00e401a801b1d2e15240bd800b005200ac03084f1036e003c00e8017001a05a42ca82ef060201bc0b0847b004e037406386830be2035402680ab00da021c0598c7a801b001401c8003062a00d400083190012001c00d8e970a9205ec005806109da14b405680690b464b22005c1570096165414c4007836e) (ReplayFast.packedGroup 0 0x6000405781b08007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28078 : (runProg 6 (evenMask 217) (s28078,get4 s28078 0) p28078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,(R Z4951 u12 12),Z932,Z932⟩,⟨(R u109 Z1930 109),Z5768,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2754,(R Z7600 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z178,(R (R Z4088 u12 12) u36 36),Z178,Z178⟩,⟨Z1127,(R Z5054 u12 12),Z1127,Z1127⟩,⟨Z2175,(R Z6715 u16 16),Z2175,Z2175⟩,(R Z2888 u128 128)⟩,⟨⟨Z359,Z4514,Z359,Z359⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5377,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u109 Z2326 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z613,Z4774,Z613,Z613⟩,⟨Z1625,(R (R (R Z5554 u23 23) u36 36) u87 87),Z1625,Z1625⟩,⟨(R u49 Z2532 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R (R (R Z4974 u12 12) u23 23) u87 87),Z1005,Z1005⟩,⟨Z1996,(R (R Z5792 u36 36) u102 102),Z1996,Z1996⟩,⟨Z2787,(R (R Z7672 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),(R Z4218 u36 36),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1201,(R (R Z5229 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2224 43),Z6786,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2976 90)⟩,⟨⟨Z386,Z4568,Z386,Z386⟩,⟨Z1466,(R (R Z5426 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u109 Z2361 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4820 u23 23) u87 87),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u92 Z1668 92),(R (R Z5574 u23 23) u87 87),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2602 113),Z7405,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1030 92),(R Z5014 u12 12),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2052,(R Z6037 u16 16),Z2052,Z2052⟩,⟨(R Z2836 u87 87),(R Z7784 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z270,(R Z4280 u36 36),Z270,Z270⟩,⟨Z1238,Z5272,Z1238,Z1238⟩,⟨(R u43 Z2243 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z402,(R Z4648 u102 102),Z402,Z402⟩,⟨Z1517,(R Z5480 u36 36),Z1517,Z1517⟩,⟨(R Z2482 u128 128),Z7159,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3328⟩,⟨⟨Z808,Z4865,Z808,Z808⟩,⟨Z1777,Z5714,Z1777,Z1777⟩,⟨Z2660,(R Z7454 u30 30),Z2660,Z2660⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4010,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1094 u87 87),(R (R Z5033 u12 12) u102 102),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2092,(R (R Z6400 u64 64) u128 128),Z2092,Z2092⟩,⟨(R Z2862 u64 64),(R (R Z7841 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z328,(R (R Z4383 u23 23) u87 87),Z328,Z328⟩,⟨Z1254,Z5310,Z1254,Z1254⟩,⟨(R u45 Z2301 45),Z6933,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u92 Z3094 92)⟩,⟨⟨(R Z507 u78 78),(R Z4734 u12 12),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1576,(R (R Z5536 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u113 Z2513 113),(R Z7301 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4923 u12 12) u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,Z5751,Z1875,Z1875⟩,⟨(R u49 Z2688 49),(R Z7513 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u87 87),(R (R Z4958 u12 12) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1950,Z5773,Z1950,Z1950⟩,⟨Z2764,(R (R Z7617 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z183,(R Z4105 u12 12),Z183,Z183⟩,⟨Z1133,Z5198,Z1133,Z1133⟩,⟨Z2203,(R (R Z6730 u64 64) u128 128),Z2203,Z2203⟩,(R u49 Z2902 49)⟩,⟨⟨Z366,(R Z4524 u102 102),Z366,Z366⟩,⟨(R u90 Z1353 90),(R (R Z5382 u36 36) u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2330 45),(R Z7003 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 Z634 45),Z4789,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5559 u23 23) u87 87) u102 102),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,(R (R (R Z4978 u12 12) u23 23) u87 87),Z1018,Z1018⟩,⟨Z2020,(R Z5807 u36 36),Z2020,Z2020⟩,⟨Z2804,(R (R Z7687 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z227 65),Z4232,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1216,(R (R Z5233 u23 23) u87 87),Z1216,Z1216⟩,⟨(R u107 Z2228 107),Z6795,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2984⟩,⟨⟨Z390,Z4584,Z390,Z390⟩,⟨(R Z1490 u30 30),(R (R Z5430 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7059 u16 16) u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z4824 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5578 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2612 113),Z7412,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1034,(R Z5018 u12 12),Z1034,Z1034⟩,⟨Z2059,(R (R Z6232 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2840,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4312,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1242,Z5276,Z1242,Z1242⟩,⟨(R u107 Z2270 107),(R Z6892 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u1 Z414 1),Z4692,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1549,Z5491,Z1549,Z1549⟩,⟨(R Z2486 u128 128),(R (R Z7179 u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3357⟩,⟨⟨Z812,(R Z4869 u36 36),Z812,Z812⟩,⟨Z1781,(R Z5728 u102 102),Z1781,Z1781⟩,⟨Z2667,(R Z7458 u30 30),Z2667,Z2667⟩,Z3677⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,⟨Z1099,(R Z5039 u12 12),Z1099,Z1099⟩,⟨(R Z2096 u102 102),Z6504,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R Z2866 u64 64)⟩,⟨⟨Z341,(R (R Z4396 u23 23) u87 87),Z341,Z341⟩,⟨(R u90 Z1287 90),(R (R (R Z5332 u23 23) u87 87) u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2312 45),Z6939,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z545 107),(R Z4740 u12 12),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1584 27),(R (R Z5540 u23 23) u87 87),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2518 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4929 u12 12) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1880,(R Z5755 u36 36),Z1880,Z1880⟩,⟨(R u113 Z2713 113),(R Z7534 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R Z4963 u12 12),Z990,Z990⟩,⟨Z1959,Z5778,Z1959,Z1959⟩,⟨Z2775,(R Z7652 u30 30),Z2775,Z2775⟩⟩,⟨⟨Z188,(R Z4116 u12 12),Z188,Z188⟩,⟨Z1137,(R Z5213 u36 36),Z1137,Z1137⟩,⟨(R u43 Z2210 43),(R (R Z6763 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2946⟩,⟨⟨(R Z377 u16 16),Z4540,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 (R u90 Z1451 90) 92),Z5399,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u45 Z2334 45),(R Z7007 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z4799 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1653,(R (R (R Z5564 u23 23) u87 87) u102 102),Z1653,Z1653⟩,⟨(R u113 Z2556 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1022,(R Z5006 u12 12),Z1022,Z1022⟩,⟨Z2041,(R Z5837 u102 102),Z2041,Z2041⟩,⟨Z2816,(R Z7771 u30 30),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z239 65),Z4246,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1220,(R Z5260 u102 102),Z1220,Z1220⟩,⟨(R u107 Z2233 107),(R Z6820 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2989⟩,⟨⟨Z394,(R Z4620 u36 36),Z394,Z394⟩,⟨Z1501,Z5459,Z1501,Z1501⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7098 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z756,(R Z4851 u102 102),Z756,Z756⟩,⟨Z1731,(R (R Z5582 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R Z7425 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1065 u23 23),(R (R Z5023 u12 12) u36 36),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2069,(R (R Z6259 u16 16) u30 30),Z2069,Z2069⟩,⟨Z2846,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4334 u36 36),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1246,(R Z5284 u36 36),Z1246,Z1246⟩,⟨(R u107 Z2274 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u14 Z477 14),Z4708,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u90 Z1556 90),Z5500,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2505 49),(R Z7229 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3382⟩,⟨⟨Z822,(R Z4880 u102 102),Z822,Z822⟩,⟨(R u107 Z1815 107),Z5734,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2674,(R (R Z7482 u64 64) u128 128),Z2674,Z2674⟩,Z3688⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4048,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1107,(R Z5044 u12 12),Z1107,Z1107⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2872⟩,⟨⟨(R Z349 u87 87),(R (R Z4408 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z5336 u23 23) u87 87),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u109 Z2316 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z559 u91 91),(R Z4746 u12 12),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1601,(R (R Z5544 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u49 Z2524 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨(R Z904 u26 26),(R Z4935 u12 12),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1884,(R Z5759 u36 36),Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z996,(R (R (R (R Z4970 u12 12) u23 23) u36 36) u87 87),Z996,Z996⟩,⟨Z1966,Z5786,Z1966,Z1966⟩,⟨(R Z2783 u102 102),(R Z7656 u30 30),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z192,(R (R Z4200 u23 23) u87 87),Z192,Z192⟩,⟨Z1144,(R (R Z5224 u23 23) u87 87),Z1144,Z1144⟩,⟨(R u43 Z2216 43),(R Z6774 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2958⟩,⟨⟨Z382,(R Z4554 u36 36),Z382,Z382⟩,⟨(R u92 (R u90 Z1455 90) 92),(R (R Z5421 u23 23) u87 87),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7023,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4812,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1659,(R (R Z5568 u23 23) u87 87),Z1659,Z1659⟩,⟨Z2575,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2575,Z2575⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1026 92),(R Z5010 u12 12),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2047,Z5859,Z2047,Z2047⟩,⟨Z2827,(R Z7778 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4260 u23 23) u87 87),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1224 u23 23),(R Z5268 u36 36),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2239 107),(R Z6848 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2993⟩,⟨⟨Z398,(R Z4638 u102 102),Z398,Z398⟩,⟨Z1513,(R (R Z5473 u36 36) u102 102),Z1513,Z1513⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7140 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨Z773,(R Z4860 u102 102),Z773,Z773⟩,⟨(R Z1755 u36 36),(R (R Z5586 u23 23) u87 87),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨Z2646,(R (R Z7433 u64 64) u128 128),Z2646,Z2646⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1089 u87 87),(R (R Z5027 u12 12) u36 36),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2082,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2082,Z2082⟩,⟨Z2853,(R (R Z7829 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z305,(R (R Z4378 u23 23) u87 87),Z305,Z305⟩,⟨(R Z1250 u87 87),Z5301,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2278 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u90 Z499 90),Z4720,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1569 u78 78),Z5507,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2509 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3392⟩,⟨⟨(R Z826 u78 78),Z4901,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1828 107),Z5743,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2678,(R Z7503 u30 30),Z2678,Z2678⟩,Z3712⟩⟩,⟨⟨⟨Z172,(R (R (R Z4068 u12 12) u23 23) u87 87),Z172,Z172⟩,⟨Z1122,(R Z5049 u12 12),Z1122,Z1122⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6688 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2879⟩,⟨⟨Z353,(R (R Z4412 u23 23) u87 87),Z353,Z353⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z5365 u102 102),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u109 Z2322 109),Z6967,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u92 Z603 92),(R Z4750 u12 12),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R Z1619 u87 87) u91 91),(R (R Z5548 u23 23) u87 87),(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u49 Z2528 49),(R Z7338 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨(R u90 Z920 90),(R (R Z4943 u12 12) u36 36),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1888,(R Z5764 u102 102),Z1888,Z1888⟩,⟨Z2734,(R Z7579 u30 30),Z2734,Z2734⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z959 u23 23),(R (R (R Z4952 u12 12) u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1931 109),Z5770,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2756,(R Z7601 u30 30),Z2756,Z2756⟩⟩,⟨⟨Z179,(R (R Z4092 u12 12) u102 102),Z179,Z179⟩,⟨Z1128,(R Z5055 u12 12),Z1128,Z1128⟩,⟨Z2176,Z6719,Z2176,Z2176⟩,(R Z2890 u128 128)⟩,⟨⟨Z360,Z4516,Z360,Z360⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5378,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u109 Z2327 109),(R Z6983 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z618,(R Z4776 u102 102),Z618,Z618⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z5556 u23 23) u36 36) u87 87),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2549 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,(R (R (R Z4975 u12 12) u23 23) u87 87),Z1008,Z1008⟩,⟨Z2006,(R (R Z5794 u36 36) u102 102),Z2006,Z2006⟩,⟨Z2792,Z7673,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z221 65),(R Z4220 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1212,(R (R Z5230 u23 23) u87 87),Z1212,Z1212⟩,⟨(R u43 Z2225 43),Z6788,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u90 Z2979 90)⟩,⟨⟨Z387,Z4572,Z387,Z387⟩,⟨Z1477,(R (R Z5427 u23 23) u87 87),Z1477,Z1477⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7035 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3211⟩,⟨⟨Z724,(R (R Z4821 u23 23) u87 87),Z724,Z724⟩,⟨(R Z1675 u128 128),(R (R Z5575 u23 23) u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2603 113),Z7406,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R Z5015 u12 12),Z1031,Z1031⟩,⟨Z2053,(R Z6066 u30 30),Z2053,Z2053⟩,⟨(R Z2837 u87 87),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z276,Z4292,Z276,Z276⟩,⟨Z1239,Z5273,Z1239,Z1239⟩,⟨(R u43 Z2245 43),(R (R Z6883 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z403,Z4676,Z403,Z403⟩,⟨Z1518,(R Z5484 u102 102),Z1518,Z1518⟩,⟨Z2483,(R (R Z7162 u64 64) u128 128),Z2483,Z2483⟩,Z3351⟩,⟨⟨Z809,Z4866,Z809,Z809⟩,⟨(R Z1778 u102 102),Z5715,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2661,(R Z7455 u30 30),Z2661,Z2661⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z5034 u12 12) u102 102),Z1095,Z1095⟩,⟨Z2093,(R Z6458 u30 30),Z2093,Z2093⟩,⟨Z2863,(R (R Z7845 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z330,(R (R Z4384 u23 23) u87 87),Z330,Z330⟩,⟨(R u27 Z1267 27),(R (R Z5313 u23 23) u87 87),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u45 Z2309 45),Z6934,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4735 u12 12),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1578 27),(R (R Z5537 u23 23) u87 87),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2515 113),(R Z7302 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3415⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4926 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,Z5752,Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7517,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u91 91),(R Z4960 u12 12),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1953,Z5775,Z1953,Z1953⟩,⟨Z2769,(R (R Z7631 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z185,(R Z4107 u12 12),Z185,Z185⟩,⟨Z1134,Z5207,Z1134,Z1134⟩,⟨Z2204,(R Z6732 u16 16),Z2204,Z2204⟩,(R u113 Z2921 113)⟩,⟨⟨Z369,Z4532,Z369,Z369⟩,⟨(R u90 Z1358 90),(R Z5385 u36 36),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2331 45),(R Z7004 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u109 Z657 109),(R Z4791 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z5560 u23 23) u87 87) u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1019,(R Z5002 u12 12),Z1019,Z1019⟩,⟨Z2021,(R Z5830 u102 102),Z2021,Z2021⟩,⟨(R Z2809 u23 23),(R Z7700 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z232 65),Z4240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1217,(R (R Z5234 u23 23) u87 87),Z1217,Z1217⟩,⟨(R u107 Z2229 107),(R Z6797 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2985 90)⟩,⟨⟨Z391,Z4588,Z391,Z391⟩,⟨Z1492,(R Z5455 u36 36),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R Z4825 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5579 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7414 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1035 92),(R Z5019 u12 12),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2063,(R Z6236 u16 16),Z2063,Z2063⟩,⟨Z2841,(R Z7791 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4314 u23 23) u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1243,(R (R Z5277 u36 36) u102 102),Z1243,Z1243⟩,⟨(R u107 Z2271 107),Z6895,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z455,Z4696,Z455,Z455⟩,⟨(R u90 Z1550 90),Z5495,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u49 Z2490 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨Z813,(R Z4872 u36 36),Z813,Z813⟩,⟨(R Z1782 u102 102),(R Z5729 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2671,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2671,Z2671⟩,Z3680⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,⟨Z1101,(R Z5041 u12 12),Z1101,Z1101⟩,⟨(R Z2097 u102 102),(R (R Z6532 u64 64) u128 128),(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z2867⟩,⟨⟨Z344,(R (R Z4400 u23 23) u87 87),Z344,Z344⟩,⟨(R Z1306 u91 91),(R (R Z5333 u23 23) u87 87),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 Z2313 109),Z6940,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z547 107),(R Z4741 u12 12),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1585 27),(R (R Z5541 u23 23) u87 87),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2521 113),(R Z7314 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4932 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1881,(R Z5756 u36 36),Z1881,Z1881⟩,⟨(R u113 Z2714 113),(R Z7535 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,(R Z4965 u12 12),Z992,Z992⟩,⟨Z1962,Z5779,Z1962,Z1962⟩,⟨Z2778,(R Z7653 u30 30),Z2778,Z2778⟩⟩,⟨⟨Z189,(R Z4120 u12 12),Z189,Z189⟩,⟨Z1140,(R Z5214 u102 102),Z1140,Z1140⟩,⟨(R u43 Z2212 43),(R Z6764 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2947⟩,⟨⟨(R Z378 u16 16),Z4544,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5409,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u45 Z2335 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3201⟩,⟨⟨(R u109 Z664 109),Z4802,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1654,(R (R (R Z5565 u23 23) u87 87) u102 102),Z1654,Z1654⟩,⟨(R u113 Z2557 113),(R Z7389 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1023 92),(R Z5007 u12 12),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2043,Z5838,Z2043,Z2043⟩,⟨Z2818,(R Z7774 u30 30),Z2818,Z2818⟩⟩,⟨⟨Z247,Z4248,Z247,Z247⟩,⟨Z1221,Z5262,Z1221,Z1221⟩,⟨(R u107 Z2235 107),Z6824,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z395,(R Z4628 u102 102),Z395,Z395⟩,⟨Z1503,Z5460,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7112,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z758,Z4856,Z758,Z758⟩,⟨Z1748,(R (R Z5583 u23 23) u87 87),Z1748,Z1748⟩,⟨Z2626,Z7428,Z2626,Z2626⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1068 u23 23),(R (R Z5024 u12 12) u36 36),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2072 u36 36),(R Z6276 u16 16),(R Z2072 u36 36),(R Z2072 u36 36)⟩,⟨Z2847,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z300,(R Z4336 u36 36),Z300,Z300⟩,⟨Z1247,(R Z5289 u102 102),Z1247,Z1247⟩,⟨(R u107 Z2275 107),(R Z6908 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4710,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1558 90),Z5502,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2506 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3385⟩,⟨⟨Z823,(R Z4882 u102 102),Z823,Z823⟩,⟨(R u107 Z1818 107),Z5738,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2675,(R (R Z7487 u64 64) u128 128),Z2675,Z2675⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4054 u12 12),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1108,(R Z5045 u12 12),Z1108,Z1108⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2873⟩,⟨⟨(R Z350 u87 87),(R (R Z4409 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R Z5337 u23 23) u87 87),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u109 Z2317 109),Z6959,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z596,(R Z4747 u12 12),Z596,Z596⟩,⟨Z1602,(R (R Z5545 u23 23) u87 87),Z1602,Z1602⟩,⟨(R u49 Z2525 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩,⟨⟨Z906,(R Z4936 u12 12),Z906,Z906⟩,⟨Z1885,(R Z5760 u36 36),Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z7567,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,(R (R (R (R Z4971 u12 12) u23 23) u87 87) u102 102),Z999,Z999⟩,⟨Z1967,Z5788,Z1967,Z1967⟩,⟨(R Z2784 u102 102),(R Z7658 u30 30),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z193,Z4212,Z193,Z193⟩,⟨Z1145,(R (R Z5225 u23 23) u87 87),Z1145,Z1145⟩,⟨(R u43 Z2218 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2963⟩,⟨⟨Z383,(R Z4556 u36 36),Z383,Z383⟩,⟨(R u92 Z1458 92),(R (R (R Z5422 u23 23) u36 36) u87 87),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7024,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4815 u23 23) u87 87),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u92 Z1662 92),(R (R Z5570 u23 23) u87 87),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u49 Z2576 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R Z5011 u12 12),Z1027,Z1027⟩,⟨Z2048,Z5871,Z2048,Z2048⟩,⟨Z2830,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u14 Z262 14),Z4272,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1225 u23 23),(R Z5269 u102 102),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2240 107),(R Z6850 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2999⟩,⟨⟨Z399,(R Z4640 u102 102),Z399,Z399⟩,⟨Z1514,(R Z5476 u36 36),Z1514,Z1514⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7141 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3318⟩,⟨⟨Z774,Z4861,Z774,Z774⟩,⟨Z1756,(R Z5709 u102 102),Z1756,Z1756⟩,⟨Z2650,(R Z7435 u30 30),Z2650,Z2650⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3994 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1090 u87 87),(R (R Z5028 u12 12) u36 36),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2083,(R Z6314 u30 30),Z2083,Z2083⟩,⟨Z2856,(R (R Z7831 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z309,(R (R Z4380 u23 23) u87 87),Z309,Z309⟩,⟨(R Z1251 u87 87),Z5302,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2294,(R Z6924 u16 16),Z2294,Z2294⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z500,Z4722,Z500,Z500⟩,⟨Z1572,(R (R Z5532 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R Z7295 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3395⟩,⟨⟨(R Z827 u78 78),Z4902,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1833,Z5747,Z1833,Z1833⟩,⟨Z2679,Z7506,Z2679,Z2679⟩,Z3713⟩⟩,⟨⟨⟨Z173,(R Z4080 u12 12),Z173,Z173⟩,⟨Z1123,(R Z5050 u12 12),Z1123,Z1123⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2882⟩,⟨⟨Z354,(R (R Z4414 u23 23) u87 87),Z354,Z354⟩,⟨(R u92 (R u90 Z1345 90) 92),(R Z5373 u36 36),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u109 Z2323 109),(R Z6973 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u92 Z608 92),Z4769,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R Z1620 u87 87) u91 91),(R (R Z5549 u23 23) u87 87),(R (R Z1620 u87 87) u91 91),(R (R Z1620 u87 87) u91 91)⟩,⟨(R u49 Z2529 49),(R Z7340 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩,⟨⟨(R u90 Z924 90),(R Z4947 u12 12),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1889,(R Z5765 u102 102),Z1889,Z1889⟩,⟨Z2748,Z7584,Z2748,Z2748⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z983 u87 87) u91 91),(R Z4955 u12 12),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R Z1939 u102 102),Z5771,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2757,(R Z7603 u30 30),Z2757,Z2757⟩⟩,⟨⟨Z180,(R Z4100 u12 12),Z180,Z180⟩,⟨Z1129,(R Z5056 u12 12),Z1129,Z1129⟩,⟨Z2178,(R Z6722 u30 30),Z2178,Z2178⟩,(R Z2891 u128 128)⟩,⟨⟨Z363,(R Z4520 u36 36),Z363,Z363⟩,⟨(R u90 Z1350 90),Z5380,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2328 109),Z6988,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3158⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4782,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z5557 u23 23) u36 36) u87 87),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,(R (R (R Z4976 u12 12) u23 23) u87 87),Z1016,Z1016⟩,⟨Z2017,(R Z5797 u36 36),Z2017,Z2017⟩,⟨Z2795,(R (R Z7677 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z225 65),(R Z4222 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1213,(R (R Z5231 u23 23) u87 87),Z1213,Z1213⟩,⟨(R u107 Z2226 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u90 Z2982 90)⟩,⟨⟨Z388,Z4576,Z388,Z388⟩,⟨Z1484,(R (R Z5428 u23 23) u87 87),Z1484,Z1484⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4822 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1678,(R (R Z5576 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u113 Z2604 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1032 92),(R Z5016 u12 12),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2057,(R (R Z6100 u64 64) u128 128),Z2057,Z2057⟩,⟨(R Z2838 u87 87),(R Z7787 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z285,Z4296,Z285,Z285⟩,⟨Z1240,Z5274,Z1240,Z1240⟩,⟨(R u43 Z2248 43),(R Z6885 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z404,Z4680,Z404,Z404⟩,⟨(R u90 Z1546 90),(R Z5485 u102 102),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R Z2484 u128 128),(R (R Z7171 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3352⟩,⟨⟨Z810,Z4867,Z810,Z810⟩,⟨(R Z1779 u102 102),Z5716,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2665,(R Z7456 u30 30),Z2665,Z2665⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4018 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R (R Z5035 u12 12) u102 102),Z1096,Z1096⟩,⟨Z2094,(R (R Z6490 u64 64) u128 128),Z2094,Z2094⟩,⟨(R Z2864 u64 64),(R (R Z7850 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z331,(R (R (R Z4388 u23 23) u36 36) u87 87),Z331,Z331⟩,⟨(R Z1279 u26 26),(R (R Z5329 u23 23) u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 Z2310 45),Z6935,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4736 u12 12),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1579 27),(R (R Z5538 u23 23) u87 87),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2516 113),(R Z7305 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4927 u12 12),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,(R (R Z5753 u36 36) u102 102),Z1877,Z1877⟩,⟨(R u113 Z2708 113),(R Z7531 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z4961 u12 12),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1955,Z5776,Z1955,Z1955⟩,⟨Z2771,(R (R Z7632 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z186,(R Z4108 u12 12),Z186,Z186⟩,⟨Z1135,(R (R Z5208 u23 23) u87 87),Z1135,Z1135⟩,⟨Z2205,Z6736,Z2205,Z2205⟩,(R u113 Z2934 113)⟩,⟨⟨Z372,Z4536,Z372,Z372⟩,⟨(R u27 Z1371 27),(R Z5386 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2332 45),(R Z7005 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u109 Z659 109),Z4795,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5561 u23 23) u87 87) u102 102),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1020 92),(R (R Z5003 u12 12) u36 36),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2032,(R Z5832 u102 102),Z2032,Z2032⟩,⟨(R Z2810 u23 23),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),Z4242,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1218,Z5258,Z1218,Z1218⟩,⟨(R u107 Z2230 107),Z6801,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z392,(R Z4608 u36 36),Z392,Z392⟩,⟨Z1495,(R Z5456 u102 102),Z1495,Z1495⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7073 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3237⟩,⟨⟨Z753,Z4849,Z753,Z753⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5580 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),Z7419,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3615⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨Z1038,(R Z5020 u12 12),Z1038,Z1038⟩,⟨Z2064,(R Z6240 u16 16),Z2064,Z2064⟩,⟨Z2843,(R Z7792 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4326,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1244,(R Z5278 u36 36),Z1244,Z1244⟩,⟨(R u107 Z2272 107),Z6897,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3047 u91 91)⟩,⟨⟨Z459,Z4700,Z459,Z459⟩,⟨(R u90 Z1552 90),Z5498,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u49 Z2491 49),(R Z7218 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3372⟩,⟨⟨Z820,(R Z4873 u36 36),Z820,Z820⟩,⟨Z1784,(R Z5730 u102 102),Z1784,Z1784⟩,⟨Z2672,Z7474,Z2672,Z2672⟩,Z3682⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4040,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1102,(R Z5042 u12 12),Z1102,Z1102⟩,⟨(R Z2099 u102 102),(R Z6570 u30 30),(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z2869⟩,⟨⟨(R Z347 u87 87),(R (R Z4402 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R (R Z5334 u23 23) u87 87),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u109 Z2314 109),Z6942,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z551 107),(R (R Z4743 u12 12) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1588,(R (R (R Z5542 u23 23) u36 36) u87 87),Z1588,Z1588⟩,⟨Z2522,(R Z7315 u16 16),Z2522,Z2522⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4933 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,(R Z5757 u36 36),Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,(R (R (R Z4968 u12 12) u23 23) u87 87),Z993,Z993⟩,⟨Z1964,Z5784,Z1964,Z1964⟩,⟨(R Z2781 u102 102),(R Z7654 u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z190,(R (R Z4197 u23 23) u87 87),Z190,Z190⟩,⟨Z1142,Z5219,Z1142,Z1142⟩,⟨(R u43 Z2213 43),(R Z6767 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2949⟩,⟨⟨Z380,Z4548,Z380,Z380⟩,⟨(R u92 (R u90 Z1453 90) 92),Z5413,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7015 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3202⟩,⟨⟨(R Z665 u78 78),Z4809,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1656 92),(R (R Z5566 u23 23) u87 87),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2558 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1024 92),(R Z5008 u12 12),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2044,Z5850,Z2044,Z2044⟩,⟨Z2819,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u14 Z249 14),Z4252,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1222 u23 23),Z5264,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2236 107),(R (R Z6828 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z396,(R Z4632 u102 102),Z396,Z396⟩,⟨Z1506,Z5461,Z1506,Z1506⟩,⟨Z2435,(R (R Z7117 u64 64) u128 128),Z2435,Z2435⟩,(R Z3261 u128 128)⟩,⟨⟨Z764,Z4858,Z764,Z764⟩,⟨Z1749,(R (R Z5584 u23 23) u87 87),Z1749,Z1749⟩,⟨Z2628,Z7429,Z2628,Z2628⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3918 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1076,(R (R Z5025 u12 12) u36 36),Z1076,Z1076⟩,⟨Z2080,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2080,Z2080⟩,⟨Z2850,(R (R Z7816 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z302,(R Z4340 u102 102),Z302,Z302⟩,⟨(R Z1248 u87 87),Z5292,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2276 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u90 Z488 90),Z4712,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1560,Z5503,Z1560,Z1560⟩,⟨(R u113 Z2507 113),(R Z7257 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3388⟩,⟨⟨(R Z824 u78 78),Z4898,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1819 107),Z5739,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2676,(R (R Z7488 u64 64) u128 128),Z2676,Z2676⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4060 u12 12),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1111,(R Z5047 u12 12),Z1111,Z1111⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6624,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2876⟩,⟨⟨(R Z351 u87 87),(R (R Z4410 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1339 90),(R (R Z5338 u23 23) u87 87),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u109 Z2320 109),Z6960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u92 Z597 92),(R Z4748 u12 12),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1608,(R (R Z5546 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u49 Z2526 49),(R (R Z7334 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4938 u12 12) u23 23) u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1886,(R Z5761 u102 102),Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z7569 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,(R (R (R Z4972 u12 12) u23 23) u87 87),Z1001,Z1001⟩,⟨Z1968,(R (R Z5789 u36 36) u102 102),Z1968,Z1968⟩,⟨(R Z2785 u102 102),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z195 1),Z4214,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R (R (R Z5226 u23 23) u36 36) u87 87),Z1146,Z1146⟩,⟨(R u43 Z2222 43),Z6779,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2970 u26 26)⟩,⟨⟨Z384,(R Z4560 u102 102),Z384,Z384⟩,⟨(R u92 Z1459 92),(R (R (R Z5423 u23 23) u87 87) u102 102),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 Z2356 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z4816 u23 23) u87 87),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u92 Z1663 92),(R (R Z5572 u23 23) u87 87),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u49 Z2579 49),Z7399,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1028,(R (R Z5012 u12 12) u36 36),Z1028,Z1028⟩,⟨Z2049,Z5872,Z2049,Z2049⟩,⟨Z2834,(R Z7782 u30 30),Z2834,Z2834⟩⟩,⟨⟨Z263,Z4276,Z263,Z263⟩,⟨(R Z1226 u23 23),Z5270,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2241 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z400,(R Z4644 u102 102),Z400,Z400⟩,⟨Z1515,(R Z5477 u36 36),Z1515,Z1515⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3322⟩,⟨⟨Z775,Z4863,Z775,Z775⟩,⟨Z1771,Z5710,Z1771,Z1771⟩,⟨(R Z2651 u36 36),Z7440,(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3996 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1091 u87 87),(R (R Z5031 u12 12) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2084,Z6320,Z2084,Z2084⟩,⟨Z2859,(R (R Z7836 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4381 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1252 u87 87),Z5307,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u45 Z2299 45),(R Z6928 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u90 Z501 90),Z4724,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u27 Z1573 27),(R (R (R Z5533 u23 23) u36 36) u87 87),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2511 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3397⟩,⟨⟨Z828,Z4903,Z828,Z828⟩,⟨Z1864,Z5749,Z1864,Z1864⟩,⟨Z2680,Z7507,Z2680,Z2680⟩,Z3716⟩⟩,⟨⟨⟨Z174,(R Z4082 u12 12),Z174,Z174⟩,⟨Z1124,(R Z5052 u12 12),Z1124,Z1124⟩,⟨Z2155,(R (R Z6712 u64 64) u128 128),Z2155,Z2155⟩,Z2885⟩,⟨⟨Z356,(R (R Z4416 u23 23) u87 87),Z356,Z356⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z5374 u102 102),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u109 Z2324 109),Z6976,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u92 Z610 92),(R (R Z4770 u23 23) u87 87),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1622 u87 87),(R (R Z5550 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2530 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩,⟨⟨(R u90 Z926 90),(R Z4949 u12 12),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1890,(R Z5766 u102 102),Z1890,Z1890⟩,⟨Z2749,(R Z7598 u30 30),Z2749,Z2749⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z984 u87 87) u91 91),(R (R Z4957 u12 12) u36 36),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1947,Z5772,Z1947,Z1947⟩,⟨Z2762,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z182,(R Z4104 u12 12),Z182,Z182⟩,⟨Z1131,(R (R Z5194 u23 23) u87 87),Z1131,Z1131⟩,⟨Z2202,Z6724,Z2202,Z2202⟩,(R Z2892 u128 128)⟩,⟨⟨Z365,(R Z4522 u102 102),Z365,Z365⟩,⟨(R u90 Z1351 90),Z5381,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2329,(R Z7002 u30 30),Z2329,Z2329⟩,(R Z3179 u64 64)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4785 u23 23) u87 87),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5558 u23 23) u36 36) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1017 92),(R (R (R Z4977 u12 12) u23 23) u87 87),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2018,(R Z5798 u36 36),Z2018,Z2018⟩,⟨Z2801,(R (R Z7681 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z226 65),(R Z4224 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1215,(R (R Z5232 u23 23) u87 87),Z1215,Z1215⟩,⟨(R u107 Z2227 107),Z6794,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2983⟩,⟨⟨Z389,Z4582,Z389,Z389⟩,⟨(R Z1489 u30 30),(R (R Z5429 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z4823 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5577 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),Z7411,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1033 92),(R Z5017 u12 12),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2058,Z6204,Z2058,Z2058⟩,⟨(R Z2839 u87 87),(R Z7788 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z294 u78 78),Z4299,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1241,Z5275,Z1241,Z1241⟩,⟨(R u107 Z2269 107),Z6889,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z405,Z4684,Z405,Z405⟩,⟨Z1547,Z5490,Z1547,Z1547⟩,⟨(R Z2485 u128 128),(R Z7173 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3353⟩,⟨⟨Z811,(R (R Z4868 u36 36) u102 102),Z811,Z811⟩,⟨(R Z1780 u102 102),(R Z5721 u36 36),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2666,(R Z7457 u30 30),Z2666,Z2666⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4020 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1098,(R Z5038 u12 12),Z1098,Z1098⟩,⟨Z2095,(R (R Z6492 u64 64) u128 128),Z2095,Z2095⟩,⟨(R Z2865 u64 64),(R (R Z7851 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z335,(R (R (R Z4392 u23 23) u87 87) u102 102),Z335,Z335⟩,⟨(R u90 Z1286 90),(R (R Z5330 u23 23) u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2311 45),(R Z6937 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4737 u12 12) u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,(R (R Z5539 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u113 Z2517 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3420⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4928 u12 12) u36 36),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,(R Z5754 u36 36),Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R Z7532 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z4962 u12 12),Z989,Z989⟩,⟨Z1956,Z5777,Z1956,Z1956⟩,⟨Z2773,Z7639,Z2773,Z2773⟩⟩,⟨⟨Z187,(R Z4112 u12 12),Z187,Z187⟩,⟨Z1136,Z5212,Z1136,Z1136⟩,⟨Z2206,(R (R Z6747 u64 64) u128 128),Z2206,Z2206⟩,Z2942⟩,⟨⟨(R Z375 u16 16),Z4538,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 (R u90 Z1450 90) 92),(R Z5393 u102 102),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7006 u30 30),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u109 Z660 109),Z4798,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1652 92),(R (R (R Z5563 u23 23) u87 87) u102 102),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2555 113),(R Z7383 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,(R (R Z5004 u12 12) u102 102),Z1021,Z1021⟩,⟨Z2038,(R Z5835 u102 102),Z2038,Z2038⟩,⟨Z2815,(R Z7769 u30 30),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z237 65),Z4244,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1219,(R Z5259 u36 36),Z1219,Z1219⟩,⟨(R u107 Z2232 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2988 90)⟩,⟨⟨Z393,(R Z4616 u36 36),Z393,Z393⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7086 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3255⟩,⟨⟨Z755,(R Z4850 u36 36),Z755,Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5581 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),Z7423,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨Z1042,(R (R (R Z5021 u12 12) u36 36) u102 102),Z1042,Z1042⟩,⟨Z2065,(R (R Z6257 u16 16) u30 30),Z2065,Z2065⟩,⟨Z2844,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4328,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1245,(R Z5282 u36 36),Z1245,Z1245⟩,⟨(R u107 Z2273 107),Z6899,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3052⟩,⟨⟨(R u14 Z466 14),Z4704,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1554,Z5499,Z1554,Z1554⟩,⟨(R u49 Z2495 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3373⟩,⟨⟨Z821,(R Z4874 u36 36),Z821,Z821⟩,⟨(R u43 Z1802 43),(R Z5731 u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2673,(R (R Z7478 u64 64) u128 128),Z2673,Z2673⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4044,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1105,(R Z5043 u12 12),Z1105,Z1105⟩,⟨(R Z2101 u102 102),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z2101 u102 102),(R Z2101 u102 102)⟩,Z2870⟩,⟨⟨Z348,(R (R Z4404 u23 23) u87 87),Z348,Z348⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R Z5335 u23 23) u87 87),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u109 Z2315 109),(R Z6950 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z556 107),(R Z4744 u12 12),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1591 27),(R (R (R Z5543 u23 23) u87 87) u102 102),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2523 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4934 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1883,(R Z5758 u36 36),Z1883,Z1883⟩,⟨(R u113 Z2719 113),Z7552,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,(R (R (R Z4969 u12 12) u23 23) u87 87),Z995,Z995⟩,⟨Z1965,Z5785,Z1965,Z1965⟩,⟨Z2782,(R Z7655 u30 30),Z2782,Z2782⟩⟩,⟨⟨Z191,(R (R Z4199 u23 23) u87 87),Z191,Z191⟩,⟨Z1143,Z5221,Z1143,Z1143⟩,⟨(R u43 Z2214 43),(R (R Z6770 u16 16) u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2957⟩,⟨⟨Z381,Z4552,Z381,Z381⟩,⟨(R u92 (R u90 Z1454 90) 92),(R (R Z5420 u23 23) u87 87),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u45 Z2337 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u14 Z689 14),Z4810,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u92 Z1657 92),(R (R Z5567 u23 23) u87 87),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2574,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2574,Z2574⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R Z5009 u12 12),Z1025,Z1025⟩,⟨Z2046,Z5856,Z2046,Z2046⟩,⟨Z2821,(R Z7777 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4258 u23 23) u87 87),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1223 u23 23),Z5265,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2238 107),Z6834,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z397,(R Z4636 u102 102),Z397,Z397⟩,⟨Z1507,Z5463,Z1507,Z1507⟩,⟨(R Z2457 u16 16),(R Z7137 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3262 u128 128)⟩,⟨⟨Z772,(R Z4859 u36 36),Z772,Z772⟩,⟨(R Z1754 u36 36),(R (R Z5585 u23 23) u87 87),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨Z2633,Z7430,Z2633,Z2633⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3976 u12 12),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1077,(R (R Z5026 u12 12) u36 36),Z1077,Z1077⟩,⟨Z2081,(R (R (R Z6291 u16 16) u64 64) u128 128),Z2081,Z2081⟩,⟨Z2852,(R (R Z7822 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z304,Z4352,Z304,Z304⟩,⟨(R Z1249 u87 87),Z5295,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2277 107),(R Z6920 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u90 Z495 90),Z4716,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1563 90),Z5505,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2508 113),(R Z7261 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3390⟩,⟨⟨(R Z825 u78 78),Z4900,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1827 107),Z5742,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2677,(R Z7492 u30 30),Z2677,Z2677⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R (R Z4066 u12 12) u23 23) u87 87),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1114,(R Z5048 u12 12),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6628 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2878⟩,⟨⟨(R Z352 u87 87),(R (R Z4411 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1340 90),(R (R Z5339 u23 23) u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 Z2321 109),(R Z6962 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u92 Z599 92),(R Z4749 u12 12),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1614,(R (R Z5547 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u49 Z2527 49),(R Z7337 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3464⟩,⟨⟨(R Z908 u26 26),(R Z4941 u12 12),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1887,(R Z5763 u102 102),Z1887,Z1887⟩,⟨Z2731,Z7574,Z2731,Z2731⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,(R (R (R Z4973 u12 12) u23 23) u87 87),Z1002,Z1002⟩,⟨Z1969,(R (R Z5791 u36 36) u102 102),Z1969,Z1969⟩,⟨(R Z2786 u102 102),(R (R Z7666 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z4216,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1147,(R (R (R Z5227 u23 23) u87 87) u102 102),Z1147,Z1147⟩,⟨(R u43 Z2223 43),Z6781,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2973⟩,⟨⟨Z385,Z4566,Z385,Z385⟩,⟨(R u92 (R Z1464 u91 91) 92),(R (R Z5424 u23 23) u87 87),(R u92 (R Z1464 u91 91) 92),(R u92 (R Z1464 u91 91) 92)⟩,⟨(R u109 Z2358 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3209⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R Z4818 u23 23) u87 87) u102 102),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1665,(R (R Z5573 u23 23) u87 87),Z1665,Z1665⟩,⟨(R u49 Z2588 49),(R Z7402 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1029 92),(R (R Z5013 u12 12) u102 102),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2051,(R (R Z6028 u64 64) u128 128),Z2051,Z2051⟩,⟨(R Z2835 u87 87),(R Z7783 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4278 u36 36),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1227,Z5271,Z1227,Z1227⟩,⟨Z2242,(R (R Z6868 u64 64) u128 128),Z2242,Z2242⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z401,(R Z4646 u102 102),Z401,Z401⟩,⟨Z1516,(R Z5478 u36 36),Z1516,Z1516⟩,⟨Z2479,Z7150,Z2479,Z2479⟩,Z3325⟩,⟨⟨Z776,Z4864,Z776,Z776⟩,⟨Z1772,Z5711,Z1772,Z1772⟩,⟨Z2659,(R (R Z7443 u64 64) u128 128),Z2659,Z2659⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1093,(R (R Z5032 u12 12) u102 102),Z1093,Z1093⟩,⟨Z2085,(R (R Z6348 u64 64) u128 128),Z2085,Z2085⟩,⟨(R Z2861 u64 64),(R (R Z7839 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4382 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1253,Z5309,Z1253,Z1253⟩,⟨(R u45 Z2300 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u90 Z505 90),Z4732,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1575,(R (R (R Z5534 u23 23) u87 87) u102 102),Z1575,Z1575⟩,⟨(R u113 Z2512 113),(R Z7300 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3399⟩,⟨⟨(R Z829 u78 78),(R Z4921 u12 12),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1866,Z5750,Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3718⟩⟩,⟨⟨⟨Z176,(R Z4084 u12 12),Z176,Z176⟩,⟨Z1125,(R Z5053 u12 12),Z1125,Z1125⟩,⟨Z2171,Z6713,Z2171,Z2171⟩,(R Z2887 u128 128)⟩,⟨⟨Z357,(R (R Z4420 u23 23) u87 87),Z357,Z357⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5376,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 Z2325 109),Z6978,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u92 Z611 92),Z4773,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R (R Z5552 u23 23) u36 36) u87 87),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2531 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3489⟩,⟨⟨(R u90 Z927 90),(R Z4950 u12 12),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u45 Z1892 45),(R Z5767 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2750,(R Z7599 u30 30),Z2750,Z2750⟩,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28078 ok28078)
