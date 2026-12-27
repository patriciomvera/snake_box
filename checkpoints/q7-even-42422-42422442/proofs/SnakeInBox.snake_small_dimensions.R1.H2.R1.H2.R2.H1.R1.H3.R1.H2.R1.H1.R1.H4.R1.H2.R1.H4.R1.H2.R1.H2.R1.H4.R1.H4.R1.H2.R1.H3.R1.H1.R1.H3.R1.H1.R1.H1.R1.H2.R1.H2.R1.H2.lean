import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s42414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 12752224318) (lf 57349)) (node (lf 57727112224777) (lf 1116999922454822970) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 12483657786) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 801715504221143048) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3408201) (lf 1138699) (lf 1138699)) (node (lf 12819243175) (lf 927833887449874460) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434569) (lf 9372080995515052818484) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 114358739402766) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 1080980466318344220) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777815) (lf 9298276008120105762874) (lf 1777815) (lf 1777815)) (node (lf 7986896947) (lf 1044939577892864062) (lf 7986896947) (lf 7986896947))) (node (node (lf 88521357615247) (lf 1080956277062393896) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575611) (lf 7822284265248361283614) (lf 12953575611) (lf 12953575611)) (node (lf 778319) (lf 122607358967856) (lf 778319) (lf 778319)) (node (lf 13872496543862660726840) (lf 8560081977201117233194) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335443) (lf 3473695) (lf 134153572876356) (lf 1335443)) (node (lf 1044931881915957412) (lf 1144021520621748288) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035209) (lf 927851485944463432) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 6493920523659648335884) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 855780697633505422) (lf 12080021532) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178595529) (lf 138551351017536) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 97866467393556) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 107212987154460) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 7379454321087469649950) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 8855392024062220468288) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867109) (lf 8707610890496253411364) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 352291) (lf 927840490224205876) (lf 352291) (lf 352291)) (node (lf 175926223028272) (lf 9298113863140357341214) (lf 175926223028272) (lf 175926223028272)) (node (lf 8302034753247350751392) (lf 14966718512) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17114833147) (lf 1044931877552980016) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 13221568645) (lf 13221568645)) (node (lf 15772115115) (lf 1117015865977405536) (lf 15772115115) (lf 15772115115)) (node (lf 7315529797) (lf 1117024660526923888) (lf 7315529797) (lf 7315529797)) (node (lf 9150666052579048063144) (lf 855760899175546892) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5301723143) (lf 3514795) (lf 5301723143) (lf 5301723143)) (node (lf 16174817457) (lf 15033171996) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 136353669906516) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 90170691354660) (lf 1974385) (lf 1974385))) (node (node (lf 972865490509791368) (lf 113260637044764) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 138001528627387) (lf 98966650126366) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007643) (lf 9298276015816687157320) (lf 1007643) (lf 1007643)) (node (lf 139104933028069) (lf 11006312484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125906229469349) (lf 13087801408) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 116559507521576) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 720652915320127496) (lf 1990887) (lf 1990887)) (node (lf 139105067245757) (lf 114361021104176) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 13355835527) (lf 13355835527)) (node (lf 130304812916909) (lf 10603446300) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644899552838074382) (lf 9150422829054728552500) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 1071944681774759950) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288440841) (lf 3408241) (lf 3288440841) (lf 3288440841)) (node (lf 8929061900174174208146) (lf 954868679756480540) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729171) (lf 8855301948771138011194) (lf 729171) (lf 729171)) (node (lf 13577312604388730732592) (lf 936845490254381104) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627475) (lf 864780749256523806) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021037) (lf 123155906297886) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810525) (lf 9372063005305799114848) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 846774597621006374) (lf 2023543) (lf 2023543))) (node (node (lf 1384489) (lf 16912769148) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 8265096200508301541416) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 10738532360) (lf 7315693605) (lf 7315693605)) (node (lf 140204578889919) (lf 8560226096787239862322) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 15839232108) (lf 1106053)) (node (lf 57728185999369) (lf 927847087293972544) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 14228488276) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 1098953083654176776) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885804043) (lf 3539273) (lf 2885804043) (lf 2885804043)) (node (lf 16040583345) (lf 1116985074618007580) (lf 16040583345) (lf 16040583345)) (node (lf 7583965263) (lf 116560715481146) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399415980) (lf 855771900063236116) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 1117015860944044060) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023647) (lf 8265042170506912530496) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 13154648132) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191075032088930599054) (lf 102266125443130) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 9298023791147809767454) (lf 17114341567) (lf 17114341567)) (node (lf 1827023) (lf 1310803) (lf 1827023) (lf 1827023)) (node (lf 1121531563521933528) (lf 1044938479052324906) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 8781713142954398154832) (lf 1409359877)) (node (lf 1400875) (lf 1117002671837872200) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 1117002670294368328) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915945) (lf 1098966279404814348) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1946263557) (lf 3359063) (lf 1946263557) (lf 1946263557)) (node (lf 1071961176731336846) (lf 927840484519739420) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123159329751240) (lf 131954818023496) (lf 123159329751240) (lf 123159329751240)) (node (lf 16175194343) (lf 855787293226024980) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302679) (lf 98966985670684) (lf 1302679) (lf 1302679)) (node (lf 1405189058262892584) (lf 9297915704756752678942) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1777877) (lf 8855446067257749012544) (lf 1777877) (lf 1777877)) (node (lf 66528306044981) (lf 792723698129174564) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1400995) (lf 1008905283517022260) (lf 1400995) (lf 1400995)) (node (lf 106115691421857) (lf 9298275992726942973982) (lf 106115691421857) (lf 106115691421857)) (node (lf 843877) (lf 1728568) (lf 843877) (lf 843877)) (node (lf 17114816755) (lf 936852088397889584) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1144037461594194016) (lf 97318390292621) (lf 97318390292621)) (node (lf 7315431437) (lf 105565196386356) (lf 7315431437) (lf 7315431437)) (node (lf 9150666052578913616040) (lf 1098981672567603212) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13892706443) (lf 3228003) (lf 13892706443) (lf 13892706443)) (node (lf 132504104607913) (lf 17046683676) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762974726248130400632852) (lf 136354475212896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 1044925284241702948) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118757994430600) (lf 131952334995484) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015911276699) (lf 7600869293167915466782) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810635) (lf 8855446074954330406990) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 104464611000356) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8412526040113757855906) (lf 14227767331) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6778593349) (lf 138549740404776) (lf 6778593349) (lf 6778593349)) (node (lf 1925315) (lf 76974940848136) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 8781713125362212110384) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 927828389891653660) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 8855301945472603127860) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 6567833601843698991118) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080049508360) (lf 3506545) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 31339638579221) (lf 1135012667535654940) (lf 31339638579221) (lf 31339638579221)) (node (lf 680007) (lf 9150485882748046737466) (lf 680007) (lf 680007)) (node (lf 132507192074417) (lf 855781796473192498) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164980977407000588) (lf 954870333990141982) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139100905971885) (lf 139648580960286) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321693) (lf 1004399483054063624) (lf 6510321693) (lf 6510321693)) (node (lf 16712130803) (lf 1044926379994841126) (lf 16712130803) (lf 16712130803))) (node (node (lf 57727112241189) (lf 17046986878) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302181895) (lf 9298239969427482083368) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 90169080578056) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443547838) (lf 107764756545592) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 107764890763326) (lf 1597573)) (node (lf 97318121824393) (lf 1080969471201927232) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 16912842876) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 104462731952136) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3490125) (lf 11476770955) (lf 11476770955)) (node (lf 16040419495) (lf 1409052) (lf 16040419495) (lf 16040419495)) (node (lf 7584096337) (lf 138550948364346) (lf 7584096337) (lf 7584096337)) (node (lf 62129856897103) (lf 90169885884436) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12147925139) (lf 3539325) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 1135039055815114780) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 9371846814931498893376) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 15839002732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140077751713934) (lf 136352529481848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 9150485867354883948574) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 14161313828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905708339416) (lf 134151828045866) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 8781713156148537688168) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 1008922871206674467) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 647243) (lf 1144027566593523790) (lf 647243) (lf 647243)) (node (lf 136904835899593) (lf 93467883945996) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9463480452) (lf 3490139) (lf 9463480452) (lf 9463480452)) (node (lf 7583703081) (lf 1116991671687872540) (lf 7583703081) (lf 7583703081)) (node (lf 131956429430984) (lf 116562057658446) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203773485263) (lf 107762072190996) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10805764245) (lf 1597468) (lf 10805764245) (lf 10805764245)) (node (lf 11584834533905444192282) (lf 837764099294576670) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16711885001) (lf 9298239982621621616704) (lf 16711885001) (lf 16711885001)) (node (lf 64328208916533) (lf 846774597486788644) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10773348927599102173218) (lf 1135006073083625524) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115624304816) (lf 98967321215016) (lf 106115624304816) (lf 106115624304816)) (node (lf 942187) (lf 1728700) (lf 942187) (lf 942187)) (node (lf 16846250171) (lf 104465416306736) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 1135039060579942512) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802479628) (lf 123157382692916) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7315742763) (lf 107761535320076) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892837519) (lf 3211625) (lf 13892837519) (lf 13892837519)) (node (lf 11289920812058490978322) (lf 954865381221548060) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 121510330671253) (lf 138554572243056) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 11141382182) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1946378251) (lf 139651063988252) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150619963546) (lf 9150395795362336374814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826971) (lf 8855446078252865290324) (lf 1826971) (lf 1826971)) (node (lf 139104664330421) (lf 127554355527716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1324080283297005574) (lf 15033983072) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 117111478853765) (lf 7379562412976084877352) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 7010402333927667777544) (lf 1597603) (lf 1597603)) (node (lf 9335178535360133824700) (lf 103366038847538) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11342520455) (lf 3473729) (lf 11342520455) (lf 11342520455)) (node (lf 8707655931444491223180) (lf 1116979577059786780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 9298059832039456702516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930661) (lf 96766553096206) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 1080973869248479260) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 8855392020763685584954) (lf 974919) (lf 974919)) (node (lf 132507057660081) (lf 104464342564920) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1279072873654419468) (lf 1116979577060089886) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1135011022429913260) (lf 7822257243650597011486) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1024093) (lf 116009215295500) (lf 1024093) (lf 1024093)) (node (lf 17114783975) (lf 855787294433984550) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338833174537) (lf 878307492936286266) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503843527) (lf 837768498280611892) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 12751192120) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 8707800059272789360708) (lf 1597575)) (node (lf 128104984289445) (lf 1135012667535679552) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 1008908582655885370) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 6493893502061884063756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 3490127) (lf 13624270987) (lf 13624270987)) (node (lf 12819161231) (lf 123156845821980) (lf 12819161231) (lf 12819161231)) (node (lf 6510223433) (lf 116561118134336) (lf 6510223433) (lf 6510223433)) (node (lf 13503584177088541573222) (lf 9002803822876323872788) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14295408773) (lf 3441023) (lf 14295408773) (lf 14295408773)) (node (lf 1098977826827436180) (lf 1144052852273938460) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 9150512907644345892928) (lf 5973385289) (lf 5973385289)) (node (lf 66528306159669) (lf 6567788577942053109796) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15101075617) (lf 837768497676632116) (lf 15101075617) (lf 15101075617)) (node (lf 35738356228145) (lf 9371873817837565493278) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457315920) (lf 116010288349232) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8389615675) (lf 9002812845468741419056) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 130857722298476) (lf 4630814725)) (node (lf 102815948431499) (lf 1080980471888609364) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772246155) (lf 1144030865128407124) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803241) (lf 7674638245168773726220) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 12885426204) (lf 12953460909) (lf 12953460909)) (node (lf 1745107) (lf 138552290541646) (lf 1745107) (lf 1745107)) (node (lf 17114718439) (lf 134150351650836) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942549) (lf 105564055535644) (lf 14563942549) (lf 14563942549)) (node (lf 11585104749883086422042) (lf 1008900885134966814) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007709) (lf 9372081002112122585152) (lf 1007709) (lf 1007709)) (node (lf 136905641320629) (lf 936838887815708708) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99517413531813) (lf 13087752250) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115489988768) (lf 102265856147496) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990885) (lf 14161674320) (lf 1990885) (lf 1990885)) (node (lf 1711436586065756252) (lf 8560226095687728234544) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 1144052856904466556) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 139650057355316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 134149814779916) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435940877) (lf 3162479) (lf 5435940877) (lf 5435940877)) (node (lf 133603213598867) (lf 1135009369000722460) (lf 133603213598867) (lf 133603213598867)) (node (lf 8117540287063797563540) (lf 139654889193596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510992432) (lf 801737501433020464) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3959644171) (lf 10940039198) (lf 3959644171) (lf 3959644171)) (node (lf 106115557187757) (lf 105563719991326) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056395) (lf 9298239993616737894484) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618382004) (lf 846773498109362214) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11342766215) (lf 16107724912) (lf 11342766215) (lf 11342766215)) (node (lf 1026930679425286276) (lf 8855301938875533361192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 9002677715489687502856) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 1044938479589195826) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13490004101) (lf 3227973) (lf 13490004101) (lf 13490004101)) (node (lf 11879669927) (lf 11274616860) (lf 11879669927) (lf 11879669927)) (node (lf 6510223439) (lf 9371954894725486215220) (lf 6510223439) (lf 6510223439)) (node (lf 132507057873069) (lf 104463134605326) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 1080977167783411740) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777875) (lf 8855446063959214129210) (lf 1777875) (lf 1777875)) (node (lf 1085498367919390896) (lf 104466222415934) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10551960982613777399822) (lf 1144003926154002462) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956091) (lf 9297996769550045495326) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980386013) (lf 9396019212) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164312) (lf 107763280150566) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 26940786647049) (lf 1008908582051905594) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 1008905284121002036) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 7231916385199915925512) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 15570108472) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3408145) (lf 13154877508) (lf 90117)) (node (lf 31339370061833) (lf 1135014320964337722) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877828) (lf 12886310976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 9002812823478508863496) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3424585) (lf 1006739467) (lf 1006739467)) (node (lf 11879637135) (lf 954855485616750620) (lf 11879637135) (lf 11879637135)) (node (lf 5436465225) (lf 105565599039546) (lf 5436465225) (lf 5436465225)) (node (lf 139104127590573) (lf 127552879132686) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460787) (lf 1135023662652096540) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728711) (lf 9372062984415078187066) (lf 1728711) (lf 1728711)) (node (lf 111830139851395719213236274) (lf 1062953976402378814) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 105014166282395) (lf 1144021519011135528) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691405471) (lf 8265006123018195828766) (lf 106115691405471) (lf 106115691405471)) (node (lf 1040479) (lf 116011631378500) (lf 1040479) (lf 1040479)) (node (lf 13872496542763149099064) (lf 96768432144426) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597587) (lf 3490079) (lf 8707908152260916215888) (lf 1597587)) (node (lf 8560081976655523119240) (lf 927851487487967304) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 954873083708735560) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803303) (lf 81373255860236) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1946263563) (lf 3473749) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176731369638) (lf 837768490630152220) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132506252353743) (lf 139650862661696) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194347) (lf 103364025581588) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080563219) (lf 92369915805724) (lf 2080563219) (lf 2080563219)) (node (lf 66524279119913) (lf 8264898036627138740254) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272277) (lf 9150539929242110165056) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867093) (lf 8781397866791225835556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 417827) (lf 954862087988478004) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 9371900839435329765406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764448) (lf 14161428530) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16980599027) (lf 1098975073886732336) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 1135030259721961507) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436383245) (lf 1144046258291196016) (lf 5436383245) (lf 5436383245)) (node (lf 8855486620552901755048) (lf 936825693676175372) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301854223) (lf 3539297) (lf 5301854223) (lf 5301854223)) (node (lf 106114751766697) (lf 16107044892) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327135043605) (lf 138552693194836) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 103365100175396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118757994446996) (lf 116559171977244) (lf 118757994446996) (lf 118757994446996)) (node (lf 103916399648939) (lf 6862999530218191224862) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608356753915930) (lf 9372081006510169096264) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028053) (lf 855787294299766820) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 123156577386536) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 6493884492663606050824) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 8707908134668730171440) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577741) (lf 837756396002066460) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 7379562419573154644020) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 10738581518) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435924489) (lf 3441009) (lf 5435924489) (lf 5435924489)) (node (lf 1089973376418857106) (lf 1008911876090232860) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729159) (lf 9150449853951027707962) (lf 729159) (lf 729159)) (node (lf 132507192107241) (lf 1044931881311469616) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550627467) (lf 878307491057238046) (lf 12550627467) (lf 12550627467)) (node (lf 106115557138605) (lf 131951999451166) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321749) (lf 9372081019704308629600) (lf 6510321749) (lf 6510321749)) (node (lf 8523817079) (lf 7674647266661679644710) (lf 8523817079) (lf 8523817079))) (node (node (lf 26940786663461) (lf 16912449603) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912811079) (lf 8855446054063609479208) (lf 6912811079) (lf 6912811079)) (node (lf 7852564549) (lf 6125057697579801018376) (lf 7852564549) (lf 7852564549)) (node (lf 140204578824383) (lf 129754318340146) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 15973449838) (lf 1138821)) (node (lf 97318121824421) (lf 954868685058244672) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 15033794656) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 9127264264) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3375437) (lf 5033517067) (lf 5033517067)) (node (lf 16040468623) (lf 1134999473395925020) (lf 16040468623) (lf 16040468623)) (node (lf 6510223433) (lf 123157785346106) (lf 6510223433) (lf 6510223433)) (node (lf 1135039063399366828) (lf 10738630676) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10182836931262867980292) (lf 3441021) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 1135030259721961500) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826967) (lf 8855337980866691924032) (lf 1826967) (lf 1826967)) (node (lf 16846348531) (lf 1071971071261786192) (lf 16846348531) (lf 16846348531))) (node (node (lf 8191210140627843104918) (lf 123156846370912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 9371810767442782191646) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 1004399484933111844) (lf 2089183) (lf 2089183)) (node (lf 136905708437736) (lf 12617859114) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 129756331606096) (lf 2483101701)) (node (lf 1342104577679573002) (lf 1135017070347386952) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8560262142083443769480) (lf 1144024268058640456) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 10738565132) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 106501) (lf 3359067) (lf 106501) (lf 106501)) (node (lf 1450033) (lf 954862082686615580) (lf 1450033) (lf 1450033)) (node (lf 131955422773448) (lf 136352864600136) (lf 131955422773448) (lf 131955422773448)) (node (lf 140203907735759) (lf 1098981673104474132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237127) (lf 286748) (lf 1237127) (lf 1237127)) (node (lf 11511308769138242388008) (lf 9371702681051725103134) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101272265) (lf 9150593972437638709312) (lf 15101272265) (lf 15101272265)) (node (lf 66528305913909) (lf 7674638258362913259556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1466531) (lf 1008905279020490804) (lf 1466531) (lf 1466531)) (node (lf 106115691323553) (lf 9372062969021915398174) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 1826872) (lf 876645) (lf 876645)) (node (lf 17114816747) (lf 1044938479454978096) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 1144037463741677664) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802479684) (lf 109963242962996) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1925227) (lf 12617613324) (lf 1925227) (lf 1925227))) (node (node (lf 10671480967) (lf 3309923) (lf 10671480967) (lf 10671480967)) (node (lf 1080969475564863656) (lf 864793387331960860) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726246480931749908) (lf 138553498501216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913457) (lf 11007164452) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 131954482479132) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 7822230222052832739358) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056413) (lf 9298167932724164952142) (lf 2056413) (lf 2056413)) (node (lf 136905641074869) (lf 7674728330355460833316) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8412490009117514285188) (lf 14228414548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899512325) (lf 139649252048936) (lf 4899512325) (lf 4899512325)) (node (lf 1925283) (lf 720654014831771656) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703804) (lf 129754184122416) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4899020805) (lf 3375425) (lf 4899020805) (lf 4899020805)) (node (lf 130304812884109) (lf 954849988058529820) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 9150449850652492824628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930667) (lf 846773496498749454) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225023082331226124) (lf 3539313) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 64325255864371) (lf 1144019866924613660) (lf 64325255864371) (lf 64325255864371)) (node (lf 974931) (lf 7822347331036307374138) (lf 974931) (lf 974931)) (node (lf 132507191877809) (lf 936846589766008882) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1279072873654468628) (lf 1008913529518686238) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 864795044787683500) (lf 7084387480700872769566) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 761941) (lf 122604673761288) (lf 761941) (lf 761941)) (node (lf 17114800375) (lf 1062940778772758566) (lf 17114800375) (lf 17114800375))) (node (node (lf 31339370061863) (lf 17046683715) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 9372026945722454507560) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 6494001586253917896712) (lf 15638241477) (lf 15638241477)) (node (lf 1148555359906676926) (lf 127555966140472) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 114361960628286) (lf 1138823)) (node (lf 128104984289447) (lf 1080971125838446656) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 17047060606) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 114358336749576) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3359055) (lf 13624254603) (lf 13624254603)) (node (lf 12819193999) (lf 109962706092060) (lf 12819193999) (lf 12819193999)) (node (lf 794705) (lf 139650460008506) (lf 794705) (lf 794705)) (node (lf 69826572574799) (lf 93468420816916) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408787) (lf 3359103) (lf 14295408787) (lf 14295408787)) (node (lf 846776247694688404) (lf 1144046255204073500) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002143725928598) (lf 7822347334334842257472) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 15973220462) (lf 2007157) (lf 2007157))) (node (node (lf 12953329823) (lf 139649520787582) (lf 12953329823) (lf 12953329823)) (node (lf 17114325151) (lf 9298059819944828796958) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 14966620196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905574121688) (lf 801737494453698608) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 129757942218856) (lf 4630618117)) (node (lf 12550774955) (lf 1008922875703066708) (lf 12550774955) (lf 12550774955)) (node (lf 614411) (lf 1008922876307046484) (lf 614411) (lf 614411)) (node (lf 136904835899561) (lf 846773496364531724) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 94567463469188) (lf 3539291) (lf 94567463469188) (lf 94567463469188)) (node (lf 7583834161) (lf 1135006070465789980) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 123159127523406) (lf 696403) (lf 696403)) (node (lf 17114718443) (lf 114359142055956) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659209) (lf 102265520603164) (lf 10134659209) (lf 10134659209)) (node (lf 11585104751532957909034) (lf 864785697058848798) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777865) (lf 9372026958916594040896) (lf 1777865) (lf 1777865)) (node (lf 112434676557187076642734132) (lf 7674647265562168016932) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10773348921001831055364) (lf 1135014320561684532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115624304800) (lf 7084360464600666636328) (lf 106115624304800) (lf 106115624304800)) (node (lf 106994141370981130044981282) (lf 1540191) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 7674728336952530599984) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3375413) (lf 2617368583) (lf 2617368583)) (node (lf 103915460059277) (lf 1144046259834699888) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124504285399777292) (lf 131953475846196) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7449960491) (lf 114358605185036) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 3228009) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 102816485367955) (lf 1008908577555300380) (lf 102816485367955) (lf 102816485367955)) (node (lf 134705007206549) (lf 139654083887216) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 855777398426681386) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3959660571) (lf 107213927727134) (lf 3959660571) (lf 3959660571)) (node (lf 9224218816401005428890) (lf 9297969747952281223198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 9150593983432754987092) (lf 1728715) (lf 1728715)) (node (lf 134705544077493) (lf 129753378816036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1324114368224616482) (lf 16107044899) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 125908377182341) (lf 7600923341861002149928) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 78074452492296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139544861982818492) (lf 936846584397103154) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13490004103) (lf 3506497) (lf 13490004103) (lf 13490004103)) (node (lf 8707709976289488486540) (lf 1134993975837704220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 8265096207105371308084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 855761998687174670) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 1135017065582231580) (lf 31339638464533) (lf 31339638464533)) (node (lf 581655) (lf 9150539925943575281722) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 114359947362360) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 1135012671898681516) (lf 8264979101420431556638) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761885) (lf 122606285062156) (lf 761885) (lf 761885)) (node (lf 1144050661371822310) (lf 1044938478783889446) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 57728185999399) (lf 900827140340645946) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893165191) (lf 900818893063913524) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 792708304966385672) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 936856480001851448) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 114362363281476) (lf 1204363)) (node (lf 128104447385737) (lf 1144019866924613667) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 1080966176693944378) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 7010402336126691033100) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476885643) (lf 3539279) (lf 11476885643) (lf 11476885643)) (node (lf 16040583335) (lf 131952938975260) (lf 16040583335) (lf 16040583335)) (node (lf 7583965257) (lf 123158187999296) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666995278) (lf 96766955749396) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295670933) (lf 3473791) (lf 14295670933) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 92369580261406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901717) (lf 9298086860234290741312) (lf 8120901717) (lf 8120901717)) (node (lf 68727329415253) (lf 747687701855387684) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 123158188531870) (lf 864790088797028387) (lf 123158188531870) (lf 123158188531870)) (node (lf 1441187619047669808) (lf 8265096195010743402526) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709890896033) (lf 122607358115888) (lf 123709890896033) (lf 123709890896033)) (node (lf 8523833459) (lf 97868346441776) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 134156257230956) (lf 9463472261)) (node (lf 129205167038635) (lf 1135023667417153620) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053955576127045770) (lf 1080987067414872160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789159081) (lf 9002803818478277361676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080497675) (lf 3440993) (lf 2080497675) (lf 2080497675)) (node (lf 16174686381) (lf 13422362652) (lf 16174686381) (lf 16174686381)) (node (lf 1728707) (lf 139651802185806) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 747687708834709540) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563844233) (lf 105557613084700) (lf 14563844233) (lf 14563844233)) (node (lf 105016045559987) (lf 1080958479173025822) (lf 105016045559987) (lf 105016045559987)) (node (lf 761883) (lf 8855365006862502707272) (lf 761883) (lf 761883)) (node (lf 139104664576213) (lf 1044925280483213348) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95119098552453) (lf 12885426211) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 105564391079976) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 14966980688) (lf 1876163) (lf 1876163)) (node (lf 1711436586065690716) (lf 8707800048277673082928) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 13355786375) (lf 3227961) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 756691601501437980) (lf 97318390243469) (lf 97318390243469)) (node (lf 100948774286038799349235726) (lf 7084387492795500675124) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 792721504877281294) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288457225) (lf 3285391) (lf 3288457225) (lf 3288457225)) (node (lf 837768498751226002) (lf 1144016568389681180) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834406036) (lf 7379562422871689527354) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225344864161882050265136) (lf 96767761121328) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10671579283) (lf 13087522846) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472891) (lf 109961766567966) (lf 139101174472891) (lf 139101174472891)) (node (lf 1663131) (lf 9372026969911710318676) (lf 1663131) (lf 1663131)) (node (lf 9150688575524852891828) (lf 7674638259462424887334) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15503532199) (lf 16644333688) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 9150449844055423057960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 792721504474628104) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 1098981675117740082) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 110512261111941) (lf 3260741) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819243179) (lf 837761893560287260) (lf 12819243179) (lf 12819243179)) (node (lf 7583965263) (lf 9150666023434607001652) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639725) (lf 7674728318260832927758) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3473785) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751741530148) (lf 1117005965339246620) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1827033) (lf 9150593969139103825978) (lf 1827033) (lf 1827033)) (node (lf 1085498367650955440) (lf 114361827065936) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10551960982613777367054) (lf 1144021518340046878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 9371783745845017919518) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353237) (lf 122606285078542) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543863466164280) (lf 114360350015526) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 57727649128485) (lf 1008913531397734458) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 1080962878159061044) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 7674638242969750470664) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 15838576696) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3440913) (lf 13960183888) (lf 90119)) (node (lf 57728186064937) (lf 900825489529700416) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 13423181896) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 103363220275208) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3457353) (lf 2885787659) (lf 2885787659)) (node (lf 16040468647) (lf 1008898681950502940) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192783) (lf 109963645616186) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416036) (lf 129751902421006) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 29139004465157) (lf 3375485) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517816152213) (lf 1144030862041055260) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 7600959383852160712768) (lf 2023635) (lf 2023635)) (node (lf 16577896691) (lf 12751994942) (lf 16577896691) (lf 16577896691))) (node (node (lf 88521357582479) (lf 1409187) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200686117051) (lf 8855301933377975222302) (lf 140200686117051) (lf 140200686117051)) (node (lf 778271) (lf 116012436684880) (lf 778271) (lf 778271)) (node (lf 136905775554793) (lf 97867943788586) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 8781695128555888640080) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 1008916280780783688) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7969930299079227113608) (lf 1008916279237279816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 792721504743063564) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 106507) (lf 3490133) (lf 106507) (lf 106507)) (node (lf 1071953479747289230) (lf 864790088797028380) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353737) (lf 113263120072776) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 936830091722686484) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080563207) (lf 107213658325020) (lf 2080563207) (lf 2080563207)) (node (lf 66524816023593) (lf 8855193846986918133790) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564368585) (lf 9298113881832055013440) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867061) (lf 91270471270436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1351843) (lf 954870335466537012) (lf 1351843) (lf 1351843)) (node (lf 175926222979120) (lf 9150666011339979096094) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976714698912) (lf 14966734898) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 16980599019) (lf 11811618864) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074117765) (lf 3326251) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1135030259721961539) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315529741) (lf 1144050656337707128) (lf 7315529741) (lf 7315529741)) (node (lf 9150634525732254580904) (lf 9395699724) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671480971) (lf 3162467) (lf 10671480971) (lf 10671480971)) (node (lf 132503030833321) (lf 16643981340) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632900) (lf 139652204838996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 855774099891798052) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118757323341960) (lf 116561319460892) (lf 118757323341960) (lf 118757323341960)) (node (lf 103916399648923) (lf 7084360459103108497438) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827037) (lf 8855392031758801862734) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 1098981674178215972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 125906229502117) (lf 13825761358) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 131952670539816) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 846753704886501384) (lf 1892515) (lf 1892515)) (node (lf 139104664527037) (lf 8781695110963702595632) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 864777994168942620) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 7600923348458071916596) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 6493992582353198022670) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219405) (lf 3457393) (lf 5436219405) (lf 5436219405)) (node (lf 1482805) (lf 1080969471201902620) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 9298023806540972556346) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 11812470832) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 837756402512576650) (lf 900827138461597726) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139101174472885) (lf 136350046027806) (lf 139101174472885) (lf 139101174472885)) (node (lf 794717) (lf 9372081032898448162936) (lf 794717) (lf 794717)) (node (lf 8523800691) (lf 103365233541158) (lf 8523800691) (lf 8523800691))) (node (node (lf 31338833174565) (lf 16913031292) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899528711) (lf 9150593959243499175976) (lf 4899528711) (lf 4899528711)) (node (lf 6778560549) (lf 6493992579054663139336) (lf 6778560549) (lf 6778560549)) (node (lf 140204310388927) (lf 134152364916786) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 16376103028) (lf 1204357)) (node (lf 92919941079177) (lf 954870336271843392) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 16107536496) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 936852085713534984) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 12819194023) (lf 1144006672784883740) (lf 12819194023) (lf 12819194023)) (node (lf 7583965257) (lf 131953878499386) (lf 7583965257) (lf 7583965257)) (node (lf 1957999) (lf 846766899831537684) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 3473789) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702859460773) (lf 1144037459110920220) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023623) (lf 9150485886046581620800) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 13959954512) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140627843104910) (lf 123158389948512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 7600959365160463040542) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 122606552809508) (lf 1826975) (lf 1826975)) (node (lf 136905708437720) (lf 114360618450986) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 130855843250256) (lf 4630585349)) (node (lf 1342130966965346338) (lf 1144024269602144328) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8560262142083443753096) (lf 1080977171810222158) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 90169349013516) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 237581) (lf 3391835) (lf 237581) (lf 237581)) (node (lf 4362477609) (lf 1008905279020367900) (lf 4362477609) (lf 4362477609)) (node (lf 131956429430990) (lf 138551887888456) (lf 131956429430990) (lf 131956429430990)) (node (lf 17114734831) (lf 12617678868) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546515) (lf 1335324) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 810742501530304542) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 9298167925027583557696) (lf 16711950553) (lf 16711950553)) (node (lf 68727329300565) (lf 8560081973902582349860) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1351717) (lf 1116991674574110772) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 11544100904) (lf 106115557105825) (lf 106115557105825)) (node (lf 876647) (lf 116011228954686) (lf 876647) (lf 876647)) (node (lf 17114816699) (lf 12617908272) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221798021) (lf 3162419) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 1117024659922944112) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249052440094292082700) (lf 113261777895476) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7449976939) (lf 104463000387596) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955783) (lf 3342691) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 900822184887795740) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 139653010145376) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856716849) (lf 91270202982438) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080612379) (lf 136352529055772) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029098) (lf 8264952079822667284510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810587) (lf 9371954909019137376334) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 8707800041680603316260) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8412526037914533249156) (lf 14228676692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 7084387486198430908456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 6493893499862860808200) (lf 1990851) (lf 1990851)) (node (lf 1139548161054572732) (lf 130853695766576) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4899282953) (lf 3408193) (lf 4899282953) (lf 4899282953)) (node (lf 6936768500368374268044) (lf 1008893184392282140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 9298023803242437673012) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194667) (lf 7010555459613533536270) (lf 7584194667) (lf 7584194667))) (node (node (lf 1225023082331226120) (lf 3359091) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 29140480991253) (lf 927851479636181020) (lf 29140480991253) (lf 29140480991253)) (node (lf 679959) (lf 9150512904345811009594) (lf 679959) (lf 679959)) (node (lf 132507057856721) (lf 11946688562) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1279072873654468620) (lf 1080971123556745246) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1135012671898730676) (lf 7379535385880762466334) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8389369941) (lf 14161084424) (lf 8389369941) (lf 8389369941)) (node (lf 16712130791) (lf 1071947978161717286) (lf 16712130791) (lf 16712130791))) (node (node (lf 26940786663433) (lf 17047249022) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 9298275998224501112872) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 747672308692598792) (lf 15638241445) (lf 15638241445)) (node (lf 1148553160883421374) (lf 134153036005432) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 134153170223166) (lf 1204359)) (node (lf 128104447402121) (lf 1135012667535654947) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 900822191598796858) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 127552476479496) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403045515) (lf 3408207) (lf 10403045515) (lf 10403045515)) (node (lf 16040583339) (lf 113261241024540) (lf 16040583339) (lf 16040583339)) (node (lf 925777) (lf 109964048269376) (lf 925777) (lf 925777)) (node (lf 69826438324303) (lf 6567833605142233874452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319574692) (lf 1135043453861691420) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 8265069192104676802624) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 16375873652) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15100813471) (lf 12080930868) (lf 15100813471) (lf 15100813471)) (node (lf 1144019871287689374) (lf 9371846796239801221150) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1585320401457348696) (lf 950373881725190182) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056315) (lf 846774598292095024) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 130857453863016) (lf 2483200005)) (node (lf 11611234443) (lf 1008922871206674499) (lf 11611234443) (lf 11611234443)) (node (lf 15772278987) (lf 1080980470345105492) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 7010555458514021908492) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11543879818) (lf 3318163) (lf 11543879818) (lf 11543879818)) (node (lf 1369155863667154984) (lf 1144013269854748700) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 942163) (lf 131955220676686) (lf 942163) (lf 942163)) (node (lf 16040943823) (lf 127553281785876) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805764233) (lf 107214866432028) (lf 10805764233) (lf 10805764233)) (node (lf 11585104751532957909018) (lf 900814494077878302) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2040025) (lf 9298276011418640646208) (lf 2040025) (lf 2040025)) (node (lf 139104933028083) (lf 97867541135396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88255274414891845003001860) (lf 1144013272338382900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305052832) (lf 8264952085320225423400) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892581) (lf 1827004) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347548) (lf 8560172052492199690288) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884139) (lf 1135043458626453624) (lf 130304812884139) (lf 130304812884139)) (node (lf 12249124504285802430476) (lf 136351522422836) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7181262891) (lf 127552744914956) (lf 7181262891) (lf 7181262891))) (node (node (lf 1006739465) (lf 3342697) (lf 1006739465) (lf 1006739465)) (node (lf 133603213615283) (lf 1080966172666970140) (lf 133603213615283) (lf 133603213615283)) (node (lf 134704470204565) (lf 138555109113976) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 936842191719497770) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959676955) (lf 810737553727979550) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 9371756724247253647390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 9298167936022699835476) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513108) (lf 134151425392676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10847144904496058220550) (lf 16107462768) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026937276696404162) (lf 7822284270745919422504) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315726437) (lf 6567707497755597504520) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 11945836594) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261111943) (lf 3522881) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709974640019669132) (lf 1144001175226662940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 9150593965840568942644) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314408036) (lf 936852086116188174) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 3408249) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 1144024264971190300) (lf 64325255864357) (lf 64325255864357)) (node (lf 974871) (lf 9298113878533520130106) (lf 974871) (lf 974871)) (node (lf 1085498367919587504) (lf 127554087092280) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10551960965571011592206) (lf 1134996726899245086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 8855274911780210950174) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1062926485121818636) (lf 8389369885) (lf 8389369885)) (node (lf 2039929) (lf 12617826342) (lf 2039929) (lf 2039929))) (node (node (lf 57727112241161) (lf 954865386523361338) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 927840490828185652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 846773496096096264) (lf 16443547845) (lf 16443547845)) (node (lf 3252619) (lf 13153894456) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 127556503011396) (lf 1335435)) (node (lf 128104984289417) (lf 1144019869408149568) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 1116994973712973882) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820872) (lf 7674485122781442850828) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 16040386703) (lf 136350985551900) (lf 16040386703) (lf 16040386703)) (node (lf 7584096337) (lf 131954281152576) (lf 7584096337) (lf 7584096337)) (node (lf 13503584176538450182222) (lf 846774596413046804) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319459988) (lf 6862945487022662680606) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288969) (lf 9371873836529263165504) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415221) (lf 7674593222366639472676) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 8855392005370522796062) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709622460577) (lf 116011094638640) (lf 123709622460577) (lf 123709622460577)) (node (lf 8523833451) (lf 103365904629808) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498123) (lf 1144030866671910996) (lf 129204227498123) (lf 129204227498123)) (node (lf 7315480645) (lf 1117015864433901664) (lf 7315480645) (lf 7315480645)) (node (lf 136904835670185) (lf 96766418878476) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5301723147) (lf 3473761) (lf 5301723147) (lf 5301723147)) (node (lf 12953460905) (lf 13825064988) (lf 12953460905) (lf 12953460905)) (node (lf 1990867) (lf 123159530176596) (lf 1990867) (lf 1990867)) (node (lf 17114718415) (lf 792723705108496420) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563942537) (lf 109962102112284) (lf 14563942537) (lf 14563942537)) (node (lf 105016045559979) (lf 1116987276192055326) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007691) (lf 8265096218100487585864) (lf 1007691) (lf 1007691)) (node (lf 139104664576181) (lf 1062939679261130788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125905692598437) (lf 12886237248) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 109962437656616) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 15973736558) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347548) (lf 8781587024572645507120) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 94568603435036) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465358) (lf 8264979113515059462196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 855771899660582926) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435940873) (lf 3342703) (lf 5435940873) (lf 5435940873)) (node (lf 1089973376486105250) (lf 900825483422728220) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 9002984002601856041108) (lf 7600923351756606799930) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510795824) (lf 103365905481776) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671579275) (lf 837759151492251678) (lf 10671579275) (lf 10671579275)) (node (lf 103916399665325) (lf 113260301500446) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056347) (lf 9372081013107238862932) (lf 2056347) (lf 2056347)) (node (lf 9298262528114529304756) (lf 8560081975002093977638) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15503515783) (lf 16644595832) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276495052932) (lf 9298023796645367906344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 855771899257929736) (lf 7852630117) (lf 7852630117)) (node (lf 14093884494345342271550) (lf 12617924658) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13490266249) (lf 3342661) (lf 13490266249) (lf 13490266249)) (node (lf 11879669903) (lf 864783491727163420) (lf 11879669903) (lf 11879669903)) (node (lf 663631) (lf 9298276004821570879540) (lf 663631) (lf 663631)) (node (lf 139104396091621) (lf 107761669537806) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013756563) (lf 3506553) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741415444) (lf 1135020364117164060) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777863) (lf 9150666026733141884986) (lf 1777863) (lf 1777863)) (node (lf 1085497268139327664) (lf 134153036365940) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 86441664369572064459407374) (lf 11275624488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 7379562407478526738462) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553499295956) (lf 14161133582) (lf 138553499295956) (lf 138553499295956)) (node (lf 13872496543863466033208) (lf 127554489745446) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31338833158153) (lf 1080971125435793466) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 1116991675178090548) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 8560081958509419560968) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 16375513144) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 15570796648) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 900827140743299136) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754491495030974873608) (lf 13825835086) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257831) (lf 1044909887320424456) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3490121) (lf 5033271307) (lf 5033271307)) (node (lf 12819243151) (lf 1080956277062172700) (lf 12819243151) (lf 12819243151)) (node (lf 6510223439) (lf 113262180548666) (lf 6510223439) (lf 6510223439)) (node (lf 1080994218402152620) (lf 130851414065166) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46731190509573) (lf 3391869) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573477) (lf 1080987063388209180) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 7822320312737077985344) (lf 1728663) (lf 1728663)) (node (lf 16846332147) (lf 936856485370658884) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014166282383) (lf 1597612) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 9150449838557864919070) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 129756533358700) (lf 1843423) (lf 1843423)) (node (lf 136905641238745) (lf 11408965674) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1089541) (lf 3178789) (lf 127557308317776) (lf 1089541)) (node (lf 1044931881915941000) (lf 1080973874818842696) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560226109437932765320) (lf 1080973873275338824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 936836692819181580) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1946263563) (lf 3539285) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176731369614) (lf 900818886352863260) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1080987069898670280) (lf 123158724870216) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192058063) (lf 9932570644) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237139) (lf 13087637532) (lf 1237139) (lf 1237139)) (node (lf 1405158271937314856) (lf 9150341752166807830558) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 16711885013) (lf 9371900858127027437632) (lf 16711885013) (lf 16711885013)) (node (lf 66528306045013) (lf 93469494558756) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1368227) (lf 1008905279020367907) (lf 1368227) (lf 1368227)) (node (lf 106115691421873) (lf 9372026940224896368670) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976446263456) (lf 116012436029496) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 16980598971) (lf 855787295105073200) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511147) (lf 1135030264486920288) (lf 103915728511147) (lf 103915728511147)) (node (lf 6241689613) (lf 102266661453876) (lf 6241689613) (lf 6241689613)) (node (lf 9150666052579047833768) (lf 936852085981970444) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124955787) (lf 3195235) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607917) (lf 16912449564) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762089264516544363790356) (lf 131956428636256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 936838893184614436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118757994446984) (lf 123158389325852) (lf 118757994446984) (lf 118757994446984)) (node (lf 138001394393267) (lf 7379508364282998194206) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810643) (lf 9371900865823608832078) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 12617809956) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6641602578041397330052) (lf 13826023502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5704851525) (lf 136350717116456) (lf 5704851525) (lf 5704851525)) (node (lf 1990891) (lf 7010393326728413020168) (lf 1990891) (lf 1990891)) (node (lf 139104664395965) (lf 127555160834096) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7305658333200028598407) (lf 3211583) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 900806791724777500) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717199) (lf 7822284277342989189172) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 7010510423617259749390) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5436219401) (lf 3482023) (lf 5436219401) (lf 5436219401)) (node (lf 31339638579237) (lf 1116998268757737500) (lf 31339638579237) (lf 31339638579237)) (node (lf 729111) (lf 9371810782835944980538) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 103366039699506) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1279038238836817932) (lf 954852741804097566) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 139101174472877) (lf 138549069316126) (lf 139101174472877) (lf 139101174472877)) (node (lf 8389402717) (lf 1004392885984198664) (lf 8389402717) (lf 8389402717)) (node (lf 8523800679) (lf 936839987327336486) (lf 8523800679) (lf 8523800679))) (node (node (lf 22542605918217) (lf 17046683683) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912860231) (lf 9298167911833444024360) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 8560027915313891016712) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443678942) (lf 104466221613112) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 7674728344649111994430) (lf 1335429)) (node (lf 128104447402149) (lf 1080969474624847936) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 16644407416) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 12617580552) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 3457357) (lf 10403029131) (lf 10403029131)) (node (lf 11476983951) (lf 98967589650460) (lf 11476983951) (lf 11476983951)) (node (lf 663625) (lf 136351925076026) (lf 663625) (lf 663625)) (node (lf 69826572574823) (lf 7674584206371291693076) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182981059645083369476) (lf 3506557) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702859460757) (lf 1117024657037197340) (lf 134702859460757) (lf 134702859460757)) (node (lf 1630359) (lf 9298059838636526469184) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 15570567272) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191210140627843072142) (lf 136350985904248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 8855337962174994251806) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 950373881590972452) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933528) (lf 130853293113386) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 134154378182736) (lf 1409392645)) (node (lf 1342130965958639626) (lf 1008919579315667022) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1663051) (lf 1117005968829251662) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 91268860657676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 94567463469188) (lf 3473755) (lf 94567463469188) (lf 94567463469188)) (node (lf 62126769446953) (lf 1080962874132037660) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670280) (lf 139651399532616) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194319) (lf 104463537258516) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546503) (lf 548892) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 11544018974) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843417) (lf 9150666030031676768320) (lf 1843417) (lf 1843417)) (node (lf 68727329169461) (lf 96768029491236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10773132748219717271556) (lf 1116999922052169780) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 869299194305052832) (lf 1116987276863143976) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 942183) (lf 1540179) (lf 942183) (lf 942183)) (node (lf 16846315707) (lf 7231979457584931782704) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7231862348606289805445) (lf 3227955) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1117024662070427760) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688330010636) (lf 116560312827956) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7315742795) (lf 7674728317161321299980) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3178857) (lf 13892706439) (lf 13892706439)) (node (lf 32439150206995) (lf 927843783054671900) (lf 32439150206995) (lf 32439150206995)) (node (lf 134705007206597) (lf 136355548954736) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722695761) (lf 1044926383753330726) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946378259) (lf 138551552344092) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029082) (lf 8855247890182446678046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056415) (lf 9298276019115222040654) (lf 2056415) (lf 2056415)) (node (lf 139104664461493) (lf 114360215797796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8412526040113556504708) (lf 15033720928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 9371783751342576058408) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 846754804398145544) (lf 1990819) (lf 1990819)) (node (lf 1139548160517701820) (lf 134152230699056) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 9740205152082650513412) (lf 3440961) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709976289488486564) (lf 1080950779503951900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 9371810779537410097204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389501035) (lf 7674638246268285353998) (lf 8389501035) (lf 8389501035))) (node (node (lf 1225023082331209736) (lf 3277173) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 64324987412517) (lf 954873077803057180) (lf 64324987412517) (lf 64324987412517)) (node (lf 778263) (lf 8265096210403906191418) (lf 778263) (lf 778263)) (node (lf 132507057856689) (lf 12617777208) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10478164980977407000588) (lf 1116979577059827742) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1135012671898730668) (lf 7600896314765679738910) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6241820701) (lf 87970326142988) (lf 6241820701) (lf 6241820701)) (node (lf 17114783987) (lf 11140530214) (lf 17114783987) (lf 17114783987))) (node (node (lf 57727649128487) (lf 864793393975787578) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 12081004596) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 8560036922513145774088) (lf 16443613413) (lf 16443613413)) (node (lf 9408965512754617893054) (lf 1540152) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 8560226106682844512324) (lf 1335431)) (node (lf 97318121808009) (lf 1135012670153392192) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 927843789363068986) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 720654015100207116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3457359) (lf 11476787339) (lf 11476787339)) (node (lf 16040419471) (lf 116559775957020) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 113262583201856) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291535) (lf 792714902036152340) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12147925125) (lf 3408255) (lf 12147925125) (lf 12147925125)) (node (lf 1098981675319574676) (lf 1144050653250650140) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288981) (lf 8855365002464456196160) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 6494001601647080685604) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 123708011454623) (lf 13087703092) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 9150512888952648220702) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348688) (lf 14161362986) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8523849851) (lf 7674647272159237783600) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 134155988795496) (lf 4630683653)) (node (lf 15772000427) (lf 1008922877850550356) (lf 15772000427) (lf 15772000427)) (node (lf 13893197963) (lf 1117009267364134996) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 7231916387398939181068) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11543879812) (lf 3375457) (lf 11543879812) (lf 11543879812)) (node (lf 11879686313) (lf 12482723868) (lf 11879686313) (lf 11879686313)) (node (lf 679955) (lf 136353267253326) (lf 679955) (lf 679955)) (node (lf 140203773452495) (lf 129752305074196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805747849) (lf 105557411520540) (lf 10805747849) (lf 10805747849)) (node (lf 11585104751532957843482) (lf 927836091842150430) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761931) (lf 9372062987713613070400) (lf 761931) (lf 761931)) (node (lf 136905641320661) (lf 103365099323428) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773348927598900822020) (lf 12483584058) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115624206496) (lf 9150395800859894513704) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925349) (lf 13959323728) (lf 1925349) (lf 1925349)) (node (lf 1711436586065756268) (lf 107763951239216) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 1144050657881211000) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 138550545711156) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288457229) (lf 3342701) (lf 3288457229) (lf 3288457229)) (node (lf 133602810945683) (lf 1116994970222805020) (lf 133602810945683) (lf 133602810945683)) (node (lf 9003002018649834406084) (lf 139654620758136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 11409817642) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959644179) (lf 878300893987373086) (lf 3959644179) (lf 3959644179)) (node (lf 106115557187765) (lf 102265185058846) (lf 106115557187765) (lf 106115557187765)) (node (lf 1728667) (lf 9371954912317672259668) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618513076) (lf 792724797640802342) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10847144904496058220550) (lf 16107044931) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 954873085387358340) (lf 8265006128515753967656) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852597349) (lf 666607515399782408) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 855787295239290930) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11342520453) (lf 3547567) (lf 11342520453) (lf 11342520453)) (node (lf 8707709976289488437388) (lf 810740295393411100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 9298167918430513791028) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091627) (lf 12617629710) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864341) (lf 954876376337989660) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038938879508502) (lf 9371900854828492554298) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8892402629997261095088) (lf 1310776) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960982613777399830) (lf 1135014319085289502) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 9150422816960100646942) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305045) (lf 9395920908) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077753) (lf 104464745218086) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31339370061861) (lf 954870335869190202) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 954862088592457780) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 7010555456314998652936) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 13959299128) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 129755526299716) (lf 1597579)) (node (lf 792726454291169416) (lf 1144019866924638272) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107668971721) (lf 1144016571477246010) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820840) (lf 78074720927756) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583311) (lf 139649520484380) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573321) (lf 136352327729216) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 7674647256766074994708) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 3539327) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953542185) (lf 7084306415907579953182) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120967257) (lf 8265096213702441074752) (lf 8120967257) (lf 8120967257)) (node (lf 64329148440629) (lf 8560036937906308562980) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 319523) (lf 864790088998453300) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 9150539910550412492830) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764496) (lf 14161412144) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8523833403) (lf 936845484885475376) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 12550758539) (lf 1080987068958376032) (lf 12550758539) (lf 12550758539)) (node (lf 7315480589) (lf 1144037462198173792) (lf 7315480589) (lf 7315480589)) (node (lf 9150666052579048063176) (lf 97865930522636) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2080497671) (lf 3490145) (lf 2080497671) (lf 2080497671)) (node (lf 16174686377) (lf 14227767324) (lf 16174686377) (lf 16174686377)) (node (lf 1728659) (lf 131955623329876) (lf 1728659) (lf 1728659)) (node (lf 9372026984762366017742) (lf 801730904363253796) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87970997764232) (lf 109964249595932) (lf 87970997764232) (lf 87970997764232)) (node (lf 105016045559963) (lf 1144008873956327454) (lf 105016045559963) (lf 105016045559963)) (node (lf 614427) (lf 8855446071655795523656) (lf 614427) (lf 614427)) (node (lf 134706483601589) (lf 1071946878650089508) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517145063557) (lf 12885450816) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 113260972589096) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 5239505895649074839560) (lf 1925351) (lf 1925351)) (node (lf 1711436585663037532) (lf 9002947953457562779696) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 810734797835190300) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929432590) (lf 8855274923874838855732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 936836692953399310) (lf 16846282987) (lf 16846282987))) (node (node (lf 5436219407) (lf 3375473) (lf 5436219407) (lf 5436219407)) (node (lf 1089970077883973778) (lf 927847081589604380) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002017000365523092) (lf 7822284280641524072506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488242360368) (lf 855780696961564720) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550660251) (lf 878304192522305566) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021045) (lf 116558836432926) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224371956932425629850) (lf 9372026976508780085344) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040562678857908) (lf 96768163708966) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1035920284480454790) (lf 16912449571) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 9371810772940340330536) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 936836692550746120) (lf 7315693637) (lf 7315693637)) (node (lf 115457101795695841518534718) (lf 104465550524466) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 900812293645844612) (lf 3375433) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040468651) (lf 900812289282998300) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412361) (lf 9372062981116543303732) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 8707800029585975410702) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 1144027563506122780) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023641) (lf 9372026955618059157562) (lf 2023641) (lf 2023641)) (node (lf 7852679219) (lf 1540256) (lf 7852679219) (lf 7852679219))) (node (node (lf 88521357615255) (lf 13087604776) (lf 88521357615255) (lf 88521357615255)) (node (lf 11732696719620923932702) (lf 7600923336363444011038) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 794719) (lf 14161182740) (lf 794719) (lf 794719)) (node (lf 113643491687329514818043960) (lf 129753513033766) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57728185999397) (lf 1116994973108994106) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 1144013272942362676) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 96766150443016) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 1098982775300456510) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p42414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c0c5855d0fd146168c2881ca3731eac3d485d28e2312f43d48710a16712e485951b78b161eb41c887eea36b12e426d51b38ace15fc43588b7120a0e842cb86d30f7546c6439882302f1135e25c84d6a35f230445f50ff8cae1b8c87f42db81f20b6a8d6c15302d546ae1ba83a0a353162c1c991a78d5a1fb28d2c12f07de144a8d1c5790f9944ce3169132a34320748cfc915233b21ac1d0519b816a46660568e4aa32f139c2ca51959fba3d1c1738feea3271cdc3a391918d661ae42e9518f8e721d242e9518d8d5a1f9a89dc4b32275462e2f4875ca3131e643dc46a58d3e1a942e951878a6a050a8c1c5832305461648a88b6a28b160c8a251838b2a22dc48a9145903a244c8a251698b0645a28a3c575228d45be2c3916ea303411c8bfc39f22fb22fc4608872a2f714c431b8790a2f322dc8bbc915122545d606a8168a2e704248a851718482174a8a3c37b228d45760b5915d103145be29385770b4545b63ec8913122a21ac1cf516b86f616148b4c5672232452c48384e5121222e42ca513d8b0e44f28b3c3eb085545964848906a2c716141bb815502ed458648588a10991457e45c9046a2bb23048adc90f0f714566205889f913e455e4848880a2ab1ee48a9d07b208d44e629a9138914323e445051518ade4536259914ca29f0dbc3a2836aa29b145c2649089208d452e2c1879722321f648a4c9071212245a8a3c5830f2e44644838909103e245c8a2c17709ea1f628a1c38f0fd145063d6876b227f162c1c287e8a27b14b4892513b8992228447c881502d544e60c98129028544de30087e6a26b1ee42ca907ba0f6241a899c76b0b16188c2e987ab0d3e1f9a898c4b90e8e19842e9512f8a821ee2896c7130f7144ae39a87410ba5208e4608822a25341f40b551279212204a892c5790b45448e03480eca24322fc46088fca23f0e7c88ec81d2237245443551198f2e1ee288bc16b222b2074889c91510214446094904c8b43161c2d0510f8ed61d2c293878ca21b05740c541b3807206ca308c43720d1183e308860f0a2542e60d386112171442e11b85d2a21308cc1b951078bea13543af51058bce1902881c5e90c8144062f584190c8943fe2f386869063067419790ca816f17bc3e640b5816a002c05b482d8e1a144a0e9c511028906d60ce885710ba240446d8831105a074c0e885a9000206d287cc1ab21f143f62fa8756a1f7194c87b4b2189fa13fc59050f981f20c2485748599052240c42c50f7811208ba406c80d11b620b287ac57709b543ce298863d0f1d43c68588826a1df434441350e98d8643a2876c3bb09860f32875c377168141060d59040a1d3193433a50e78a4a144a872c5e90c85438e02584d5023d438620c8642a17301940ef508f8096423a3c9c8470da20ad23c5c78b09fe1e4a41ed0b91079234e47888d2a1bf058c0b08024a1bb0e041a550db908220d40ea47f18fe2001a86cc19f0bfe074a86bc5fb0d96187a426c90110991f4e42788f110811f2e3e5854b0fa54356030851287bb0efc1ee50d380ca144a477c6010c85235e300864090f721ec46d88ee8feb021411788410fea213c16847fb8ff6235a868c9011061433e0d2804d0bf2073241ac7f5106943368658651108a23362d987fb1199182e1e0806108d2182c1fa50cb8ca208b2864c685218f196432d855ea18b0ad4861c8311202211a860c7090ead42fe042822aa17b069438485f7039e003416f4833906620fe481883ea177213485cc90110ad42de1df804d0bf20f6285ac43108b542ce29384dc901f067c0e947f9821e1fe440750b1920220f243cc8f110f142be38482e0a15b069402685f9039520ae478882a9193178401a81b68d171fd446485b28b4315dc29185a08d131a242db868a83ab068402981d4a15703b40bc90a99002429e48a881ca14b17c43e450a38e120c1c3ad50a1891e125423e8d3a885b01442164baf975e1864614509f844a087c2f6863ea13b02742af4ba58e1217a43aa4b4f8ec61e04593c3a311ee23e44374b218b0e16743f3855908d519263248b211722185c5c7488591ce2212592cb4716a218545a746498c922c9c30a8b248c93186430d8ba48c8f19242da86469bcf07bc0f18de6a137161c29685a2a133162483550978122092405744198832103428950958f621ebc2e95093a0ae0644848c15d004910b62fe81d6884f10b427e8426a11f0efc26a85f507b91986330865f0abd42362998144a11714cc0a350899172421e484889ea10b15bc263908382d2420645088f9102941fe2b481690b2641f6409907b921222e283cccc70ce6332a83bc4310899226621b84728fc3162c28987e10abd1ff63fe8898a0eb0664532507382360512277c4f509de1f62838c233056e0a9a837c7a704660d841a8506d8b0e127c835c3eb08e141a61f58587093e11b2833c7ad0fd541963d387d0a0c70a5c1a850619bd637cc0f98dfca0bf14d40a3505d8b0a05543cf8179069b1f6441188c1123905260a98334827f0524280813e86970d342ae834aa0b7194433a50598bf6194c34d5057825a056c0c850558bd218fa829c321073d41461598495015a03aa827c67b0d06174a826c15f0315412e28684ff209301f421450478afe145c2b18594a08b1594249844ca087023c049855ea08303e416f503f833a06ca81ec0430161) (q (ReplayFast.packedGroup 6 0x300c91688970a424ac244bc4e309ce11d42c28bad06f605dc40e8821122a239c4358897216a0ab416592ad093e4ae46208c2f0186475295cc32507454ab65d682ad0c8e4a7c95650b586f6138c23a858509464a7c61780c321694a7e19282ad074548b660791e30a5e161c2bc859f245a4a7c95bc2cb175a300c957c2ad064a3e92613cbad064a0ab432392af184e186c7d052af8c2e3f1a94fc475248a300c8f185790b0a2eb48fe84a3255e30a461782ad01860f84218929f24d14abe8f1857923fa49146018bad255e4ad6156806d180e030c959d26701da201644188f910094ac68f1857923fa4abe9488c2aa45b491460191e3175a48b4156927aa55b30a462086191f8d48b61bd85790b0e167c0a6858523fa128c91692ab985e4aa615680c302f242a4934522d86f6161419282ad169e0e8c30d886b1842245491651b1855a030c8d8839aa54f0f84204529f88b64a364498800a45f15cc917524b8a4e472a8f1d1e3181544ee2b7913aa3c74a349258517175a4914601929f254e14d45f791e318114a9e3a2874317ed492e94692451806492c5d652a38f221814289524b8a6a4a7c95187a717de0d7c8f18c092496304c926c76b0f19492e2b48585130a261c9258c0d0b2a22ec47c8883117e230447488b91212223445b891512262074157814d06f6460c0bb81790a7a048427984f501721f743468693180e162492692a70a1a11cc2a487d10cd202b422852a7930a261c9258c0d0f1e184c953524d88ea125c92652a78b121b8433487d10a8e144c1f58c05254b0f1c20152a38e8a2fba94fd29f0f4e304c950c38f249d4a7e2b4814d0b0a0dec8cb9294a53b04240b5529b821244ea3fbc007116a1fda94ccc4525231e9c948528da51a303a94bc75123c54a5618f839e89b712e42bd84daa5270dec1cf528da48a300c0b9819b25194a461c79272a4c30dd4930528f8dc61f2a946cbad064a3bda945c2091bd14a26259810109914a1e45c92859212204c0b65283820202840b4528186be3bfa93fd127100549f647b88f924ad491692291bd165d49762b9925c966f1e04349925f11f5229646088a496672cf45998587175a14bc2cf82ad166e49ee16580b5015a38f259bc47523fa128c59a8b3700da499c056888901de202643b88089127245444952798f4e0d7c3a287cca4ef0c9460752758c2e2d3a8dec587032a46f2939c58b24c149c62a0853902d549be178816aa39712e48e5526d890e15a42bf843124d22004403891511ce224c45e845b09c6164a935c4b30a360424395856f099149a6056847d01d5499e30d852100da0f842418408a4cb15fc8f3917d20a54916922835f17de300c5d6831f18162eb4928c57f0ad24942931c57f2485498635687eaa4bf1b7c472c8e711c949760568170a4b71404288878ca4b31db4929c6230f1149169229253165d47fe2bf91fea4af21bc1d252558e9e1f42929c7a70722057c1a8815f0722162c0948191052e419a927c58b0ed61fa2922cc13248a300c9278b2ea4971f2c925878ca3971d0c8e55251855a0e9443988c1117e124c2cb524f871a302c3d3815f06a20d3c0d5858d175a303c927831f130e2fbc09485350e8a0b4c0c891e30172025c60482ad208e230c43b8809019603440128c07022e121c891d1230289493e0af858d0b062eb4094819101a215a460382ad090e491c2cb51e3897215ec8f1524da1323012830cf5d04124182925c67d0cee471a922cc13248a300a924c2ad1759491e45f88c110e60e92922cbad064a160c6059243a3ce22fc460887324830ab41d251ffa3fe479a88fc585223d48fe25c91e2a44f1df49138906a47b4594436523b86fa0d362c1834ca473482c3be516d8b0645b291bc797246548d608a83170e7e1d4c2e94115823a045401252338e4a4812918c615081148be0568168a45b20740618178a3cb15fc2b3879723c948ae408816ca45304242b7872b2275489e48488f4a2bb1c948ae52259032230448752238f32488639287b8a3b347643bc434d869a05da90fc529028547c62c591f0a43b152c2a6834ea43712cc39184c8a4331d8c1bc916ca42f05dc88ed11d0745446e88d83a0a42b035c1d05213820205aa908c0ad02d9483e2bf912923cd4836484881302d5482e84388f4a4131cac3be52078ec6452a902c57f0a3e159c89a486192122182901c4b3078e1312454c6b3240113de48a88a909ed48063b787710ba547fe8be83a289b714a426d51fd8b0e1294295859ea3f721dc43a51f9923647de4738896a3eb41148f9c53f02d947c63d087e8a3df1d442bd87cca3db0acc1d251eb815a38aa8f4c7250ef9479e28f85690b2947963ec91790b2941362c683912099478e08d84daa3c3148430a87808b23147424b8590a3bf12f42af51dda08600928edc7a30f9947662788408a3af18b48e885d2a3870d6c8e151d58d26117a8e9c3870765474633b87a50f9107262f681c8a28b05343cb837d222705ac8899144a39f444c48943838b1a0e0a8e6c51d0932164a1c1c3832099472e2bd84daa32f21ac43989151182207445f919702ed43d625c90f4904b21dc41251c98aba1f328e3c76d0ed2174a8e2c57923871e9c3e651c190d621cc48a88c1103a22fc0bb853b0b29447e88f8176a237446c489439d90d60e728dfc58d237b0e3488851bb8b16) (ReplayFast.packedGroup 6 0x30ae3cb85750f7130a62bf9134984f1ee4084916098471dac3c687910e7244ca60fc58b0f5a450a60dc57525353066094904c8b2b15fc2ca48bf8a3e22fa60ac79924092fee0ca814297e7161c0ca9110975f1d8c3cb85750e4a22fa483c7630f2e15d428d8723117f1df447a881d9212241c3dc47f591ea1de2380c47f254d0e7638087f518060e7427f85150a6a14bc2998c0b0f42162c5d6857f0ad220741578595117e230443988e907420e941ba83250fde30a45d7868d092e1b7a40ecc21188107260d281c8873b1c043d0881d249e162c3b587e70512300c5d6839d18562fcc1578fac97e71fd46064b338e8a1e3240ecc03175a49dc6018bfb02a61c045f9858b175a30541578c0b0af244940ca8b3306ee0e6c4358915103a458c2738c0f0c2e49d260acc0317f61fd43808bf30b162eb46208c3b0af244940ca859f16660ab4165847506ee309c1cd849f10e230b447380ad0186201c0754bfb873a300c3fa8bad18360abc93d4bf3975a49dc9284913820246d2380c7010fea300c1ce8bad17e6302c44b82ad0596304c1bc891297e72eb460d8c1f18320abc44b8b3105960dec489c3951f6121d6080814290270ddc88f84e724e91c063fa8c03073a2eb440985350a5214cc60a8701188a0c945f9481398061fd41ce8bad10260c7c6008875252e304c380c57f0f3e0de438084e50a2e1f6461a8913055e467a43ac57f17f62ffc157879f06f21c041d084e510ea1f6443b891e966b1e943d185d2902715a4601858f0fea0e745d68bf3185e390459a8c43055e0e9443688731212230440988bf235a411c0808c229c8315a42bf8c1b055e0e9443988c1117e12442cb4bf38afe147c8f388bf118221cc47e8bf3166a0e941578c4297e7306c60f86170ec61e023fac7f50a6a2fca441c8f9110530e6947878a97e71fd49658bf29857453c3c64c178cfa490a5f9cbf3187a1fd431b8c03073a2eb49608c2b182e302a615d2991759305e31b92c106d6463460b4c23a39630e260bcbf1063e3fba59ac37916692fce3fa8c03073a2eb45f98c1718460c7c60585870af2167c44b80b5072a2fbc60980ad25820de415686f31c69308e5d6839d18062fcc60b8c23187e161c2bc859f112e11d459f83771855308e5d6839d18062fcc60b8379184602d41ca80ad1c81308e6018bad073a2fcc44b8c0a982f307c60c92d10b06161c2bc859f029a0dec25192a9182d2fce6009261063e2fcc3808c1297e7145c28e8c23252e2fca930cc01231b463459a8c12a31b0de46094b358f3e1c04272916c8feb300c1ce8bad166a13ec27f87f50f4246328d8d22d07351fd629987f4984b230c8d6881b90ee206a3fac5150a5e30942bf87f5182930969558c2498570ab41cd887111ce201c95b4c15a59e305259acc03073a2eb459a8c2b236230f460551b1a362303a921c6770ba546c62bf87a10b164982615cc2b17592fd63578bf4985730ac61ec57923f930ae6158c2f987a3074622879f06f21c04272851722da30dc18f929717f930ae1928c211832486461f4c21864a498a59acc03073a2eb49218c2b0b1630bc6128c29182a15e42cf8897064a054c2518b35184216141bb91b0985f30ac2c58c03073a2eb496b85790b3e225c2518b330b0a053495a8c1d185e0ddc95452b588ea4ad296cc7a125294b5e5d6839d1806490c60552b38f424a82618c30f028530ae5d6839d1806490c6188c291856305419292198b064862955d2d7183130c65d6839d18064b640a992d70b0e15e42cf889708ea128c599858506ee4aac2c28325186248663cf9218986330c415680c325654b6660e8c1f25a20c9430d852106f60ab45a752d7987a30fc30d8521064a1d8c3cf837911e71e0447992d5922a160c48987d8a5a7161c89252d19832225c59852438afe490c2c587a125a230a4930c32523ce22fc460887324c20e7a968c57f0a3a4a543b08c0f064a479c30d92cca543162c35692a0a52b162c8c65243a48630a46158c150a3e1c02921c57f0a3a4b3c3fac701188a0c94921470182a615a42bf879f06f2165445b88b9117e245448488c110be244c4098873066a0cdc3ec87db235a05b494a81a301ea1c0432987f4909f23c442752cf8a3a15fc60e8c1f064a479c30d8763259b44843c052cb8f424b262c5876b23194b1e2b4879f258b054c1be9183a3064b0e27384e506994b063a2878aa57f02b471352bd9212204c90852b380da4aca95dc6130efd4ae62949296a55b028422852a187261faa922c58d0a9a0e4c0c551e3912621fa835c0eb040603a25fac58d01a241aa263c4b3098d225e2c685790a5e06542d1439d9806478c2bc9245175a225c93c8bf525322eb43d392ad0b0e15e4156852f0b3e4a8424f839ca5430ab41cd84750f4e21c4473880725424ade61592b1815a01b407752ad86ea493c6094bf5975a300c8f188970af249e49228bf505960ab47d29299863e2fba855c06d1bfd2fd61bd852f0af2161c2cf847524f205342c291fd09460ab41ce831f17e62fd403680c321550e760a68585073a245440e81790186301a90bc585242d49d62c283a310d621bc48a88f9103a23dc0bb84f50f0148b6893886ca3ab0abc93a4897912e303a85ac6572401225e95b9245029a478c2bc8c030a5e161c2cf922d112e4a648f1852f0af2161c2cf9245029a))) (q (ReplayFast.packedGroup 6 0x4bda9c7c6390f154bee97d84c8a71b06449c5c0c5019600929c4c7a706be1f428ecc06d0c3647629c3c68d265d019e0ec8066a70b1e849c1c76b0fcd4e0633487c8a6ff117c06d86de9c9f02b4727537d89fa143c0a2537b8c66174a9bcc53502894dde2fc83dca6eb0c4c5d2831ca6e714440a35371a3ee22f29b7c129028d4db6279845aa6d711e48cb5369878a10a211fc291047e087c0df8024a6cf1a4c9b2c45f08ba13cc9b1c53f02e94d861f584aca6bf45dc44987970d261f5c278845ea6bb0dd434687eea6b71ae4359912aa6b3195c3435357878a1c4c26b5327815a4c9a8acc3c70ad645642635355818623c29a9c68d0fad4d4602383d8a69f1c3c820534da1d2089a9a5c6ad0fdd4d26288818aa68f220c202534588a214f43da5343878a040426c53418a4a1d1c1e784d6a67f02e40c8533d88a24cee4478816a67318f431983d8a6571d8c995533787264cd63d687e8a6671fa43f383750d1a05ec22e9331a3ee2082944c71325114cbe3cb87d6a65b13d43be532b8d261f5a994c50d0f214c9e2b99127111a05a4992c53f089948e6935872b24714c8e29e87d6a64315043ec531f847e0d4203dc07b07a21092865c52321954c762e9931b886a1a842355319922e45948e653178f2e1d8c3eb531582be0642989c40b113f227c26247fd8ffa243a988c79f261f1d8c3ec49138e26244a233c66108ce10ea986c76323c94c2e1f0845a9163187c45888d0a61301041eb53078a5a169a982c52d0b3d4c0e357846ea6031e5c3da5089a112131297fc5690b2a053445b90a702e94bf68bc8594a5f7421c45c8594a5f3223c45152d18ac61cac96852f7898e421c97ac8b90b254b9697287eea5e704b401252f18ec64bbe3cb87d8a5db156c23952eba4e21ee2974c6730db94b9e1c99258a5cb1a3422f52e38c261e3a970c5f507b11d7e1f0845e8eb31d7c2dc8758a5bf0f8496ec43108b54b6e29f845aa5af176c81f52d18b26422426452cf825a03fa95bc5db105640fa95ac6690f954aae3d087ea91671fdc459529b8bd60f628e6c5752311202e8e687788fe31fc440551e7809a17e40e751cd89e2100a8e0d0a7116e0b428d2c7a10fcd467e8cf87e6a32f10c422c51558a1a1e3a8a6c44b0a7a1eea8a2c04b07b144c63b0878ea1ef17ac1ea50e9807a010426c405b80b6144a866c10109b9432e2bb859ea17f1c4c33487b4a1271cdc89850858342433283fc535184541d62b7929aa0bb159c8aa4de78aea451248ac57f238124262bf91969207163484949018966421247cc57f20fd23de2b1914c91e30df482e48ed8afe47320d9c5e50365239e2bf91e691bb16348d248db8baa43a246cc19f21ed23560f68de6885b07d421648cb834242fa464c1a1219523060ce88c890ef14a48394599832a41d20bcc58502f107460cf81d085a315fc2cc41a383460b42117c1a1045d08ae0d0822a845b06841164231834208c21e6c3bb079906c60ce81b0836f06740db445b8b02116a264c4b30991131625984c4899712cc26545978afe165a3ecc5830fb105f62c2817c82eb16140ba417b8b0a05ea3edc5830fb51f5e2c187d68fbf160c3ef44618b02118222fc58108bd11662c0845888bb160422e41af833a06ba432c87710c922b646088ac9033230440c48879182221a003c8f1000d216e478885a9163240c4584829920620a2447c8e7111d201e4738806918f23e447b47f392121fca446c9091119215648488548e07245438148ab922a22aa42fc91510bd21a643488dc916b21a446a487d90d221f23ffc8b50ffd217646d885c8b6724042d947f192021fc2462c90111b11c0e47687028b6723142d948b3919616ca458c8c70b65150e4598542915f22bc2a148ad9162150a455c8ab0a851fce4568542800f1fcc00352a98ec648ee3cf815524754a662fe81d7833e075a2c8c57f0b2105de2c281768b2715fc2c952978e1203ee07d82dea51f04a40c547dd8b061f7289bc58b226d2fd62508bf4a4f71e84939510d8b1a443216dc1ab05b544462c69110a24b162c89250fb834243ea851c5f7214542be0d590aea17b0c1c85e50678b16419a44cc5891131073e0d281ce839b06940e643d5877e0f521edc3bf07b503fe25f80fe839706940e541c7834a071a0efc1a703bd16962c385a48b47161c2d1459f8b0e167a26fc4b909bd136625c84d889bb12e426e443b878610ea1ebc3bf07ad49de047903c87b30efc1ec446d8b1211b22d3c5870b4d0fd61e083f4848706a4121446f8b1211ba235c58908d511c62c4847088e7162423947ef8b161fba3f3c58b0fcd1fae2c587ea85c306ac17042e383560b8a16fc1ab05bd0b760d582dc831f16340c741898b1a06220c5c58d031506362c6818c8fd3162c3f447ed8b161fb292cc7a1249d1c463b78710a0af163482b51d78f1a1e2c92c876923ad498e05080ee832316340c851a78b160dd48d3526187da144a928c4910ce640aa921c5310c6e1e228e5c5c10c8122fe2b387970ec622fa89bc771226d467e3a6873b0d49463633b9200a2c316241f58512a2af0bdc17c8f36a29f218440f51438826144a613c72f184d44d615886dea09b15d48d64c1b8e5e306a720c90f112323044484c27896615d46134c43914a243a61dc3e120ee10148ab888c986b05340b54c2f8bda190a616c76b183d) (q (ReplayFast.packedGroup 6 0x4bd689392f4a8770d9c548851f28760d6c1b385690b2a22e4893908724d653a40a98c00a9d30d9c0b58101130e2614a748c08a8770d9ca1d5129a2521652a97c32f1dad54b61738ecaa8e751cc3c0552b80fa12baa94c07700e20092a77c35b06ce53bc600552783ea3c5aa77d52706ce47c427f92d30f421fac1b294ef1816147c54881530ad226144c38bef0ede1d84a948bad06464b3460686a52a3248a460452cd8a3e185c9668594aa532a440a983b70a3e15a41648c0d093a164c77b88b905d24832a93c36724b2303aa92cef105ce3b120e3c217038d548e00d811ea9df0d6c1b294ef1dd9548601080232401547e021811e82e3003c008920082cf059c29d8170aa3b180c3b9551b8a3e1652a8cc57b0cfa1d343e4551788ba545629b8592aa271fac3f687712371516631d9458819b03340638024aa2302d4715550f808e543604680b0a3eb22e444691270ad247d2a85c0910161542625495078dfa119437a55058092013426c550386ea1a3483355018f9e467c3e654ffa16208b2a3fd47f117153f62b38592a9f71af483354f98a4615dc2d154f78a7a1162a7ac70929e717bc3ab54f1a09e1f3aa77c2dd0e1e1c343f454ed8a9615341a854eb846609baa74c57b23e21e8427f87eb236a1acc3a69200a9cf2cd49de54e58d5a1fb43f584ff0ee2152c26c91b50bea46e2a71c43700495386238846f0a1e156c0c854df892a02b471c534f8086011c26c519f8f4246348cf50918d520a920c6c351269e0d2a097d4c9031e06340979090a9bb48043f654dba37253663f488a991521faaa6bcfc101c2394a89fc7ad227d535631094d3916a20baa68c3c70ac641dca67c88d25e953360af818ca99714042878428a29f453c19a54c982b604b40c554c78e5e23da97dc56325f54b3e0ad92cea56b08cc13948f98a2e15bc24980ad0b2623e445c853f111a421c22892b50991531623284aca98700ec05854c188f252fe218845ca3e747cc22852398a3648e2a5ec6810f9d52ee28d9228a97308cc1a554b78af24ffaa5ac16105bd4ffe8f887a10ede1f349ff87cea9671c3c16f52f3825e4bcaa58ccd50e5e3152a57c3c7015a4f72a56c763159152aea5485a309fe14048dd54a98a9a152c1c5934907161fa2a25c6132895529e1c3818ea89719a4a2554a58d5a1bd2a34c35928d1528e4638780a9431a043e5549b8ce6526aa4fc0ad293b15cc0b6549b8f321eeaa4cc52b094a169aa4bc3c70e464082a4ac3c71e11524e2e38686a85b10ec2af417da85a05f2a48c3890fd94be62b583c725f1523e3928c14a91b22b448748bf8e4a22fa639c7250e4631caa45c68104ed073e2fb81cea9131a0413754878a72165220fc41f081e144aa42c6050c06144aa40d48108d9520e2b184c8a9030a7c235547f911a1142a1bc5e9286d51f60d081b2a8f740347ee82ef1e8d51e61e384c6a8ef310c88c54758efa51ce8908592a8e31d8c666546f8e1a4102a36c3c727b951ae25185a4a8d30e04a33c23306a151961618276a8c708ec2e954618a56168aa2fcc550e46315aa2ec1530aea05b2a2dce171b96038472d545987d612842155457893a165aa2ac51f11f130d62b48c34a86315a4a1888e6a8a7509c21154518fd21fac3b7918d0d4a513e3a787caa89b054c0b651498f2e0df48e691490fb1512e34686f4a8934b5445b54479032218a8afd12722bd511624980ad11f1510e391877ca88314c431b8422a87f15bca189046a87b1c8c3dc52b58e264ad2a1dc36517dd50e602280aea86f179c3e5543581a211caa19c797184d50c645c9127186950be25186af0df550b6998845ea8570d5ca0c54298a92167aa13c04107b950961e1855ea8471c8c90254218d5a1fb2a0fc385283b1ab4833541b91862024076541985820e041d854178ac6164aa0ac6ab08d5504e319878aa8231cbc8c4540f8c261b7aa06c3890d7a1fb2a05c601237150263f487ed249a1e443d587a9280f18042f485d2a80b05541be879f2305500e3b1877c8c5718ac31a85d2a803076410f53ff8bde1d6a9fec5ef0cae174a9fdc3890fd14fe63cb87630f6a1de436187d6a6c7030c9b1845ca7ef18f43c853f584820d429f9c0c301d14fc60618174a7df0af41d853ed8c0e00240ef487d83f23e9235bc87d105d1ac635b86b10ba54fae8da84d70f9204649f4c5f107b14f9e1e3810912014f96349879722ee4d7c3ed80b906ea063a9f1c14d02ed4f861fa8512a7bf030c98552f9898a4be422a53dd8ad641dc97c84c4a417482c3bc53db8f3222aa9ecc15d018a06229ebc811214e224c9b6d36d02e94f5693486c708a14f4e1e386151ca243dc72a53d180c20fd29e7c5e920aa4f362e08756a79301f4252863b0a5e4f24213908f26f94f2e2fa83d4a79318ec252842a90cb0cd44328910a78f146c9e2c72322754f0e28d8c1aa78330d483e8594a77f46bc2ca53bd8e0e1d5a9ddc12b00fd4ee64048910a76f030c72f539b8af61d0c9cd53b5811a02ba9d9c8c70ef94ec63d687eea75f0fac23553ad966a1f22993d32711714bae893916525d54eae29e8450a753231c441880aa74f01c40959378a31b19f48c653a5886222aa9d1c04707ad4e8629a9395273f14440a1539d8c724b029cdc53523ad4e660618178a72f0f848cb53958a6a4e4e31c8790a723158c28b848b078e) (ReplayFast.packedGroup 6 0x144a811d0231f721b1c81255cd842e072a6f1c55d0f9d28965128a3e91ab378cae688d51e3e07e46f755df877e0f042998428abbb532c84555db82aa57661be95d78fb2575627a8176a09314cc1df83c10c7641229ccc37d2731574e23a9441144711e42458a22a8ff159423c843128fe505aae8c88f117950561e183c12829573e34083690f9557366f18dfd1e5a079c7ae5441877e0f04a2055cb8ac64a1ca0b55af843256baae4c52709b1571e1258686ab8b1d14ae1c535249957061e38a0cab7f28b41e38a3cab7b0d74addc1b90629553eaa786850cb21f9a974c49525d156e62bb84d8866713541ed433186661504198537b8c524dea32fc6010cbe174a3dfc52d0ed650223dbc7b70a721efa892c52f224946162cb918502f156de2f7831cab6b011cad9c5f107b91aa635486a30ba556c60d581a906a510b60cf842caa8f1794aa355af8bda01140e544fb8b0e142c2c684fb0336050aad6d247208d5616ac28840ab57194c11655a9861e1e326f2c5211bc9565e2f6821b1b3700fc0e54d8d842a565a6c5c5bf0d0d35ae2a8854f28cd35a630681de9acf35ac6b38d8b03fa35a26b3c20303ee359a6b5cd9b1b1a07e46b555a7884201fa0eec5c303ba0092ad2c60703bd568e02c805705495686827823704dd567e5ac959d99460df4641559b90562302accc7d30345565e303959580b2077aac9c651045d564601e807e98bf06ac0ec8c5f0b9a0092ac7c51d1a0d56362b39404ab170dec1bc8b56ab13158ca025587856a212cac2c835101d213e37f884f0345560e1bb8bb8a58b15d43cc92c4aadf0144ab75581811208baabfc05103ad55f6868880eaaf7194c1175579a1e206baabbc6cb2aeb17ec310557380a655baab8c65129ff53fc413556f8bfe075aab6c08d01a54a660299298aad705342b48168aad31e443c68623231d505e28b9416aacf161c2c6819aaacb2f5c23c8bd2aac722d441d5561a1e208baaafc52f0b45557629a8790aab70bcc7a25559805640faa6ac5fb0bb65354aabc031207d555685b83d90082089aaa9c417216d5546042822ea383030c24391c102f13f4e1f0847f08b53cce297819902853a9638482de9d1f3a3c7528f3905da3f4a74fc03b2a193a3e7478e9f05e63cca747c2e705d23a3a69dc479091634eaaa7c6570d095536258846aaa973a2c76582f31ded55167598f4f05e63fdaa9ec5270af61d0c26b46a78d4e0fc423553f388fa4fca97cc51925f154e62f385ef0f1154d628e847f0b2554ce07b8095004953f628e94fcaa4f147416854ef8a4218549d454d1890a1a4ca5bd4b70fae1394278859326e21162a5bc91b123a47dc8d7845909c6164aa1dc56922fe16527f0c6330f1d3f663c781451f2b01042f5841d07b13d8e12794388593252c30a893e848750ec12182c907620ae44c34f6191ca22f2121c24313093c662bd83dc848706a40d2800f003a50ec7ca943b23e21dc492c82c3058e54cca1d82431ec606a40d2800f003a3d841558f19175a3e56058826c9e3306940d381ab03f607bc78c4f61a876090c0d581a51f2a3d847984f95a87606ac1218bad05723e527b0cf63034e06ac0f48f609ec706ac7ec42c9a8760b241d84deb8be217d43e54de5891653426f1cde503f607bc1038de29bcb379410081e91bd53796a938de49153003405842c985720b24454927b0f4247c427f943b286e090c28687eb29de3d8c3a787cd0f9615e47f04f63a87649ec3d091f109fe4294a1b82430a1a1fac92c94b72a6a17d42fb8f62aa6b1e848f884ff214a4964a1d94b7286e090c28687eb0f963f862f985f11ec71af415e84ad175a108c8508f631fc207a479954efaa7a22a4a1d91f10ede54d4a7794ed05b954d63d091f128761dbc3a787cd0f9653b42f9921d863a317e07c82e2915347c43d088a885931e843f582852a71090e3d0943b18be551416691f10fd654d416487cf0f9648743a782430d664ffcaa0c9b713724802164d43b23e21dc43d087eb24b20b249f7954085931e843f586572876317caa282cd2a9a0b24aa58686aa9b47c43d087eb2a6a0b34a1d92592a7209fc1a5900727fe2ee44db89b9191e463430b8c8caa831b8c88242438352198caa08242aa9707043a78314944b290430a8a24aa930b0c1d85547905606daaa2d43b2a870ae41d84a2f945e122c2488a26945f28fc5128481145d550600f920098bf1e843f586ad18bd0b26a1d82c90761317ea1d93ef18bd54de0568a9098bf317ca9ad43b2001317e62f943b2a6e4ffe1978f8a99e720244614c5fa8760b349ff921d0af215ec67995412a6a50ec62f4cf3a8760b349ff921d0af215ec92c8cc9158a33cc6305541a4b247c43b8943b2a66401aa9fc193031554dea1d953d076133cea9b8cf2aa7b1e8413f87eaaa7702b407753ff8f421fac9ff827f2a7350ec1d853ff859a50ec1a591f10f421fac3e7865709fe49649ff90a52a421414288858b2a7253bc00f83c30abe05940c983b50516063aa9cd43b24b24ffc8f884ff0f421fac3e78657214a05c44c281a5003a02c415c826c99f306649694c5f98be2b5467c8cf12a6f042447c55358c2e2ee2a99d4370c8153bea1d91f109fe1e843f5925927fe1f3c85a90a58af61d3485284d6a87753bc1b3943b0332302aa98c15320e953a69438592a8770d9c92c943b181d)))) (q (q (ReplayFast.packedGroup 6 0xddc8c4923d073d5ca6332843aae4f11f483b572586f64bc2274c0c3086215c42c2815506ee1e640bc84e9103e13b43f95723918e4cb2b90c229066d5c7e34693b0ae3b2384974571b88fa116a229d70708a54f7e247843127bd50761c7941ca1eb148c87a57198a560fac24f8424ae2f45943db56498ad60f1cb2457158be209bab89c7a706a241bc1208686ae232004076570f8a464d3cb6356f1966a5bc2b86c7632ca9514e24f83eb0a56514c8b353578be2179c2114783918e220c3c1935708055c2e45084c4ae13201c076568f87d65a3ab2ed65d11e9596615f84a30d5e1bda854d0a901d551ae15b8c0296431aac251946b1642167a274c5850862030c23e965902ea13a43f9881eae0f0f1438995e6ae0b1e5c3cc8ce6ae07179c31f57018d5a0a92b7fc4312c615bf61bd8cccadf706e4a4556f9863a17bcafa56778f4259dc96c56f78e9e1cf48c856f58e9a46d2b2fc5712cbd5bce3d094bcade31f3c3e6873b209d5bbe8fb88aeaddb10c444988ab09d2465ab75c5bd0b9e1d5ab74c67f0bee09c2b73c0452d314f362da93cc9fa33cdc7e882ed1d4521964329188adcb154c23956e38c1e077ab59c5b52d655b862e185cd0ee65902b6fc5bb0b8618fab6ed4850c7d5b6e29e844cadb301f411256d785860ee29bbc04d26ed5b561eb83d5216e01042f58226ada71b943f356d19bd60f52479c7630f3e0df447956cf8b6e16fc32056cd80920732b65c1b90639487690e8314ad931c143ab85b50ee55b1e29190f525c252aab62c41721d20f62b61c3ef21cd524e2dc9492ad8306940d4826c88ab089c31596ba889f113c29b8454ad7f322c1be8cccad7b06e413656bb844e087c3039054ad730ac430b86e0abfb57f4486546583725192b5bd6b70be2157c3d88684a537105494d521b8a36486ab5bc5f10cb61a12b5ac5f30399197632e8684ad6716fc34256b1858e0ee2b57c0c308b55ab6b5294f2ad57097434456a9ad4a5a5ab53c7092cd55a962dc85c70d095a8e15c83aea7b716149ed4d3d8a36148469e56a188f20b42b4fc09101655a7611c8350ad3719a413956998bee0732b4bc5ef0ea95a563d087cead2702e411982a6ad2308cc151568fac4a11c4067c0cf00495a361c29066ad1741ec8c45689abf25082b43c2c707615a163918725189d5a0e33c85d2ad03081410480ecacff0e24a10567d870a0ecab3dc37d262159e616083b4acef46343e7562b894258aab3ac389076159ce1c283b0ace31d8c669566f93aa2764012536188524d84213566d82ea02e4239443da2ca421c2b8851b0e46131421e9630a113122c1e390890b2559ae2fb8756acd311bc23983eb0961599e2c587ad213a0d42b32c2c3075d10f621e87b4acc706941895661a1d20502b06c3771925562eac5960d16f5597e1cf911f10da1504b2ed1652441526e2b8949b2cb748f41d051678a56127c8b34b4f86f6485c2738b4e9027055440956598862030c0ba933108b5595e1578bacacab0dec88f854122d9594e9d587baaca3237c4709177111a1f649d5c5392755485e3b1837b0746485c435854125a9593e392964d8ce61edab25d0a722ee05e42a0930eabff0ddcaff564988aa591e370889111d15916312862f2371590e3b18ca298cf590c392872318cd590e636872b1a4959061e084bb0a2558fe2c584b90af61e84821563d9fea3fec2248e449c770b4c07f4e219c76130c710563b8b6e16fc32240ff824e03fa9cfc4ff273d07760ee81de80cf0fbc033563989864032b06c3772c1958de2f583dcac6b015c01d807eac6714cc0a152098a364822b18c4b30ad61fca4a1c943128a0092b17c931125a009259bc763166d58b62908571078e1c8c44fc89f08051dee3bd84e50f0558ae35793aeac531d8c2b8872522954f6e0aa93daac4f0c74189870905c558960648898ac4725644ad802492eb25d44bb8024ac4301f409f54cd871a5332b0fc3792c2d58763b1837b2295586e3d087e929b213fc85256198ede0b7ab0bc7630ad61c8c8a556158ce62ceab09c379159158462b88723078e462462184c4a8f315aca3c560f8b8a069c0d485cb0d7e0a8ab06c37916d1582e2b8949aa5a3147c96851598a32456282ec72f20b9571e32e95c683bb069c0ee4d3b892234eaaa4c3632a91556e17b955a80f7149403d4703896a1c0a8a3c14d228d57b62c595ecac130d94af443338bea0ccaa9fc1292a7d3d8e0488f62838f00fc0e355b98a5a49320d9c19d03654bde28b856325ed0e0e0948382a957148cadc4cf98a5e33e20cbc1972955581e2bc9304ac0b1e7c1bc930eac071e9c1af91ee8e230b5438842ff859a0ce4114827305fe09c2b00c51b2be153de34994f70fb550fe084943eabb71e5c1bd918290c70cd443188611046245caed55ffa34205e2a71c47108de0fcca7155fd91ca1b82afdc19929f10e0e0c98382abf31dc43b791b90d4a1faa873c4b921cd57de85385850f32458c0aa84ed1155119e2af809908cd57d618e83130e121d52af9c49308aa5744a0b55f19836150461355ef82be06227e9c4311fa557b625d83c10a6a1dac28955eb8712090aaf4c7450f952696af489a50e4626caaf4c72b0e4a28eaaf3c5230aee135a81bc723206d57961b183b8abc71dacaae55e187120eda812c3bf0b9a16ec29484d909ae046c3ab41338266) (q (ReplayFast.packedGroup 6 0x16843c1852f292a0ddc0aa83a110d621b4853912722c604840a18ac70202046c0b5856f19855ee61928bc8a92b4f1c2d087831dee0c945e497b5292a0acc66857b782424682a4ad49929f232b466183d729295ed603b8117027d5ece9e385a119b25ecc2d0878318225de4aaf57b38b423242bd8c54920d14f1e9e3979b8b42332a9e3c5a119b25e6c0aa8377278e15a4bd4c8e7121222dc45c83a1214e449cbd0c1792f3b035c0b6579b8b424f1c6488c1f2f035e049cf53c78b422b1a854c3772875193e85481788b4316843279725123a46bcbc38ac12e4a247c8fd891d1046245c893837b2f354ece0aa88628fa715b439191888c9f16843278ccd0c9e16843c1979d029a1f4c080811b278e32f23e9c78305ca1684327979d27661f4a92bd257073d1f4e2ba814d19161f4c908579d8c9e1684560521b918e1c4c996464f8f060b94327921b19265dee77f976386ba304a90dd21b28620404bb147f981ea1fe290dc7830a3e5dcc45c90870ace5d8c080811b24362afabb1d3b32ec55de61c79620aec71e0c172864f156e159c0a697558a3e5da4bb957178b760092b10c35d2ec5193e28f97731172459445b885f214e159c0aa864ea29f03cc07a914eac23176c0db54afae2e22e291ec2b71dc9168691e97a90a5e168455b87230ada4624482890f214e22948b197792435168691e85a10f0648f4bce8abe8b43168455f523daf5214bc3c182e5247a584428d87232c4252642d38475094652bab10c57506ee46243e98905214e5deaa57cc85295e321ab08d7a90a5e169c91e878309465e74baa47d390362444408885f214e15d40a6864f86ee1e648c495f722c60cdc0bc83350f761c54327812301121f4a91ec14d2f425e2c28d8723029a44ec08096112c4215d4646923d17895ebe8fd83a0a47b0c9491e56118a3632a4b088c8caf3b14bc2bb811b2f395eb6297857702365b1c874813eaf570ddc15983a0af531e0cbd197a7816a54dc71557a58ce63032bd1c35d1dfd5e86bd0814d2f1632fabd0c7832f3f046c2d085770a5e5e76a5591b50bea5b1409f4851871e5e4a3fcc7f910a14e660aa9398af3705342ba816d242b48540bc57998ada1c8cb0e55ff8566030caff579786ee5dfabcad04308755e4e1ae94b8af234d3c058578f88965c1c3da404f87a243a49a79505009d46868d08176af1b2c8435584a30a92152c235850d0fcd5e2e3398575015a12540b69653902e206c44789112ca54e5e23b9396a29f453c8b1578988624cec22657878a3e5dcabc2c56d24355e0e2b69188af030404a18577f8f325df6b2d87b8aef705340bb816b2ef3048443a517fa2fe5dca9a3d34711755dde3ca9204aeeb14f429b9220aee7159c2ca577190d220bab86c56728eb147ca3a532d89ce4cb292bd70d223d1ca639482b324ad5dbe394886e8fa7068c3e9822ea94713d4a515079872e41e2badc377192143f626c90fd23691e0e1cb878320f30db477f47838f0641e45504783a0f21e0c2b8975b029a53e4bb58c50a29b15c48a65767a44a05b283cd0790f0615c4392961d2ece48142a0976b15915db635786f4aed7147c2ca9769a57a22e2bb3c7832cbe41e4bad94f92df95d0e7728de103f23b2a83cc7830e4a0c842b890790a3e165445d88c72e861df283cc7ad0f061c9419085712cbe0dd4bb38ac1029a307c27f85110ec241e435697691022205489390a7118e21b43be83a509ce0aac6059693ad2605d2bb4c87502d541e64e789d120f2536478a85ef1e215d9ea7c975aa7af030c21893d702d94da61ef9368ae4708cc138565f8e4a0c84b2f839f2e1b21bc27397228f07315c3c18ac724ca50c41bd810119b24ece9cf8c1e8f075d6ca7c8cca8e53185429088c70f0613c48f047198e4a3bf2082c2af0749029e2b9814d06421d8c1bd93b32e1a414c8b687190e52048c092886b10da21bc3ce9177224e231c3ee816b02da1e042fd8105014d202e246880a814f029c459575f8a361cacbaf576595661cac78a533d815a4cf4a4f575baeb6313cbb287750eb21c9478a5765aeb6330abb0c673160d5d6ebad87230eea1d6478a575b8eea5d6cbb05763846653b2bb0cc570a362b1cbafc14d20e95d761908c4eaeb71caca2f52cd864a4b32bacc37720a55d5e3b192cca5bb11e496e5755998632c42748c88aea70ddc6235751878e5d3a593c37b164d202e2b583c70c2a202ab8dc4312e355d3e28d974d8ad6131211fc7ad071e4ec41a8827f047d23fe47f91fb073d5b0e09596c2adb722744519177111e5b6c3ec573d9c7a37fc06a8e70a8b301f4a2c4b278ec6485c2738b2698e75cf46398c76ae5b030c218972c97c70ab45f1574b818632caba4c32517855d1e127969e90270abc30b832510255d162f883d49017148440557438ec2307aba0c069027d4ece1bd87632caa0e7c27393b310dd5cfe7ef8eaf05da3d22b9ec2e518e61cac6aa573b8e9e1cf42e957398a4215ac1e384c50eee100aa29c4a321954d5e1f5849f0a56514c21185f526ae1f42479c76302aa0df43cf88f3261e245c48c8861118e1de41758334ae6f0c8490c5735891a4a9288ed11d02f15cce295849f0b3d5cc60709726ae5f08cc956c26f04da19a49565715a16e5c541ec572d82f64cc4b8d480b898a228c843888511ea202ab95c6170ef52c9e593877ca47b) (ReplayFast.packedGroup 6 0xc44b6658bd890e622ac5dd26b0212229c40d8166a0c7057c3d69063236d48fe294923eb17362dc8bc9604a5ab1e5c1bd814d23420e8427a92d4b16f147c16858b5912645dc99157ef8aea449c8b2904d2fde4622c59c811120a41348e697ef82025fbac58d04720f64732c30c76d0ed2174c8959860b15f14d43c658ad8eba57243ab4f3b83f6555a794cf291e7607bc78d4ebd9d7a3b041028ec89dc73b8c0fd81f71de93b8e77181ff1db562ae30793e0a3471e848d158a98576629e35486f48fe30ae41ac83ae821b1fc408655e986d257a29b6c893214e4db2c52c5653147124c2cb58a191be23a444991af0b2e0b4429b84e308b14e962c0856527494a369469268b13f15ec3d087c89d733ae47fe82f31ea9620625c84bd0eb9459e31e807d22cd4c8e22f845d09e24c8ac1bc487311a22dcc1b988082f705ec0bc84f309ea14fc2a0846123f21f7ac19c48730fa545cbe8c8b730654f56218847d018615cc056814d02ea5f4440f8821111a201c9ea589d825206540c74d09b09e342424d8d28a38715ec3a191c2b13705348d058998ed64e52c4bc2b3248e515ac4ac4e52295624e2b48594b12305541bb8178b0f70decc3d566d8242143cb36588f8c62189c8dc52c382aa1e7c96182d0b0f745dc853987ab06705ec0bc84e73065623644990a726c9545e410951723ee138c22f58818b2e0b4429b9880b117159c2cb5331a4024b6203ad85f116e4cc2033c07500cd562eb06958aa4e70e2493954838a2e520ac22c517308934f628f8d3ca8f31464a3c537f89124dfa8ecc52123b14fae2bd93eaabb7159caed4c5f81f2317a9d4c52127514c4e28c9312a7cf14649f34c3b88ee30eab3fc76b2cfd1b6e34686da80d701ac20255158a3a12640619514b1131a8c8c7568b8ace5a2cbb95887860e4d4e384875c88130ac430c80ed081202e41ef84f126a611cac42c56730914ca627e9328abb305548bb90a70f3e5762c41c38f24b15abe1bd8cc4a663030c243987905a214ec29b84e302f24cc4b57588189ce5f42c1bc53b0b2d5f4606197d108b94d8e35e9874a667030c24398790b2e0dd445b87ef214e224c346936282fb1fa41ba80c3090e60dc27384e3266614fc0be57afaf5e230aa8ac3e12a2961fe316878eb0fb121cc2f587b82f205ec2a084eeaa4f1264a935879890e165cc2f88b6b0ef617c4355875871e4ec240ec81d10d94b5696a886ab0e7429c8bb87db0fba1504aea54878bee1d7248ac37b10d621cc48a9177235e521c27758718eda1e42c37c8b70b2d61b69bd8226b0d7189c3c858698bde1d72c33c7970f7539be70e80e11cdd619625f84bd05bd53de3ee84f129ed618e3899130b0c318b43c5585f9126429c06192db82f605e427992dab0bb1274c2e54cb80fa532ac2ed17d05a1606eb5d86153035616e03e863b299549560239254a99714cca658144b0b34dd4113542589765092c2bc5670f75615609b8224ae570c94b955853893a0b42c28c4871a09613e24c849d1a1561362b39118acc706acb31584b80e64232c24d07b0f75611eb428cc30e56315ac22c5630989610e25f84bd05c561061598c0cb07f12742438cb4a3d30c848f4583d80fa42329b3c0c326cd60ee21988b2819f03240675363b076121c9b1536581864d92c1dc4f308bd233638a88ccb0730e3ca6c55159042429c8fb88b72a2a116ac1bc7e70fd21a341ba951702f214ec29f859326e21172c1ac4870aca164c45b90a7112654d28efc5d3212a477ac19c53b0b2554d6218936d81864db2a8bc821214e47dc45b9516a68f0d84601447f88fe4d1ca9a57dd8ad25f742c9581fb03e245a905d20b09914776283812b23b960c6a428640a78304049e0542d82ca50b29b9c4ff26e54c7e86f931f004960be0938111028160b63498adeb0571e043bc82f702d560a61b496cab04f04040b4582586d2300aafcc7a12a3257e2c11c7132805137e8da84df0a4a42daafcd5f90fd160861f488b2a6bb1d849ae581f90c20cda92ac3dd2b664952bfed16d2ffa0e7ac0ec049023d606e0348408a0ab44dcb8190550f9160661c794b986c252e2199c04b0665605e48483a0b02b0f1c55f50c3892e0b420e8d0c303a1604e434883ab02304048d6580f89b24b848da536b87c2549c45b889326d5528ea51839eb01b4efc43954a3a23e528c437580b86ee0dec56d580986ee2adac03c80d036d38ee0888e3ab00b5d7c628580386f62b223c1c51f0f0560061908aa0809f14cc08c804eafff484c8da478390d621cc8bb91af0f055ff6436912724e15feea028ac8aff30c84628560d86f65832bfbc2af0c2e2d3abfac909073d5fce0a6911eafe31d4487a57ef8e2643d2bf6c3691dfd5fae0f6956eafd30e6476e57e78c2e0abc36f57e5835606a41a557e38d7a4ebabf0c54b0fd15f7e42b8326afbb22e48938c34afb70c8c5d757d987c211dc20257d7854e5f5602f81deafa717c42f784d6afa3226c4128174af9f0f2c45957cd8d1a4e5abe5c1b904660d7413757c9a44a1eeabe3c71309b95f1648c88c70ef15f0e48791af2f0d5f063918c14a887146ca2157bf8e46202abdec0ad2f770e84bd9d22d02d9240605683c71201525688d9604a78f2c0c1e38af28f07521c98745a18b424f1c3c187d5072e05cc1bd8f05072a5e8c6084e3b82c238ea9e3d7b3278e))) (q (ReplayFast.packedGroup 6 0x4fc8c38bc500b6143c09380772c4a59bacb2cac30ad20dd4c9a93b10f5a6592bc0c7b3193a2d8c2c78ccf03361682baac58f16c61dac667975503365e02baac76b15860534baa95eb19a15d566678ac30ad25d52bc0d781158565ae1e38fb2b2d3641c60659678e266132cb2d3330d7a32d29edc43127b62272cb1c5eb0f1145862989160b2c314c421556cd8bee5b341a594ed060e1c2486798acb20b04a4c8258318bda60c2cafc5f72d9965762898413028d5f863b597e12135656e0af87ad07220d42002c5ff0ca600122d6d0d1216207542d688d8b2b3075cab1861ea51b10c4946845ab2af1d8c3ee59558d02210aca9c39124b165462f38684b29f0e4c06887ef0ab21574239850f032140661759018b29b1e5c88d930eb29701f48455949824e04448c3594784da300a8acd39f26e604040349158844b089c11281bf03b24c7a89ac6172269651608090f4a38b0d7c8e25943811e02c2ca0c377191d64ce3288f4d010a55825cfcb9f326564fe13f8354969706ac0d48354968f2d1c1e38b4ab27b112c3618402b27704a40c4593980760502c9bcb9f16a164cec998b52973f64dc5d4872f173d64de392872b1741389671280d51bb564d61bb8c8cb2671c8c5a5405b8256016a5f6c72f17d95e56bca855eb263319c69a8d230e5e31aac97c1a703520a928eec12723b948263b19208b25b0dec0a6879722da64ae27a911e8f071e0c1d059298e4647346219784b24f3fbc7a381e51ee964960ae8188af8b1d8cbe2967aa2af40343bb90069d473a8c8ab8fec839308640e45923870a090ab4ec07300f2009486f969ca627123c1e39312a89f19f4a275921aaba17a4ae1529d8ade4a72c8fc489311964760ca887aa7ef14d49fb50bb8dce44ca80cc32921761bfa0e3c259038d3d362f095569e9740647a685df1e9540662f285e1203157be09481952bdd47ce2ba80ad30ce243c40c889123e5646e34984890f2e4ba446f9197912645dc8cb84f10fad616603b8117037e6162c8cc5b50c0e645e3ae878eb22b1da48205679870e59e23dece410f7963ce296857906ca58243a298f331f546ee1c58193025254fc0c791bb09fe5c5a83dd07b05a1633ec67818eb2271e7c0aa837d10c5644615c83b8b21f1e640a4590782be641ac86c6812bd14c3628f930cb01b60341d053bf89ca4efac85c713185547c68e68101059a1c4c18c50b5a34615e43d387cf0bde47c485a9066afef0c94bfb56f386d25bcac84c195248b04a4922955eb20f0e348375905832a14bcc82989ca26744cc3d49382b20b5c5c0c55903845209c2082c31f020921963cc8864b2030a1c14f86fab1ff62d445b53218a3e4bf4b02491590d62454484917709ca4c82c7ec51d092e1b8447491af218563ee3e6878b0f1a180c59a52c3a586576445b48438f4e0d843e747f78fee210ac7cc50709f2051223fc51d07c211fac7bd0e9301d63d62bb90e92d8d63ce3a498f18bce1e2abf4cef92fd23bbac77c2b5109620d4ab950dba1b62362399c76b0fd9178e2f18732ab03623c3f750ed8ca2560243dc52f0b4d1cce26190ed10f61cca418c2ed106163b62808062906323043288827216220c411780891cb908c63288230b1c7181c031d0b903be018c28951058dde44127edc41d31c53d1623984aa9e63004c005807e9d3b3a747468f4505e23cc274ecfdb1d3a0bbc7554fdb85f20bb47ed58eb9dca398c06b8e2ab1d31c14386831a821f03d408746ff8dfe068a41dc83b108a00160eb8005045d639e77f8f05074e3b92c72c55d0321638e2f58644b1c314ac2cf58df8716090ac6ec15b0311636e0cc955eb1b3224c853814d2a694eee0a193bb027d54be782952f1dd93a8675082f305da3f52750cea705ce3a82085c0f50215635e0f381f91ebd3a2e74582ed1dd963567a38ead05da3f72c69ce0f07fe400ac68c309208163062f487850ead5f76900970d886a11caabfc6cb0da240e2a39c0f702c91fc61c087f0a30b1a4cc5a512d8e5e54c2890c1a5034e087a84fc51f28e53b8e3928b409d7b449c45c859699e71c94b864c7b8a3e5f7263ac14d23092edec5289b399e603aa4d8d12d21e926b67718ebc8b5f4344426957f0b5e068a2e7c19302520e2c121818b135a13fc2e789b313625c5a2e7c19718a22a844d689a50b9e147c2ba8193273e04042ca89afa0fa41322c8c51f0c2a16448908778935b064c09491ba934b064c094876b2375173e09481930716062c2a698c1032e31d42ae927318f6269415885cf176d26965fe82b91dc9173e1218129134a173c84f95ed135d173e2de85cf135a1d74ae1509f832604a40c5855d2992633c84f49a58486064c094818b0aba53243ba89a5136626c484fd717271649cc15e84ff0a6601dc3f7829d0d72427a4d2c243032604a488694c90316634cc6889a51829634ebe089a2b1a31574b8b84ff0fde0a74c688025023e015c09f58d180ee04fc024828b043d633e29a9717828e050c02b803d2a6507360d297170399633601f98cb8bda0732c64c4bf0972047ac63c387076d63167e387771f9d630ec618fc70d923f02c61c6cd0d96409ac60c9ad135e04a40c99661294e0e1c88698c33181529e0948193294d630e00a938aacc314a408c9660b18314a41c1802502b6044c07f91b5317f1c2416e52f58ae202b497a945cad9b) (q (ReplayFast.packedGroup 6 0xdd41c68c8d02a61e7c19b87db073e0e840b68653010a216e11782ad1082216c19451d980d6334c21e91d9191a0de480951d9887a42d46638ac30ad2165c461880922b614d409489d513b238ec98a80b92716045c0a2806900ee5384076515b82522b0c21e90b5198e01ac6698569199e239c99088b7191a45dc0af915b262e655c6688375032202e40689907278660fcc2089b2a2b72b0c85a8cc70ad201ac669843d199e4c84646815f1c7604a44ea89d922b632d4c1f838d032202e49c5811723b232a4b32d83d2ed253861568bc4a3b304a4561856900d6334c21e9321191a057c1c681910172239c45b88931fa5456e3468ac3216a331c2b4806b19a610f46679321191a03441c694e0a16b21ec561819516c610f40358cd30ae602b442c8cd12c0e333c561806b19a610f42b980ad10b233440a6837b2f7605b415582ad3082204440b8bc506d245dcaec964b111e06e49878c8d01be14f4b974859829a0dec0b68811214e45dc9f184f525dd06c60d8885906513c1e1fb83c7091e389c9d18f06887b456c654848f22b632a403596d7199e59c46698c9d22a6331c67c8cd10f2e2b0c2ba8199216a160c05697dd2f5a32fc391843d078e5d4497c88f511025b6cbd291d906ea0d8cb328bc4afbb01ac6698c9d22a6331c67c8cd12dae333c5618575216a5f72c13c47d2a69456e64e9153198e06640358cd319f23344b6b8ccf0f2e2b0c2ba852f216a160cafd85a7197e127c2598723196a10c4456915aadaf01ac6698c9d22a6331c67c8cd10f2e2b0c2ba81990a5e42d42c1916f197e169c25980ad2dae32a424f8cb50862150c40d98272fc704fc9cf84212ab95b5e5619153198e327405681990a5e169c23a916f197e33e46688575216a01ac6698519078e5f8c8ac8713098a4be445197a5110a0d8c1d996d706ea2f14036840509e25b6a8acc78b315e184c8ac57e3958615d4629872f0212420c26257dd98a61c94bb39118af5b0664bd6546d8a421c8ca365153993a454c8938ac30ad242d490857c38eda1da482757a980ee0512bc1c74b247d454e56185691172628a85acac3029a054c5b18383191936660b08ea48ebf2b0c0a6922e84870404917406b80d604a41218c9d03260e0c1c598df032e26940c58c8d19a2331c667854d2f8642d2121c06b02522b0c1218cc71b3232340af8391266e0644833876b01721a3466788e7116e224c8a98ca9093203443af8cb4aed32b0c2b480ad1365454e5618243198e01ac6cc8c8d266e1dac66791532ed252745e2576980d63664646933702520e440af819120ce0a744ea89d900fa1eb4c1c828b0c6a088c2fc904aa2a701ac0948d99191a0e440af819120ce0a743d689d513b20aac156984130722f140de863500fa088a6cccac30486331c2b481531b325da45618243198e15a447388ed199e32a43b593f69b332b0c1218cc7178a0ab4a4e8ccf0a6a49343898d99063e314cae2874b19a232fc8a997829b332b0c1218cc7178a0ab4a4e8ccf0ed614d43c8856900d604a42c589d513b20e944368873224e46bc8d688ed020232a40a2988f08264e0c3f4851305123662a4ec8e7064a491a4d9c9b30b2d4f0e0568ac2a35702e406b91ab032142d65618575239a488c38987232f52314a121d90900d505f63cc84b30e4622b4487978280d705f4663852f00d611d42cf854908fa123c65a97e3195101ae5618243193a42d45b1993502fa331c297814d00d615cc056816d27ae204465a90a70d7a05e405c942908dd0f2e5618905316647343918cbe80d72b0c0568ac30486327485a8c8d16c664d40be8cc70a5e0534606806b19a20f2c65a985f102252721e5c5790f422b0c0a689d513b21af424f9385234a32a4667850d0ee21dbc2b9904f02da1f2440888150e26429c450975102f232fc05c90a52fb901ae561814d13ae274c2ba879928ba204440a90a710be617cafb888302f2458c19b8cb50116195405f84e709e6048c117849f108232a400383cb00d542d65618b6302fa331c29789d513b21eb49e18cd1183e60e41c7876b214a42d46678cbf06be5d7c62953c3a7862d8a9ebc14d015a11f49eb5755b1b220429e1c7ad278632d41c7967ca78711f456185750f5a05341c787eb0d1a62344089210848705f46638ac316c6053467c819919a257ecaaf887b197e152c1218c532eaa32348a093c3199d5d5623a9754848705f466381992abe21ec23a854b19f233445b18243191a5d5656180ad28ba2044c6c8389196a59f635e87ea84870d5cb3e417d96c65d54121817ca6b70484a42424393aa27641c4824319a24854667996518a6523c646935b276165965618389048633444ec89d5242a333cbc388b922ca15a49ad87ef0a961e543dc87130e465ea691f8cbea6b71a3435e9837196948561c48535281105f6baa8b63193a05f4cb28101158615a40a689d513b250c40b58ccf1022449c29a90a711724f8c273977319a25ea49ad924c82fb3274baa8b63242a3344cb287a12f521a3435e817d19695ea63d08ac30ad205349c197a9199d5e069ad9384a42b5d545b192152f0165be29e840332db130c3dc5215958615a464e814d208e22e4893816d116e429c46191fb15860534cb29214af033274561975516c615a42c7814d0b1632fc25c85292f02066ccb2890930f20e8465a82ad0d7a) (ReplayFast.packedGroup 6 0x3d6a825c511209601f4847908ca7fb1bf49fe86fab18f0b04c635171a2e20a9acbcc08d2079578616095e08d3f1a7c33347518ea2627acbbc5270f21623e3b58531311e1e42cbacf6903f63d5acb9c175116e139c2c9540b8ed61ccca0587e8b2e31dac899955ca42b1dac90a5969a24e527a61dc3c71875659602583d6a6930e2c93991a90aba4d22cacc5290b1a04a4a5396612dc24e2acabc01f00460594a1259398bd21d54c9ac5c10c8963fe03693138ad64c4ac5cc57327ad54062bd87a12a01628e25290ca96432c8435597dd8a964e0aab1c5eb26a107562fe86212ac60752bd6c8c50d355e9629484d6aed34e7caae53b580764ed22d7c0f50b5d5cbe2fe805332b15b6e1fb9350adaf1e9c3e456a38bfa6562ae6c03f2b9959c602093e8accb1da416f55e98b8e1d72aedcf151e1e1ddc77b54e18e1e0b82a1dd38b12054fce0a68569302d4f0e85684dca647046c87a491f856e09b2275c37b30e50d3627684eb06992086412891f104247dc061869326454ebe295849f28524eba277c917103e1e7c2779162a5b7225440f92daa75b0de4a1d46b78bca0f3435b81b2a64f066c0949314a5f70dec95ed5d92339120e1f0848308bd4976c7f9416a44b121cc5c514f829a46841d084f510d621b48bb912724e21f6288bc72325f542d672087ba88a7205c40d888f12221eec3db853d08a5334e16681b9063133462bc9278998f02b4c6c880127e532fe1b196a2996b0534a4f4c8d817242d2629c01301612d8e3b590f29587120c98549d78ae602b4b9349d38ed64cda21ec153293d0f2e2bd855e80d72b0c0358cd3087a0f2c62989d319a215d465f8cc713ae32340a9837922d2124c2cb88b71172217c893926f321d275e561806b19a610f44e98cd1197e331c6678b630796314c1cb81290aea275c1969117262a02e40688cb5307e62f445b88b9316a459434b98672232177438e84ad200a0dcc11990851f19445e561806b19a610f44e98cd1197e331c667838d16c5333e0a695da997f333c65f94f913a633441e58c53087a01ac6698ac3032a2f145b14ccf80d6334c4e98cd10f2e10f456185750796314c613872f09ca451c8a58b6306ea0de45f98c8c981b48946154bc58aea0dec0a692d5325a451c42c80d705ee445c0bc49d3978a10f41e58c5300d6334c6068cc7227a274c6678b632e6e4972606d8a5229e32fc5618569178a22e48938c0d2496040461a91ad16c649768df8c8c981b2f1421e83cb18a601ac6698ccf2e6e3bfc646836118192f1621e83cb18a601ac6698bc524ba333cb9b9969191949765e28195198e453c65f8ac323b354f492583c5020262942499326a29f2b0c1e58c531c4f411c08488b91953449c92e4bc5887a0e5c5b189d30335275629785790b3e1d0ca9e924b02324a6c3c549d38af22b0c0a6843d00d6334c1bd83cb18a627544ec89d310d6204482983a1253a333c1569841197e2f143a198af0f161db43b48633209e4eb24e9c52f1586053421e806b19a60dec1e58c5313ae274c85398732bb205dc0bc868d191a139c05c80c30f4e32d48368ca9014e02b49f38ccf197e1d0c9f54863a14e4f8a3afc811224e45dc45c87d909ca16521e5cac3087a389c646806b19a61e7c1bc81530ebe331c29789d513b2453c8ec8cd10aea218c5b181290796333cca49187028e040408b91ad27162044893818910be45dc436815d066e1f6c1d0966f04521a3415595a287974bc48bb83caa3b3453c21e8ac31c4e32340358cd302a61d7c66392b9227a32fc667856f2c0a4af448b514f8ebe331c0ca8b6310c647646684863887a2b0c7138c8d00d6334c3cf837902a61d7c66392d5325a451c6f395d910c60ab48a783cb2031476621e839700d6389c3af8cc7032a0e546468cd313aa27648ec8ccf0e8a62bc3b68769181a484682795e8a3b30de4a4a900106d26102713c75f198e389c23a843d00d6334c56189d513b2476415582ad308208cc5e2835d03725f2c1368669014247cc6688579257219ec65f91c524f21c4c39e92f908aa01f465451d9887a01ac6698ac323b22d8c1bd814d25aa334495c80ad197e2b0c2b797baa3b31d7c8de8cc68ebf4844646806b19a6389c23a843d158615a42cb88b70ebe02e4c3d8b630b1e034406580c523b212ba908ce2708ea2b0c2b485971172449c0a99210a3b301ac6698e2708ea10f456185690b2e22dc3af80b930f62d8c0948e3b2cde045cb32475f958615a471384750b2e22e4893875f16c604a4a7093c323b204048d690b519195386094843d00d6334c1ba8379262a32329e1c06b19a62b0c66885691c4e11d42cb88b922ca446438988b722ee4c349778ccf0ec262ba8ecc06b19a610f456185691c4e11d42cb88b710be4764646815331720de43cf8335199e3034166874506d20c5a8ecc75f16c6456e09490b5871a4c523afc06b19a610f456185691c4e11d42cb88b9224e22dc853858f072e05cc1bd814d02ee066c090875f0202050c29984b09c4f10f41cb806b19a62b0c4ea89d9216a331c2b4915b16c6066c1bd814d258e61e4aed8c8d196a334471d92b9197e411c45b90a730f661cc0bb80b90d1a4f0c090849308e2538c71384fd022e64e28add0b5198e124c0358cd3087a42d46638ac30ad2165c46191fb1172449c45b917710be456c3ba82e523b2))))) (q (q (q (ReplayFast.packedGroup 6 0x61f60618e80af9f04a43fac52f2dc10f263dc91650fe903062c585790f42225ccab40bd817a03041e497ceac471e842bc92b332ad577e4e385c90b861b0434986bf095a40b2a48c8b72d41399e1c495428a871daca4844e185720eda1a6c34d1382150c73384e09e5701f431e95de9ccf0dd44e380110046007c00c89d1090e679a270c4e10a86271c0088023003e00644e884871cce62648248e7313da270cb11837d1e55399e4e3854309c22744243834d00221724011801f0b8600648a999eb2c4626940c9812913da1afcca58693095e3c2a270d9e909c239cc2e1801912fe077c7334e738326631a733c54313a2271c0088023003e006406996231cce0df4b3f89ec9ccf030c2438e731cce61f40f881eb2e211386cf48543138e0044011801f00320dd44e8848709c21444094917b2c463cac4e144e18a8627441ba89c70022008c00f80192bda27b43cf99e50aca10c4243858102aa030c96d983509c21fcacf4c54313a214d41a689c70022008c00f801933d2454c4bf8489056267acb1189a5032604a49b7818f13da01a405c8693316a5c42cf5c075306e0df4346873313d967a61ba89c70022008c00f801922a61224cf3c07533cb0e1cb1159df877e0044011801f003225a4a9e8974b3b70a243f455d382aa054c49055358aba1f222a1c34d1382271c0cc887b31b6153496195d3096610c423a856119f216040088023003e006405880d32a6a24844ba81530f3202b42a188af1036223c0b789d702020f1cbf18964aa6b54d44a78e178186385aa9ac155086216043cc9631112a207c0aa9534aba757ec4e652c3870e54fa73cc71323110d361a692c30b0e574ccf18377072e0cb44e3801f003227942bc995701a61e8473c434da586574ccf189c706ee0044011801f003258bc2ba834d2bda04849f1881f22ca56e438991cc869b1e640aa858113da10c41a652c3a5862742ae9d2c3138e27440088023003e0064b1799e1032a44f4ae981530022007c6b7c581086215cca4f80ad016220446b788aaaba71e7c3cc8a58a893205c44789d6a58751240088023003e0064b1189c72892676c96189ed2bda04848b190a7116e411ccf2856933ad4b0e1bb89c72892676c9619405090a574c2b199deb3b71e642b399db33c60ddc0aa918313d9678e0088023003e0064b1159dbabda04840088023003e0064b11856722c6429c45b99e2a8936784a2453a588f24e9445b988aa893271ca2487990b1a14d40949641317a22dc8bb99daa89351244f259e5938e678e2438596a89314d42c681292c821d841df953d13da27343cf83792892411acf0c1292bd9677e1df8a392a7a2942ceec4a528810d361bc84ef069a1fca73cc0c3072a39e2cecc3bf33b1676e3b089ed06f21f62cecca472a7a28dacebc3bf0022008c00f8019128654f44a759d58ed646a2ce9c0110046007c00c962eb3a31e9ca1259cf8e966622ce6c52909b150962c6815f2849445e28f9116b39715dc812546586c65192cc4c5293311483e08081530ad2483ac66c21b3199672628c8c1ab38f449c65a59c58aaa153c28959c38a8a151ca4247018a3a1c026f1c54d1bc567060b680e9267f052c99f4801818620049344cff86ee33facdfd505319566f62bd84d6ad0719fcb4159bb8af2167acdcc8691089621e2fb9886b36f0a4c1d859b58ca2554234ec6530d3966ce06b8e76b3632044a4f551b8b0210c445599829b83035c6e051e387c20f1c21897d923c6116a98cc88f08994bc697887232631487e08d921ea2f31e7c98791792a3566bebb984e525dd66b60fb8f5eb3571a4c8cb59a9890a1a4c92e59a781a212aa9e9d2bd112e304295ecc1119f22cbc608852f0af22a4495e806b0b3e128c2b993d7180d4af6548852f180615e415992bd181e669c5f792b91812167c23a9537016a4a34603849f27a63012cd3c14d064266968f699a3b2d221b295ec14d180615e44ea8c09257a2fbc94e912710da0e841ba925933394af660192792b8a3004609999d257966861c7961ab33f14bc969599d86f6304a82ac7a120a9666e05c9050a50b035c942599983ca3e82ccbc79f2765473ea4f91cf2c0966563b183212ff9664eaec9219255221fc44e84f32e7166461148338b31f0f144eb598dafa26292cc5c0ad314a41f40b3598982361372cc3c59509ce458a9c9c52d272505ee244817aa1df43bcab754f78e9643d29ead17711261a4c24494f6998f11f4663528d81860acc9ea84f325195496a928ee882f70dec0bd598588f619cc3cb98670d26465c482598391161142a46d48d2c1566061bc9494b2ff0e84410c375320905ee3498821018605ea8f9c673092a47ca9f2d3e51209446e88d87dab2fb0de41d050efa1de5562c68d8d10f155d560a69755245d509e29691fd094a18dc8bd85770f161434a13546d815a51b270bc0ad1c2d073ea8281ceb2f7069c0d28220b157005c00e80d3325d509e21199610bea509a98ec50d0ed24c72869d0d33155227e28c83c708ee0f8444f57e183320e24bf058d1a19643d4af3804b253544560a68c35222a05dabe8d07d293d545621084b09ecf4e5431c82bf30c219dc35186f49e730e041db4ecf8e12634275dcecf03fe3aea795c0c32a2a61f4be846238eda188c3c84f1d9e3a3e7c7b381e31e713c76cbd8f2b03d63c72cbdc1e503ee) (q (ReplayFast.packedGroup 6 0x7c06989c7090e03042e485bb0d0a27f4501876b0f5a28ec73f8a5512da15949994a55890e295403a983706ea5c7a52ac67312ed28ee24380c312da25dc4b1987505661a34c5092e8940716ec2e486850b1e12b400c801f01a6271c2438a3b24a23a04061896c93fb16ec2e486851406257c4fe80c30ce639fa528c58f095a006400f80d3138e121c0608a5130fa257a528c58f095a006400f80d3138e121c8a08a4f018625b4aef897a949f121c7404a47a64e5332512c975144a2906c838986944b277451289e4947b17644584a3b94b2577c5284a258f6616ec2e48a250d0a163c25689c7090e0efc008801f203640ac0588a2f8892394a512c9c7018228942b384870b2e22dc4498a2e947314c42144a2f938e121c2e18019025232347e994bf0d1a0e344c389c304660aec8248a2d83be0a8a512c567144a22e4893888d22ca24d41df80ad13ae527c0b3854102021ee438984c3216627da514c2c11e71289624383bf317a505c501953d13ed25d606089b8929f0dd49f149458c324a9a4a1c569029a121c0619517311a65ca223c7ad284a0e440af85cd0046588411982df06a903060608a24869b0e1caa440c1b3a603042b489c70a3e0d3424299e70b250d36223806a81832744223806b01820d344e3894319f2672c4a28a3b02a615d467c8a3b0332362452949438182250c67c89e4928713042e6834d0b76030467c8755127f1c8c0cc8f14888f25d44e3844702aa24fc28f9834927f62e44a34447927e111c2998011003e02c44ba80c1069a17342dd8943128e25ac056858d145e153451690250eaa291c51b87231c51250e22385330022007c4e3843101820d342c080230032147cb5088b9224e10f4490858d129e28bc2a6814b2c62250c5149024945f56fc4c1c38b2a7d253e3cf879912a2637c4a7493f938e25d406081932ba624844b5851f2fa25a82223c9750182271c00f80190952260c0c995d301a6111c490896512d602b423e852125ea37944bb8a2912d1111e008801f016210c41df847d01864db470e8e7b116e111c056893f11da251a4c1c9750952271c00f8019145e260c2608975095228e44908965015a3c1a51cd8c70181260e4ba84a91306271c00f8019145f05cc069847d276d260e4e38975095228bc060834d1452260a517c011003e02c451b894508f24afa514c975138e0efc294857b09b20404516847d145128b6060834d0b1a04a4c6f96e09453574c490896b015a51524c1c983204a14a4514896512ee25ac23e852125ea2482514c545295256fa4c1cd3d146e251451d847925e925d606089c70022007c0cc8cf92bf652640588975128a28ec0a987991add25d6060819910f611d4afd8cf90a5e161c1a689c7130625d40cb95be9307271c1a6801f003205cc0698e1714ae24fa4bac92112ca51b44bb49738d021bd2164c2b30745030651282c913820d344e380c10a6625d4ce9815311ce15a445c912702d604044c189731399260e1df84d909ba15ec3898c1513c925d60088023003e0064b1789d1145215bc29983bf0022008c1e0801f0032129461e84230c26260c8fe854b323a4a543b08a2d27ae25d2516c51b0f321c8c1e44a2993a230f4ce589cc9307054ccf89049130616045258c3d33962964a4b8a3c930728a42b493211842260a514d22512a1030651282c913820d344e38a2913a201acce980110b92007c2dd80c1145a2792060c52b056666042c3832d018256fca4a4a2d8aea1ecc0a980ad0ce6294c05886851ae928a651299d3144f054c2b4976a92e7158c0a9976a929b15d4826881b12224622411c79f06f21a4c88d42c9869a25cc41182c9144e15ec5168a2f148228a428e83bf0a52253426c8569020230948614a2f869a27044b988230592289c516857b077e14a495c84d70e2628bc51c8a4f0c2a270a527c77b0642265a51cc0110046007c00c88fd235e239cb174a2f90462742516c57b149e28fc1df85291296483c26c4a27904625cc51784a7144a34f41a696df077e28b45138a3f1472158c1e39089202e1ddc7f94a2d904625cc51784a7144a0d34b6f89c3077e185480b83c7139928ae24294171176220c45c888d0ac614741f08431078e64f49b54a25869a2772164c973104601ac1a689c7059229045148a55090a53f445c8a23a2ca582a164c2c902a60d34b6f89c7094e28bc6db9027144a1854515879927490b261a696df128e0b2451184a7204d208e1a689732dbe208c035832d0b9a16ec06099cb0eaa28b44ee4a538f321604218948c945b270c30a8a2d206e2732516c32d01822792411c34d12e627044e38a2d149e294cb02891d104657fc9cc896c945b0d3451689dcabff161cbe75495aba657fc4bd4a2d938225cc1a696df138e525451684810c2a12ac81355bf82525b82a4ac379056652524b9c9c1069a271ccf489c312e6674aa4bc56b086205f252bc94f129a0efc2e685bb128a1d54a4b497392e6004400f80b114ae672c2b9843102a61604056949f1022205ccf5888f14760f1c4eb4a578b0e0cb4b11497392e615cc0a9949f27ae204440b9177111e58144eb897b2b7e148cce5819525a525ce008801f02a6295c2b993d70f3e25cc0ca8d6eb3e3054c8e759efb2d2245acf6c7b327a567ae3cc8d77115567a64e189c713a2674c28e96a133cf22e4cf2d1270879) (ReplayFast.packedGroup 6 0xdbcc208efd1dba3bbc10e82170f1e3b0c3b482f5243a2fba8d3c38d2719454e3cf8379073e45b49df8872a237061c0cd485d83de4a6241bc85d106d12ee25e84bb280d430e1108a55175942ce1ae8c02909f213c42046998ca655ec36585fb108a21a434c5089904e42c41155063897212fcc0e5061808256ca824c5db03d217f431050378dce53127f9c5e70dda190a7e9c6f30b3d3e862f58424986f0e341aa4bfd8e5e1c9461b4bf797fa1c8c5fb4f6980866322755c7c51d553d762ff957330261a6a7abd0b732be135a79cc32516353aae2f798809d4714649014e8d8a9211aa517ca2f1ca2406c222901e945f28bc81584431cad28be2208a2e9c6f3a8caad8e8d05ea3aaa419c6532ade20cc1174e219c4238da796d88505a13ca61ea93cb32c53c7e39197509e371baca62491586f624522f1c0370bc53c5e28898ec9e0f1eb4c1c4e878722418a44fc49325e91ade2b5889e8d3f1eac34f403980721ada73fc52331e939f63b599209cf71c14c6045a18f661682730c25b2b5d027604e97289c9f505403a4455b0da1152714c57926ad387624493669c2f146c9054e098b025bb2703c5652be537ce29493ea9bdf058cb334ded8ada50426f2c579297937662bb970e89071f5c8fc84829b6f0e243b585350e661af403a8995281136263b686072ab935d677b8ee5040635d46c68de09aeb3b9477b81eb1da135be0c983b6991b46b40809122976f124c5db4c758ae631d429f853d2f92527a63ac573015a114499e888f0a8224343dd49b1815a15c48939165293e059c2a081011361308615991a10742139cc2e4bf382aa159cc0b4a598bc240fa52bca5714b2418410282031bdd296652b8ded1eae081c7b44a5794ae29640f681ef1c0d296652b8df303ea3e8252bc1eb03e607c46fe4a5594ae295479481eb03e63cb252bca5732ea07dc0ff8f5c94af3c6c78b82051e3d29560f181e93331294670581e71e81293e2db95e8948338246ec82e91c0528fe2f0955894772e245c08723170d28ae2dc91ca945315a463a4a13856e5f2a4f9c56902a6284c5af8377280a242466289f3074222dc45c90a7224e5e74c484a138ad2284c662879f06f21d7c21e4a139426280c6584a258d7a653a4f9c56911ce165c660849d13e601aa509c56902a6121c503d7d10b2d280e35e812907260344ca781910a1a4bb24fbc449200527ce4e589cd0ed6626483f8bc1189e0c7c8d3839e93b333049198c4e938f14d40c9936e92ef204494e49758ade02a40838168818306e410f4075938e030403a99d313ca15d49eb444783724dd203ac975088e01d44e0898706b61e9c3408de328d101d622389750f6603040b98075257a24c62bc99548feb14bccdd40758182271c3fa89d113da0dec03a853b30f101d63fa89d100ea03044e389ed06f6147c8e047f592ea4a44223c0c1138e111c4ec89310b93122494644479382030403a89c7072e172428f87f5090e0b4445b90a71126111a3fac975324627b22e4c5c90b8625d4c9186bf12ee1fd467c8a4a92ef33e451f47f592ea271c349835b2015111e243936722a50306cf1858d00ea1dd409480c10fea111c4e840c1b3c60304223839117e62742060d9e30252111c2c680c10b9216ec4fd852f2c82550403a81290b1a14bcb2087750b9a170c3b9497383264d224a9c4d706221362223d9e312ea254c223858d00ea1dd409485292dc125b62bd99d092a7254ca12879533a227944e6942300e9254e2c78a410af9111e223898691371e5c90248258ec6489c615407580ea678c4128975113625b44a98a2092db226c4ba89dd228227b244dc96d113606644b6897313ba226c4ba9307145212aa4b9c96d0b922774cee87d50b861afc44d8075138e004400f801901a602c40cc89730d26385c4a549738186398244dc96d113615dc4b9489b913625da4b9c9c7104a030c00c8075003e034c4b689dd077e25cccee8a072b8239f24bbc825138125ce3ea89c70b92170c50986bf0d263a1a44dd8db12d920964ee896d0182271c0088023003e00644dc88252cde254c0bd89ec904b2094a0e89ec904b67744e1837b01864f7c44d8825126205e60a6817880eb01d44e881950022007c05891eb33a525b603a89d092cb15c4cc24953985a2772493d8b530dd248628e93971126524203ac9dd0182271c00f8019144a034c4b6892112a601d43468927306e257a493c68d138e121c493876b266a0dd4c198977297e4dc4c5e49278d1a271c243983712ee25ec3cb892680eb121ccf1807506ea261c15d82a7046626e24a9c0c333c5249e2b28431296d24864b68019003e034c2c780c1138e0efc1e08965095214c431b842900d2249c061895f0f66677c2438011003e02c449080ad282e51fc4618669101254ec155895306c24ad2493c7b3090e249ccef85650a2e24842c980ad1186202407449278f66249c66399d6924f331c2439417116e230cc4688090d1a03b41558973124d25961df953d090e51044b280c31cf6397c50189f7078e27ca501c58f033627f61ad941892cb1ecc1df8011003e677c4b283c70162393c490496d938e121c2c780c1077e0f042568a5113fa1ecc50180c312be25b44b199df31060acc515941712f6259445e86930a62108c472940e9407163c2568019003e034c52789c693fb29442c784ad0032))) (q (ReplayFast.packedGroup 6 0x5343dc890f103222949358cef242623b2849c7ad2126323a946c7ad156e4ad4550928d0fc24bb42a192f4a5db1f8c95a87ad0f520b7497687a1076e0ecc1b882472a5d164ec248592a5db2a8494687e125da4bd6562948f15814bb63d487a10a96570caf185e90eba4af4976892d0cbd4bb61c492b4a51b4a3495a52bf8d7a4eba95ac32f157148a615b8faca1271c94bbb4733afa6135c37a465f8f521cccaf18e7d0cbd1f863d08ac70aba1f844c192b48fc31e843f0832f19421e842a598db19951f863d087e116cd135e2f585e909ad1f8684987e124524ad294cc2ab054d48a61c487330f4248a489388b93126147c66a52298e661ea43d0854b029a30d494e810111da330a849d2b50f521e842ae854b0b1648a4ae195e31cfa18043ae9299257a278484952bd877e57b409895c8a5331f8c3d087ad076e0ecc15c8370a4531f8c95a855d2a7e4a643f087a90f42152c665856916ce33540a6851f2452330c9e088eca56b0cbc3d08ca0a5330cbc3d08ca1251b152cc6d5195893a01aa513c6ad00d51f863d08c56865f1e843f0832f18ad1fe608c811327190cbe3f0919502521eb43d482dd0f420e5c1b6855d1fba289c1c990010322311c1978f8b00d609f43fc4a278f5a1f848ca854b24a23144cea8c471542289c62a5251832a557a8fcd37b2ab946563d687e121d61e841cb836d232a47e4905c19b1dfd47e63f08aa10f5a47e4623806b2f1a13a462651f9829a15d415997bca32b1f845a0481d903a22e28c5d65b0f7543ae875975316851fe61598fac8dff1c8c55540f581ea00bc3fc86fe903b14a448947e18f421eb41cb836d23f220743f04fe98ed614b4adc85e90f2138161748eac903b1dac3d487ad0aaa162c29a82dd103a04c4c57955d2bda52142f491b9034a465240ec7ad0f520b743b587ab0f42152cae1955d0bd262b41df98d5034a4a623f0d20b103a1f843d087ad072e0db45628fef0f421e542ba8e050f72243c40c8fe90eb240327f4c7a90f421eb42a588ed020241346474e058f5a0bdc1758c8f191b4134a23990e93b349bc8e648ed8a5243f240ec3750fc21e843d4855d0f2a152c64688ed231620749478a6116ca1c949029601129a2d845af81010a5e43f240ed18b0fc20dd44768c8d0f2a207470292511e6e2764084894c93b3276465e4f378e4a1cbc6604e058f421eb41cb836d0fc21ea42ae854b098214a481292b521fa044c08c8131026e3cdc19087251c093cde9c68b649c0b38147f691070eae59ac2f48fe91e6e3fac1ff8201007120768c587e106ea23b46468795032a29844ad895916ca15d41908725103a58044a6806b16be0404a7252519582417455f518ba4a214d43b587a90f421e448c5878ca4a31e843d6839706da1f843d482dd11da323492895b925194a669bd90cea51b149c95a854b09ae0efc94685f928f549463f088ed191a1d1c2939251256a4a64cf0895aa56b24b44ac89cf1406054c4e28913117262f294cc747251b0dd43d491910e6549461ba87a90a96426c0ca873312b625648c8418b825206540c5481d903a47b2907c29d1ee923b664683750fc21e843d6839706da2adc5ab85750f5a26dc4dc87a905ba1eac2ae87950a9604a40c58195191641749198c89191e14a43b599c511da46d408c878f28f64decc6548ed936e26e438987470f72174c48783ed235e23b46424c8d86ea1f843d487ab0f5a1e541bb89b9156e26dc2ba8c8d063e0c84ac1994126f61dac29a87bf0f1e322c389905d0f723224487920f0e8e46bc64285d30b2e01f41f6847532c132363d68377156e05344db89b906ea1f843d487a10a96323464299c9191214a49078c8b24a243f48da91930e6549460a685750f5a0ddc4db89b906ea1e54080816b1036244491087bf3281244e2ba87950a96449c8b2891302d5483e2ba87950a961474bb988b9224e459461a891392261ee2646c7ad06ee26dc4dc83750f521e542a58c8d191641749198c8932821dac9a08fd1a3221fb2646c533029a15d41bb87ad0f2a152c8fe806b23da21b48939165253a05ac3dc891319111f863d087ad1fa21f84bad8c8c9fa31ea43d682dc8fc3483c29a876b0f421f843c889e117921ea43d587a113ca4dea3f0d20f0a6a1dac3d687a1072e0db43d4855d0ab215542a581e1063e3bbc7f3955d315e17a43ae99bf1fa23cdc09b81311c0a1f840f390b91ec9489e86785f73159489602498caa41f1e8466a920b8f421eb41cb836d2415480ec5c8cb8991b1e846468b669d8721b41d04c8d87261eb48fc8ec30f420e5c1b692030f4215740948195032202e466585690252280c65c848724163354cea853500d6515c15988b91186449c4048c8ca4170c847f752038f5a1e8464851f98f5a1e8483c4ec38f422b1a410c85f10d5085e10b8713104230b4bd393d3032a2a445978c010aea0ddcbbf924931326102410cc131d862eb410b871327a620845488c2b228e24448fd9841130a261ccbf8b2e9043085c389863927260afc3b0942f00ea2a449e98575228e452c4c28821165d3b0e0f0924927a6480c8fc4217842e4f4c92491f915224b547615203a5aa2a428fccb2f032a5e9a8f5c6732bfa582a8e5d5d525dd085e5488217271e4f4c761806b23832cbc15992d49d8756e46094217a71e4f4c3d98535072e04a40ca91bf20be) (q (ReplayFast.packedGroup 6 0x47a841c1090ade420c935412fa71604ba246c48d078e113a750c14d0ade457c0b64e918af6479c0e799bc82cb0bdc72240fd81fa05924eccea113b23a42a54c07d0c7a089a9d4c6132751525ea428644815f006c00680aea92b576440854918016548a75cceb929220bd417b8e90a9233a9c17c8f40a91b064c530547fafaa0a8aa36c7350e8218e4c534ef5a9ae384a766c2ab01ce036c7374ec9a2820e1432088d70ee24ec2760c6b90ee261d275dcec11d763b32760cec11dea07947644ec183d207cc76054558f4e098c12487cb1bc60d4c75288a9803622a27ffd4f9023d031e06388989dd70d2ca5983509d8f3b1c77982e71dd53aa67f38f4328aa0bd41798fff21f23aa2a2acfe71e860b9c7eb544783462f22a20c72f1e2950962bd9064a84754fc2a69250a8231dac1f887e8a7f704acc2552c58f4e0d7c98f47e38ab21f8c239497da27204048af904c8ebf25f41ba875f209925f60c98129319e4a3a0d1cb1b034629e45e18bc71772147c44f41a3834629e45e18bb9258a2f2c3b5897d258a2f2c8878bc131621c4cae1509386c6399a4bfc76b12fb0fc49fd41a3a822424c3ba8a79178625fc4be8bb9177615d40a6879906ee50145e5934920fe01ac8d990a710be57dc0bb990f066e022c09181a2a8232ec4849c2e514f22f0c5dc8bbb0aea053484989f3280a2f2c1f89410a82b4064b4554118ed64e0c35e807512fa464cc57535d85ba62fc38698ae9fa312543398fd0a3ff239c45e88e50ad20c9415792cd2fce4d748ff5409a4e21eeaa03d529027d4fae9f59378a7ff05149f5c13f0252066a3dac4c30f694c963d68354912302b440c8891264a527a9ebc3a110d621cc9e0d177235e66ba9dfc575092a02b43398fd1293d4edebd9839aa74b65045b253998ad230966129046a72f0b9c1758f54a6d729e41928ac4a6cf15ecb7a5357871a144498a80b90ed61d8427f815f140601d43d68b4b0706300c6038c0f090e62f428f88bb1186231c40491e917de38ec9c5811722465ea492452e58ec213c4972534982aa0ddcbfa53418a0a19848e352eb8aea4baa99ec4a3260d4cce0ca8129230d4c9e084929d1bb74204a3c4dcb8a6a2cca426c3072d3116c62d880df01ce372a2d8cddb01ba396a0d1c32910ae42c442681a30b6208ba97ac46509554bb62ed8201207d362e2da8d8aa56b02140f38832a51b395c72986cf1ca948ce2938512a44f17b410c8642a3f317b410c8640a16b01d4a6d86bea0f715a475e81669fa314fc2a090b508a13e8674f8e0e9e6f054cbc54db78ea646d267dd0a12009306e3d487ab24023f424fcc1530aea5d9c8e649f58bfa436a4aecfa10c8d218e80093ff1fb920760d381a905451f8640884e710c5197e050990287e34a343f0895d065e0fc432f881d02a61e54919909313f259fc4ed89f5198127e6b3f89dc903b1f84946895d065e0fc432f967f02a6315460a9787103a5a1232fc54b065e636c32f8c5093eb14a416089f88cbf0cbc1f8967f0a96636c946895d1992197c65e854b31b62744294854b31b6273c60582c713f1197e0a994ba87e30cbc32f83f10a96636c4e789d124290fc63f0928d12ba0cbc4fa865f0a96636c3d487a118360fc44764c1b997a0424c948cc88cbf1f84946895d065e197c4fa49d99e820ba479a465f8cbe054c2ba87a90f5a01ac4ec95c30e263bdc8e682dd121e3bb440c82e902d527660a990930f2a48cc6608529093a27625b9c49120f6582a4fac32f0a96636c62887e1251a2574197865f13ea01ac1978db70f5a1ea416e928d0fc225740a987a10f2a54bc77f8371048e315412a8ee5240a3c44b4286d316e527d61c4832e8cbf0e244fa919519f6152cc6d89cf0f521e842a595c31cfa197c95e875c93eb152cc6d87a90f42306cae185351cfa1d7495e865f02a627d260dcc1b19f7152cc6d8cc90f521e842a58c5107e258044768cbc9837152c0a985750f521e842cb88b9224e45940b59189020223b4b4287a10a961ea408088ed1e6e31525b9c52913b10fc62ba8101209a206c48883f093eb273c4ecc5750b2e244c45c43f1a4463322197c3f113ea33ec29a876b0f421eb41b6928d0fc225740a9832f0f521eac2a589bd193627048498c9916e6174c4ec99c523f22eec92d8d890f7e649a4ecc76b0c0a0fb43c48c950e261474b4547bfb2be489a1f8c9f519f64a343f0895d065e0fc41978cfb06ea26f44e087be87e3276440f85350a96167c23a925102a626f421e88110ed615542a5858b13822d640bb985f0242139c64b851318360fc464c8b73237127660a985750f2a449c430916513b20522849c517183533ee94687e112ba0cbc62485750f521e842a58c9f244658044878819209a04044768c9893eb0cbc624495f8aea527c33980ad2ca525764af89f512ba01aa5b9c527212527d64fa87ad0a96636c64549f98f56152c1c486ad0e6653724faccfb0fc21eb43ca92332cfe323a4aeccfb12be152cc6d8b73251a25740a687e10aea1eb495a89f9287e27d429389131172515a95acb730ed64ad4a068074a56b48545b9509389ae1d1c3c4495d865e2574849495f865e424a4aecb73134a2dcc3d6895f12ba48525b9c32f16e6424e3d68c8296e72dcc67dc7ad188d2dce3f0928d0aea1ea43d087ad0aba1e542a590931306636c67d8b730e4a) (ReplayFast.packedGroup 6 0x5bea6a9d9432a81351603585379982354c6788ebd1b3a46f45af89cb139a2f0419297f70c2e33141c78d4519863d5c8338c4f0d7a041429b8cb09b3b354c75e8cf11b3a46f45af4d9d85663674b57907d829a35626cec2b3139a272c0a699a52eba36747abc38f20ce5bdc8e24d9d871e302411982b706ba5de40dc8d9d30b209b46f780b08a6f21bc463886d224e21ac853814d09124db49f8853709ce13d4c154ebd9aa633c464482b31d7a66045af8cc50726280c03a89cb32093cce297936e9d7b05341598c891ab70ddc6acd9a3074135560a683772f75354e678816f1aa60acc05689f3197a2edc05c915b16bd354e678816f02e605340cd82b3092a32f428f88e7288a230c08088092e8254ea6a8c391148d1156136823b08a9351ec8393d29a8b47b491693be93e732244f98cbc99e305bc64c4cef8466300a675c051116531ce21a866697c31c4c971416f957e2f840b7838316bd2f865f08c33b14a671c45c4be1997a0664aaf854b0a9a02b40b794692a212e76af690649737542c1374a378256051a503d1af314924361b38efe82df2434739816e92bf5a0c37c490d9912243467c98390ae6257c5cd8493140d257e4868cf912be5d4c65e495fabd62436644890d015a2d7c6778cc2921b05bc486852f0332168c43d854b0a9a128c9398f571a8d24364868a372fea257a51bc0ad314a22e4893945d1985257e0568d551aa627e4619909318e52436bb38d5682df01ac644895f02de33e40a9890d2272040465e8a33ae5241f4917490d921a33e4519490db1be33e405681530ae6355c943972882df257c486816f0ebf0e1ca11416f8faa12540568a33227204040b7875f1aa905be0a985730ce6594c0b74a339d7a32f2486c495015a054c0948573121a065c6ae86732ca605bc0808f32921b054c48697d12e51243624a80ad02a6064c2b98d571aaa28cc51b89a5130619ccb058d5302b60574b29890d02de239408094072d722f824afcceb12be33c45ce8d5119f235126a8ccf1015a3564677d49528b9257ec1c8d5112be33e4cc68cee92bf12544af8cf49aa360e46a88f37174233e4cc68b9a9aa333acc1c98609a8b4b1c6a84cebb0ba330cc3c81991a8a33c45b88cf70ce6636c2a5887b2cfa11d4c378cea9a8b3cdc5ce8d5b3172636c6a2854b2cfb0e24b3e5879998660e4c3c8cef19e212444af5879815a517489388b91e6e62946a84c538012314ac37c0ad0ae610c4c6c9982b0db127c2d35861abb266c2c2ed5eb1989382623e8e08b0971daca9cd5392a9d610679b806ab07305340a98b70b06b59a4256583383b65a0a63ac673092a31d2c0bc5490ab21f32c09d37720055fd651b8a3324291d763c587690eb95f9e2ac855b28d15f3e3008790a5070c5c9418272af970df4b3d95d9122e2044482886101e95f260b3927f01dd0eae7d683ab20015a6e114969aaf6713d447857af9fde3ab470282f7215e40322c9c5670f32164a164c51f0591197e334865eaf1f576445b985309ce139491d482190420cd2bbbd4c92716063abb5c1b9056e5daab94c56928ad28a603e93ea9213054c2b4837712120e84b94816d01ca035c51457299022449c85388b9330d4cae1f892729d7b064c094879f0ad233048bc88e700d60dd445b818f22ee03449958cb08ebf5ca42b4975316be44e4080875f1ab6357424e8ebd20991d7e89c81010ad2272c4e6875f19855dae17f8318aecf2d7cba9d2c719895d4605c8902ae531e7c3cc8d5c93e727cc64c571f85665ebca2b570f87e24e0ab7fd52314a95bd60df96e0addb45f46015357a6ae3042b70c077043d5b7ec838c08ad77641c601496986420e924b3c96712d241fab50c74523ad5a162f685f70f1d59be0cd85a0acd733146678cc2accf11cc03a5631a24e45940b687bb01425a6ab11c3592a8557fe1b19686abfb1214c5a55f39172624aaf6d0a304dd57a628885010c721e3a8bec35d0466656a6ccc233070253b41a587a70f9a366483742c9b0a645f416455df8d5e4ebaaeac1b900fa089a923c2b3248d03d60a9990f0aea4734826945d24de03d243ac8752099533eb8d936909c6533a9b4d71b26d241da7abd8b925862e8a4a9c9531ead574e4a987532d8a5aea4a9d0b712a51dce869860f0ee54d36a82934ca32f1a4c3cb85710ce610c48cb888b120a5e3a7abd5051eae5a6426f48ad915a243c91155c98a5e06540948140ab830b9c4ca50dd835206ac86e55bf94aa295c01f96b497fb0114c654bf797fa2fdaad7ce0f1e8e08048035583a2561f2aab9c1e91ee9490e89591d69fcb15341a947e58fca1c143b94fd585b63cd69218fd51e6a0bd47f2555b9ad20a829f4c5b932694e5ea918bac9c0b38147ee5243a72e3d041778ffc8cfb19f4a9e91c70096490c9f4487d90fa3d446f482071e5d55063d38352aa5353341515523aa4621f46c695291f4a078c7b7552983ca66b2a91cf411e5e080c0f58de91b1a3c92a8bcbad29fb21f47a08f2f040637a243ec87d1c1607dc6ff487d83fa21f2a75c3c1078611ac03a54e5ad7e2d828aac4fd22a953762b58ea2a9b7533437c54d78af61e8c39d87cca99b1abc03a86a897ff1a04a754bf18b025bfa1e5c4b907952a3e5fc8bff151e2fc49638b2ca97b003c010811ea96f14d4311912b30c262ba099c13b319204caa59c0150012)))) (q (q (ReplayFast.packedGroup 6 0x4d9465b574186322d92b84d5c1224a0c64b85814d253a206c4889708ae170c64ae58c1916c95c2666a94b12c9a01aaa50c36129415b66a1f8b64ab975704084998b06323322ae0c319224a31529ddd04711724594446856f27c2662c4eb854132d94d6e39792eaa2e752c462a9173199133b6c5c8cec904320841d051c5a14e6242892c31927764d6c8928195238a323c5b298b92a2f32dca8b978d00d5545e056856f05663552a4ac36927a547169dd935b063247143a789db13ba3c1aa04c6190815240628c8900a6b70c649ad8cd527760c64a4a806b32125e34a048b64a92b0c6479b8c8e8db3449c43086d8a8435c24438535ba6b60c643d6835d071e08cca0e835102963354bc5806a9833065460c5409b17232daa03c73d0e214eee9ad831927760e5c664819b2f46323c4848b64a7e35f5cb4853e1892602b4ae553bba6b645f42b783191992145c2ca88b9224e10f4647535b8632303a982c4ff23214966159806aa3e340041cc8feea323045cbd4511da09e284a798d05705bd3c761c98f1d299201d40974f1d872628940688511031d39e68d2867b240139a61c890669ccb15243334e5b8fda1fac28898e48d570e440af8354865f1c4cb85881486330c641cb86ab32121ba41974e4f88fa61ba590c03b1e6202c2470c31f16352146c5c8c4c8dd32c8403a98990ed641fca13955d002e007400781a50352214406986e92706152cc9786f326091ba637488e08d570c641cb86ab065d378e6f195b0969b56bc5d644cb8ade6114265810916992ff61378bfd04e52f9e00a812727c1268613796e704e51aae4d095c50ed662bc3898c2d072e14d4c4c955d22f605cc94a85590d562f9c83f4d4b83364eea5f3c9cf136e62c44f046ab8782004403a8e4f0d56066c37686f3284211cc9dd8293061e0c441379396934367544ad895920fd2386058807f04e2545a428c6ed0dc65f74982432f865e4b2218cc06b0632214461688e13212162c1cb832f0af2655ca08876b0fce0a7c14486bd110e25640a681a503560acca0883752b721c4c3f089a10186447473495c11cc923866168851072e0db415994110ed60cbc3f382891f591f860a687e0910f5e04adc47e1a53a1f8483a4851985a0accadc87390e261dac29a87911fd25714c84856f10a21dac44389e10d721fb49c1837513ca15540a6858b23725edca4248878b165e5c4db89b90d72502c9c183750aaa46e49ad989a90a30accadc87131fd22d9c3b589590d721fb49c183750f2a5df235cc6bd00ea464218cc31900d512068c88459a3724e0a18cc459072e0c640cd8481072e0cbc3b5856f0d721fbc1ba971e8d73127415985170ade165445e88e50a6a1dac34686bd0dbe184c35c88f70e261e3a35cc109189a60dc5a044818a2e15bc2ca88bd11ca1ae42b7971f06ea14d428b8595116e429c45c9127117a2394159876b10a2053461a8909020212048c387ef024215649f8966d190d21462b785170b2a22e489395c5277e2d9a35cc5350ed661d435e80750566127442886b88633116418c8397065e04a428b856f0b2a22f447288c3101214d43b583930fde1a34159849d0dbe184c3c7871311ee04040a280692a750c6622c95c533c204a428b856f0b2a22f447288c3101222e48b291270a6a1dac1c988870566127418c87ef0aba67140c8806101720314076806926f204040888117235a26dc012431989021ae48d681ab034a27840808e790631221e1c999e1025214d43b5839702be1eb48db8a471c763b045a5868d0d660a5c8d3918f32b6045c388878f06ba4de4309937b2cae01e444386de88b3116403546d9a2ca47c222cc4590db22f9c1cb819b0566238492c93850d7a0a7c1448e5b2e962d825f3c76b30ea1af43468b61029a3144a4a8cb28db34b9c36c88e19996322c62881090e5e253236cc76b072e0cbc1c987ef14064b9c2c5815f148e0a5ccad835506e6388414e828b052e1a34094853530ca144c30582b3025214d426088e1028a03e408f8ecf0db201243c78be71a96103c2448f1c91c314d403c84130f1e213452a8bc28db315bc260810101f2047ca8f8ecf009209c43c786690c261b64a0488e09c430a2c14e81290a6a6194289860b0c7a5b6222cc3971c42066cae2856f08b20acc5b08c8b199605341bb94072df746840808121230d116615995c50a6a2d8422c8ccaa5c701a49bc4e21ab8a38846458f3719951ae63b5868d0d721acc36f918f25c538861c887ad02be2d2c71d8397148e1dac8db99e1025214d476086b3271a0a5c145918f022e656c388878f26f20d749bd80410076595c0568e20a81f15340c44c05a53a3142240c9b9136e1dac34686bd0d721acc2408c86910f125c6024481a31e503a22cc76b30ea1af403a86b30d1a3b040a6856f139e32cc8c787110f1e46443098631194e14641f084810dbe237c47088e91126449c8b2888708b15ae60d18be6aca7068c59455ed999650fc62b445988b265bc0b5551196c22d045b394c78212531a428c1ab10a22612a4ad29d323e2042a11c1db2371503e3c78485281d5026893916528114db640891271036217c4368911321e0e7c1d0936d2311501e1bb814d02d625346468811224e429c4369163073e0e84091936d855e4062943d2510a9a062a8f8d90f23e24132916c7b31d7b24c49e94d9d86d2) (q (ReplayFast.packedGroup 6 0x49fe15692b0a4270ab493f92b081d702fc18c80eb19b2145c18c889f1925225609481911206052c90993a681d70c6466640bf81d602fc44a8e2718ad2256a63868f2776313205fcccb22b61a3c05c8c51196657c405f84e3112a5c6a075c0a90d1e03aa9add2ef30c630aa075c0750a6a4d6c9f08c0b208e230c40492490926261407553e1a2b6032c1c68e3b025216341ae9793057608cc67597e505aa15549c596e3022e070c60395b72a514efe1c6835d057633acbf2879527161eec3348c06a6b738ec0af81290a6a18e48c882bf32f6469a958c48f25614cfe39780ad181a059a997c1091bb7376c0b34e51a00639441ae80b4a3630d3c8848354a33346c48d64fbfa942302a668c397184b1d14c86938f0739301e119835d038609ba427c109184902a603580a90f660c644278897180e0acc1cb83952b164f4c7d8900104be02b47264c0799a20acc3d993d306c23eb4a2a9198980b1ecca33484f8632213c6038c051f7e15bcb8f958b0ade5c7c1bc8375208e22e489381290ade311c084929d24e2052c29f819129a203446434c059f7e0acc602482182a61e7c1bc8820980b322c0a98379180a0e827dfcccd208e22e489393be980f213c0548319265e301c7df90471172449c99f856f2e3e0dd41bd906f1682052c94e533f8ade5c7c1bd8b2e9f7f0acc7df4c078a6a0acc2b78129320e456c05c80d11816411c24e88b91186449c40480ed00d20514080816b24e214fca688c06a65f40649ad484f863215bc997884f27c24cfca5853e18ade333499fd58b2e3d213e99782b3063215bc09495cb109e411c46188090ade5c7c1ba93e1267e4142427cc8b02a6213aae5cccd192656f60a993e0a65f02a41cb932f03364a02a58c39703360acca588b609f7f2d847df8c50ab770f1c8014cd1912e1ecc1cb8cd1072a562ca33d49520014efe6498153253a3162602c86d224e30129adcb6918b250fc666532fa2b6034403a80cb0f4e0e340af8b4b02520d7c71d8745258a045c18e803f26f14bde1b495baa3e71ecc6a3516786f6453a834d06f165d4066c838c12886b0de421a4875922e449c43a40a9815201aa21ad147325a40646f340a9886a02a483441b5836a0ca2834c3190ade0acc648815319b2213e1bc97bc815347cc21a80a9063241a4159856f2b160e84435886d10be449c8b280bf1926054c3cc977f321e0cdc8d6944d0f76040c051884f2b2541a6159856f032a41e40ca93330202045c0948c93235a449c43683a106ea27a44f69776886b10d40354987811a0a9221ac98701520c6466c8435237a0acc5b38c571f7f0dec084914e886b0c64054898719b246f4159856f22ce2d9c4f089e5179205341bd817b27a632e41ae8233015a125432780b9100a32b4834906d093e10bc2ac855b086a1a3435d835109d6463c144881111163efc91784c30899201624a851900da18641e3953b100a102a8b3c2e505660cb40f08b67029a0dec0bd8cb922ce32b424d93d306ba08cc0dc82b704da3e9405083290c9e215c05d90b104563e0a975d7b12e654b8e0dc95bd25134a241894987930e01aa8e0c2b72d79261e8f98986a3070d74914498781520c648de898716d13cb6c5c8cba930f0534bc5491f86ba19c60dc8233123d02fe084935a81530c6405480bf00d60c646659047118647ec66c8c91056665f205fc06b0ce202fa46cc379188d19c682388b9224e4efa05fd1f3199902a60358319015219c42b780bf1996411c45c912718ae0424a1f929d24e254448ad853f01a2534465c40bf8ce20c6405483970ade0acc6659047116e22e48539127130e066c77289df13c62d9c0a6837b230661ec9f189751e0a1e7405f80bb02460a0413d80071da23b5c42088d8930f411c4618809093a0acc4f0898699d7057c1c69466930f2794075468f81a2456a338c31901523362075ce3b0252057c8ad91a70172045c97180ec815302a403580eb056619c496a95108ce304a433894c7208e127445b915b017203449af8c4c8ce331441c681090e5e57c498a92eb09ca034448b932f0d2632ca075c39701d6066c77f835d238103ae71d8797065a14d42b78129056603ac28b90472e3e127479688b71172230c1ba867122ee45944049315185602e4389871b224662bc08081170ec24bdc99783bb0d1e4214675835d130e26149c54ceb9f5a131e13e8f8a81d704a471d838d13a2273c98a938b0172034408b8cb326f212249af80692e2102a603580a9199a531c62c40a9aef65d8c1cb819b025214d42b78ccd0a2e411c45c88c3117a449c843916510122394159971f093a3eb41ba8a470172448c07680eb020202a405192eb24e205ac26387130e361cb43dd814f07761e2c335861305061b7c7ba819f0bfe33aaae0cc912a2f2d9c9638ccaa7672fc448b5019a766040c80c50e58f1a43943c854778ade1cbcc4a9432899351dc26454b186f60534b7d914ea6cb31646289125999e57b218cd5cb224a14bccdd847506324d94ae09709029a4a744089941191e617ca8b5125ab825c2418c912526ca6504a5887e0ae13572cb8488972e815c26ae08109063244949b284c12e164d9418c9125072e0db4b8495caae1764dc5d4894d16ed5c262608759032a52c477e5365a83a5704ae583192e121fd423a970b029a4a7440890a711260e3c833868d0d7a) (ReplayFast.packedGroup 6 0x216a169c0bf0146411c45c9165011615bc1cb89dd071a291c05c80d1196e121c92e8c0f0d26641cbc9806b19aa0b4c9df432fa77e456a05fc08b199102a6299945881470c6466b808b8152028c04580bf065e10d40a6837b0cee4a74a3b8811214e224c0bc80b90fc230f4b0384a3264e609c65247e1829a4a744088893214e609c9938cb925d632b233bc4350cee581c3efc4a310a119de21a856f0fee315a21acb41086a30f43d9810927a624c433b8153264e2d6a33bcbb516d910d65a08109267e2d9a197c0bf0116028c05483190ade0cbc21a8677280a50fc6234677865e0dec0a6856f072e314408487e1253a2044853885f22ee0e5464593e302f21e7c27a80b9066e0cd43ef822905d61a3494c9198886b022c18c80a9014602fc197843501160dec82388b730f6411c45c9127029a145c2b784cbaf3a603221ac435065e0dec62887e10e263efa261c19b274110d6197912506f64d94a3b8cca865f130cac5832f086a2d8433b91808987130c1978b6716c21e9c0f084c1072e411c45c9087073a1a041b094a11bc61c4c3a0873522a2132c0848957168e18dcc544677863e2d02261c32f086b2d9c58d84c1072e4e549c7871303364e7c08094bd22a225ac7b3432f8f66544205fc3190152028c04584c3017e0e5c612832f029a509c2b78395086a21644f586770f1527ae1bd84c10c5a0f5465682ad091e0f1c7d786f3201d21661bd914725aa64b4389820303d61e2c7088d8d1eed10d618c80a90146022c26180bf072e30941978435179205341cb8c25284e15bc9c786778e2632b4a4f90811d4510d604583190152028c26180bf072e3094197837b0ade1e5c33b843517710cbe2b7958b065e2d5c0a982ad2f790cbea13856f10b22de45948b9302a64e3ca4f8519078e0cba42ccb1b0cef4e4c9c7876103631c4c8a540bf8986022c05180a9072e06c442c8677017e570233bc08b25aa0ab433b48598362028c261808b015207849ce95c10cef022c6678797086a322a0d8c0a309860e5c04580a903623094a8b8b788363028c18c84c32b16022c3d981b12ca60ab49eb8b6083630e5c3d984c301460c641ca958b03363be41b78ef105ca02a40f0863903723c0476285db0361130e04580a3015219dc4f5814d284e30e4261931b195a484c5e444c386f605342b784c1228e1c4c42c878b315e18b43b0953707aa4bbc1ae9003122e130c90649eba84e4c6c2608b5b16360f1c03680ad1ca24e8c9848dc893cf045c0e183128cef022c05480a30cee0dec0a68c390ade25ec6658517208e603445b88b9250a61ea4bdc56f0fef02b442c467796c2411c45d88831172459461c85350cee2d9c28b8c2b23ca1c4c3b084f122f61e3c5ad861309164a9233bc39706ea2cbc1ae82bb25c5022e05180a90632022c9dd942716d205349f0408b81520e5c61283190152028c33b808b0fee324c66c942726b6509c2b7938f0e2602b4a2e881511423a8c65747f7a84e19dc5bd8b9502a602b4a4f897b102e2cac403927e81170c6405480a316aa19dcac58ccd029a15bc82388b71172324c66c89eb13ce429c42f95f7224e45943cc916331220cdc045904d0f76049409190ed020e1fda5aac0a306322da233bd2530f663af49298ccd16aa053428b8c390f4e14d462c907513da27a438994b723ae19dc12086a31cc92d569298c391c4e2d5261cc7a70e8a372c960835f24f218b461c87cb0a9a19dc37695b129d6471a929cb69029a494c9db942727c332bc9938c58a76f336466694c726c9494e5b49253284e4c6c9adc14d179632bc909d213293d4ca68e39568a63714d49c9938f0e921da431c8623057e65eca1794cd00ea1bd48c78679042d494e66c8b690ade130498d8ccd0a2e2f2c92982ad27e5494e0a697731172449c0b680a113d227b429a837518260d7411982bb2f2609cc13682d5310e32a49299682a63705342b78397199a411c45c9127210e459461a816d02024c6caf487130f6e1124c22531b8336461a4bdd427172a0f1c28c848f0a6a188c4bd89790c724e3c9948713231e4f745cc84a326354b8e0cd97e899531db43b4968291b30d7497140a3863202a446c80a2976b02b46ed4a3d8c72412a46cd35b19a2225c2b78a3d27762ed428b8e2711b22ec4156980c976b4eec2b79079275a2ed40848bc3055a0e6c654886c976b2ed462e82ad02a602b49db53bb999a389c62c53ad97860c7c628535b872e641c51e839ca0f30de46454a3d8c724e549c782bf32f614343b487411ece2256a6683c3286a01d205fd90d0739028e05480a3032a02fc8df9078817f04a40ca92510a9a0624a4c853526664dbc02b9591271e0c3c77f40a3863202fc0518895147a145cbb988b9298e67946234a3da08e22e48938c9102a64a7462b489599963334645837928ee3142075c15310c25c84b1840a381d6160c17280bf015215bc259935b0a2e411c45b88b910be449c44a8c9102a61e7c1bc93ad289a1fcc19b980d0146216e32a885a88ff1c0434b8a3d08fd22569ad90471172679482388c3101222545dc82ad27764ac46438bf51909225682389b7137222e48b28c2b0e26449c28b81290a6a15bc31c91910f1e1d848f28375112a03449dd8c86a6b7332c645837926b610f4893886d07420ab45e1535b86f214d431c843d1022206c8bb891126b5))) (q (q (ReplayFast.packedGroup 6 0x22e445e87ef224e23943468c350dbe04043099187027e1e3c09387370e8e3a9451482f305d23afc77381c71db128a65148c4691c30e5c0cd8b610ad201ac77f83731682625c159923d11c1259e4b38ba298ff14d43a5811b339e04fc9cf8c7e9aaf149c3a3987e99fb53348b84cf784664fc2667c6ad2e1d2f8e1ca958b200125ee2b4897a97c30d2ca5a83509453265436b4821904227263a5925b1cc91c4638886d78d7261d2248cc35222a449c27395f288ff0e5c4f98cbd0a6a11fc3b58cc30aea61d4346806b092219cc2cb88b9117a4594472964d17c21b5a410c037010e0e5c41089f290cb463c9c74821985a32f423fd66b16bd00de23f8036890706548b7447f832a04a484d854d015a06240628e2b207a4cca197c4a301a250a498141498aea03ae5c9806a817f06ac24140a3a24e4594897949e806f021c0a48037017e03ac8ec80a2859f0404cc540eb8f66676405189cf191641e4075939b00d503ae0a982b31ab102fe01b8149010e02fc07581519df23242075c0a30a4e27aa05fc037010e05240518527025202fc1cb836d20f2322c6658c5102a61e7c2ba8c0b02a201ac15d80eb10da245c1cf92ef275a1d8431c878f0e262534174886482a315d40a982b310425dfc167936d24dd02fe6b090791916332c3b0815333de4bba01bc087006e1e9c09496df12da492c0898119029d00de0a48087006e0cbc4e489e1010e052401b832f1392456c05c868f00ea054409485690a4e0e5c65589df13c632e42438597116e22ec4618c11316a220c40486950d26448c03582ad17924fac514806900ee32b423f879b017d27aec528ea3331622e41e2810122ca642c26e49c98ad20e5c1c6868f22b6054405c89c9138a5f941b98cfd13d60aec346881c9393456c3478075130b149c6558493311622e48b28c2b0e2621c672884dc89075e4c4c2432f806e273c665915b01721a3c03a832f195632cc4e4848317864eb415683a510e2201c93444838d1e32cc03a915b19561e5c1cb93eb145201dc6538c0b017f1a3c03a915b195604a40af91a7259e18e415f80b9017e1d8465484830d1a333a05fd15b018a1a3c1c685270972163405f8e212d2129261598be293930e5c9f58cb300d601a424482b326be5c42197c12902be046cce78e3b13a2273c9bc8041234d0546094874b0236673c71d923f26f20efc2a58041029f057c1c68de2806f32f42b480ad0926629445b88b9112622348b2832f1d466634cc583bb006e14fc0a8814f08a2177c66189c9189e30ac337868f22b61c7465880b929825c6c34b9820865f32f4c5288b922ca15a471d8c09139a330c1978c248293021c524814919ee47646ab4e51878a3a8a6abccf70632333267bd2e71aae3be467b41499ca2052477cc1533319376e15b8bca829329240a48ddb19253bc6c52998b331a3a8c45c81010a820f148b297c70f713a8e05691f5314939963a5811b339e4de47ca878a9ca329240a48ccd1bb7376c2b4876b025235841f899e10a4e675450183930fde1a34035983f0566515c45c88bd22ca239436f86130f1e1c4c8c989e1231226da6edd9d519d13586293874b02363f64ce74c7f9f2a1e3a0a4c1491493021c63f8d610b1a12e43d3815f0af6157c217953d078a492c0808ddb1491378e5a5938c9bb702b4822933b02cd29269258113025254f4025896d32a6057c52491a69ac3021c63f89d31ac2124c05685690a4e6294cc588b90202449c4469165293e14fc2a0844d078a137438987b919b135864e98ccc99fb15a403584910b2e230c404905099d315cc0358b931995333e25486f69957044c08c938a93d711e44f594c087a30f4426e4c7f93a63312612c06b18ea330a5c9c0ad1fa25e2a5aac54d02965ffa594c4b92fa643224f5d3710b2d277608980fe92f712442cb88b9224e22348b2964d0e2619cc3dd914d24e20f148664957879e137221ac1a703520a8218cc5270e864932032c51300ca087a0a4c087014502fe03a858d034e4bcc86940a3872e27ca045c51908ee478a043c0a3010e022c05f814d06f6255c21a82b306320524a3b8d0119fa30f49938ce8863302fc4ab808b0632028c0a6986118c1216e83688d71c5110d6051837b029a15bcbde4319817e021c42d93d312ae10d41b480a306f605cc18c839712d70e54800443590b610d24abc56f017e021c051885b27a60dec0a6808b19aa24c492c97bc90b7028c4bd80bf817e022c5b280a3011615bc4278c8f02a65ef40438195025214bc04582ad178e652c0a18cab015a04046ed484f86f2323a3f0d17725dd10d60458cd4817f021c04591bd16c9021e427808701161f840a48c8e810f02fc427808b010e1f8421a8c6082931e7c1bc81090ade46b4408885f0292449c43691770fb20e7c27282eb2a61213e04580870fc20c642b78d6118fe213c68147e1810e02fc3f0808b2db231523f0c7e101162166c838c0e8fc3021c04591728fb715348e4467786f62d92265d289062910d682388b9224e22dc8bb885f0ade054c3cf8379289a0cdc19a91ad0fb21f6c0428653045e040c3b2959885a705340a98b76810f028c045856f017e145c82388b71172449c04382d316ca05341bd84cb30f5021e05f80a3208e22e489388b710be145c2c182e5011615bc2598c8f02a61e7c1bc9153289a0cdc455980d010e) (ReplayFast.packedGroup 6 0x608a027c04f00d505e6c59837719a227e485380d702f1013e0ca85770a46021c3ba804f219631d4394923f023652ac5b38cd902f65fdc65c8bc92e66574c638c2b727a51ca62bb90cb08ea19dc66c817b19725ccc0a682b3010e1ca41bd916707424684080886f09ce52ac87a88c7078a1c4ca0194ef064231c2394c0871902350c190872890270c845a04729810e15dc2918728809f021c0ca852318ea351c08d82b3009e2d9c0a6975b1922204c8d08bc902420514c1e8e7e809f021c3ba99cb13c2013c4f0811b0aee48fc39f87530a4639fc6604d47810e15dc2918c5719af0c844484677832a2d9a027c38f0aee013c08d94ab247e1cfc3a98e3b0f5a148c66086b9082e01ccb4790df0ced33060e986d692df25bcb0244d789ae5b725e0cfad2012276e368900692e30c1426f40bd8ef61b443db4087817a021a439c76f2529213e1c9897a8d4b02b42b98873073519de2bb84b90b0e157c04e83551ab20d4205ec0370cee25c44ed86a50a46335c647884f02a661849698c3d28a6065405e484f806e335c647806b0ae602b4427815305665eea4edc67712e21a942bb85230b0e00dc3d090a532120b4c9d29957293e15cc05688112f76429c159806b28a64b6435689db198119de5e089710f661a9401b8cd70ae602b46a387b30d4a00dc5b28677029a4f4cbdd893124b12f064b887a70d4a148c8528ec1071e507483386bd0d662f0485a4d5986020c0c87a4d5786ba33aa4b8c9710c7e1a925d5d4ab0aee148cbc88dd92a1e18424b8c6a5006e2d9466a84910aea335c5c998b900d65e3465b471d8e3a42124b7d177316518fe2bb9250869f1eb41c7932522120d3a25bc4d70c7d12d615d9722817b25bc4b88bab17222e5c2b9949f0b061e7c2188811102e38244558893111e1a5c34a84b5096e313c05e89d6912302b424a857323da21ce4368873224e2242676c575029a0dec8a387970e2643d40809112912322449a1816682d71c4cca2816a99a30ddcbf78ec2998333b45bb46a5806e332435280371df2323a639d449293d276e5b2850d3122276c05c80c324025c3465b4c1b8d4208ec6394803a69e541413846a5806e200c3528c3316c9200e01b8cc91006021c2948c0f320e306a4b6c15f0f5a0e445a5896d2bf1313e2188ac2900700dc66b941d1005021e01b808719811dce08d85290972057c0948e3b05765e4c119868f234e588416a804f1b6e1dcca9448958b76173444a4967a4025b4a32fc1530aea1e64a2e83370cbe1eea401c80300d5216615992fa9007216401b89670d4a15a440186772e3d30961e083c32ccd216601b89670d4a15a442c8cd7109e5c7a42ccc25006e216260dc9eb19a925e61c9961a92cf01ac01b896712f24e9435285692e3d0cc6114833092f300dc4b380871a8a25e495c857b0a52280c352856918aa323c24e82b328ae625c60788c3063e206c5e391ad056e040417484ad236a62fc7cb497b983653624b3c087006e3514612897b0af614a44b384d9077e0e3c5e0961a92cf044c08c838f0af61eb42c584b91782259c119836130322f846f796191d4a16e42e697a5004a5b0c8a24c2580d625e604380371a8a14a44bc86a4978300dc4ed49cd85163f024bdc6a500d6021c01b8d45257214a44bcc03712f633524b3c037181d200e01b8cd68d4b00dc664467d8e86492c2bd91d10f4e19f43e444c38ed6355c3a587370d4a5c3a23fd7072c9900de043803708fe130c4b398d10e861c4c86584a3100625e48a3920292f3200cc6887430e26432c23a857723fa073c2b98b5b16ce2c6c0369119055a4ee4a9d48039006073c2bb91fd1392333c9ad41cfa72a18e4c6887470e6e432c25180750aee47f44e494f90a5a0afcaaa997b039e52aa401d0cb094611d42bb91fd139225e46678b9517322cac056806d055a4ac4be4880302022234cc794aa92f3432c25180750aee47f44e494f90a5a626431c9395271e0afc4bc934d0ed21d1cb6381cf8d5204dc37a82271952073a4e5cb351bc9259e4b38b5f184a1c4c8a38bc1139a272c7b38cc2984b4e3c5e0d8b9178232c415684a325aa581c661496790422e8c4b38cce904362e4662978d196111569a790e92a0a1152261c47f098600dc410806b18ea30941598c4f06f641f2627c9d519b130962bb97830ed60c641f8909b257a56e43f389e123252f1611990f52bce0464b8a482180d631d44ea8b66898711fc2618037010e2d7c03588212d5e0acc83e48218af2161c3d08c2d32ae272c44347f786d24002261c087184912462ba87f688ff00dc23f88210922492c08084c3189e0c645e289e91451313e4ac8a29aa7a0efc9cd44c3a49604043a192b9271e0c649d68b612dfa28a4666449188fe208401b808719a20e5c65e856916be4b2cb578c4f1ab22454248839f02020c7c2618bc09ab34b2c66248e186c208cc4d04821806e11fc043882123b223825e2c37b0921238618c924b02022d84b7e8ccd11c201aa514c14d32565ff2470c2b3229d208665e8c3316bd11fe01b8087104211fc5148c3311c128a64708ccb199e33345e28c5091c32d845af8535199e2d9c4f58b6888ff021c01b8821072e066c23f88e119d228a41cb856903363bfc1b9806b2e3e0accc4b837b18b23b9418f8dda94530fc43b585690a6a2424035971f0566515cc4b849d06ea)) (q (ReplayFast.packedGroup 6 0x21c391856f0fa65e5c4fc890501ae471233bc6a50cee64245b3477fa4ee5be233bc6090efe19dc0438723104122463ac836d201920865ab80ad13f11dfe30486a50e5350742b780ea8cef021c3918021006e19da38cc32524fa5caa352ccd90c12008404380370e462da433bc52f0252065478a8eff18621d62304c677004200dc3044677804202b45af86118a5e04a40ca92511c5615340c48e9f26dd013e0108037009e3a8c6a2852f0c2215e42cf84a3317232c2308c021009e3a8c3088491198518460108037009e3a8c304c8211a891156a07925084871e64456404f810e0c84010804f0ec648e422a8021010e0c840278763247200dcb9b82e5072e1d641218195237a0db438c8cf48487021c190876324722d7a027c0870486013c0108455912e2d7a027c08706420b940108037072e1d64027836d08aa1cac7f64455872e0b94027836d0042021c056845516e219dc4fc8ba088ab008401b82e50eb2021c0ca8efd0e4a64246ae404f810e013c121c0ad3175013e01080371a8a46f4a0e8ba2804318241598455029a356c027802104864ae4623460988aa01ac010804f2572514c42844558042013c95c88971681008604383210a4615dc448808700425cdc121804f00d6514c44b8cd0804315dc291808719ae013c807802108aa01ac02787a11be61c4c29185770b3e11d412181730b0e655c0438397029a0c8401b945325b21d8439483750c1262e465289c50a42527c352919f102a0aac30886f48e531e84afc87eb034e00740d281a90dca1b9c37582212f2209c41ce4455804201aca298f2c8043021c19085230aee2244027900f0042514c0354021809e18fc22a802116b9184646392ba88ab12ac3fa4021809e18fc03a80870642090c95c85770972161c01b839716d21e8496c8df30e26115400e80210b9650b222ac76f0ec21e84a8c86ad0a4615dc2cf84752a0248048c6836b046e199c15d98a9085e10e440186132c765e44b638271020206b410782fd054a214c42a80b9112623d422d84e30efd090e7e880871ffa4114bfb837b0e5215dc0a6804f25721ecc29182b302f631345d880ad092a4f4c32780b9056e090c24f86112f22537a121c04f0f6641147e880871ffa1ca495c93d32fee2ec415b8361132e26543b1814d0d82148c2bb8c4b178a148430a87130e761de447a8455224e090cb635045809e4ae482280871ffa148c2bb8cd6a08b265462c899733413f467fe8087009e4ae47e888130aee148c448500f987a01aa7fec06b245a013a033c067287517265b485c919753f86a3183509fb30d849e94fd1a3e6013a5f9c37717e53efe23e97549f5f17fc34d4f978cee64da7bbd4eb29c51f963a48fe08c1318243f24907920e021a2d7c2e90b5d3ceea4e80869e2f66040434f018a0e3c5a773c47d31b13b8e90c8086912b0f0444a46ab8f5a1aaa76cc02b25d90c1e18396a69d7f176c79d4ea3aebe021a732d265010d2b860b78ae09c4b011c94d4e2191ce021a01bc775006d089689082249bdf064ccac4de3afca5a726e0c53332b933b62e0991899035f9498f4bab8f4251425cfc76d263925be28591dc90ff1dacac045af83e216ba412d4930f9513be1be84ee8cef1dd45cf4671a862021a229d45b1c4a036c6e0416b81225e42027d4f90cee046ca5583c5009e021c0b584530ce2209419280870ec632445e4998124765764478812109ce13cc43f80db01be60f42028cac8ce3021c33b8825009e0c945e4811b032a30441ae867117563302412c4531bc605aa33bc16b08a61ca40278c5688a7013c33b4179ad86437a027c16b032a33b44b78b5702d6013c0bc808719da06542298f39165e0afc08d8577247e0d7411981b904da4f246ec44538aee48fc3898c2b122247ec48588c7010e33b4412877b074a148430982ab055a2cbc5ad95d5163505e60b5808719da0654409816b010e33b40ca81791dc63ff20bcc523009e021c3ba99cb02d61e5c3b1916d06ea15dc1cb87132dd64f346158905121e242c48891771032231c8fd93170ef60e94346861305561bd4be994f329ce1c248d8814b293d05ae6408cd9190206540b584530aee48fc3898b6902f2324a4d8c70911d91aa6821979082d7021c0ca804f0eea672c640857708a648fc08d87130ea61cfca55816b064a2da45e5814d057e0f1438980872792527c6579555102a123c9d4416b810e2da44f4814d02d61aa41ba89b1103e21b447a83a5265a304c155969288a73204043845306423162229c04f010e32040ca85751bde0ab44d880ad11ea31645b48bcb0e4a0534c5c877b293e32ec30984530cd259626f7cc81010e31644b489b110d9378e1bd80870ec65954bfe839f020221bc90d90f492df25bc043416b829a021c2ba839f223e21b443784e709ea449c463816b0ef9376e30795289ba70dcc7f74d4785765a42640c04f2f1a32040ca8cc1a4062d9a640c04f2f1a628c29185771902065491f811b0e2663dcc078cc10012002c1ba80d3283a33442ba89f92efe03846a1c0d71ba533465ab98b9190d3306bc680753146148c2bb8db7301e003cb444c81810e013c86584752f1a148c2bb877507e2320435692950fd61dbc1ba90fd2cbe0404baa8c4c9903021c0278195072e204ca0e836d1fdd1ca61bd80870642665482997f3020221bc27390f5118e) (ReplayFast.packedGroup 6 0x1a04a1243a3a56601aa05dc86b10da21bc4499165118e5dd423084e309e247a2027cec10d5a0aec67b40218b92131401080bb0f660e8c04393d305663c5c1bd97f70faa05cc1cb839517720adc7d84021809e02ec3d985c90746021c2628037004214dc9e983610f4e0dec3b1814d05665fdc0bd877f04661d3c48f8a13056e0284334867b092a193cb2880b90dc21b7430986150d1a38a4152992f1386076c47a911c8e9f008405d83a3010e5fdc01b85370ec605343d993d306c21e9c159837b0af202b424a864f01721d3c9c486692ca21b8430986151c522ef23a7c6c10e261d3c405885b17791dfe3608bbf138a0adc24a84ab2daa65ac652404f81761ecc2e483a3010e131401b802127a61d8c0a682b32fee05ec1bd8579009e31345d88233056e02b424a864f01721dfc33496510dba1b84346861520da312a3bfc36104de2e7413981bb1aa5182625187f482d305a478b44c5874617241bd87d502e602ec027839700d61fd42518851098a0e543bf45c98b921f7c01b80210a6e15bc1598609074602ec3d08821029a02b435e97bb06ea1faa410c2b302e6208466847df81761ecc9e980bb0c1215e43ef96f300d51f7e1d180bb0fea013c3ef806a8c1318242e480bb0f664f4c1cb83a302e60e54b0687f7017518260278c588b9318242e480bb06be468c3a787a7280e21d22e4c0870b920c9405d89750f662f2c9e98609010e0acc01b80210a6e02ec509891f0cd202844e2849511ae32ba2e4c0bb0c120d7c3d387b327a61724a0391a30e9e21d61c780bf0d721faa2e4c3a312ea0acc01b80210a6e05cc2e488d9179621d4402849f195d236615b8fa490eb02ec2bc83a3010e0acc01b80210a6e05343048495015a38ec4f6835f0a361e9c5e58617100a49d465783751bc65c6492a8e428c13013c62c80bb009e26544cb85790f663c1c1c78ec10b7218249e944ef8f663af403543a390ea0e8c277890705663c5c5ab4875810e21d41d18037004214dc48380bb0f664f4c4098f391426247c1598669014227145ad849511af1854b244875817667b443a88d91c7602ec1af87a70a5e0e8c3608037004214dc043851b09de241c5ad89c512b62c6c15984950c2e475459b837516ba41bc6f18e29093e0fac2ad895d11ae11aa4e2c35f0f4e15e403e82b70372284c48f91210182089c33d925503b65c6403a862b11eb5cec456c2d525ed21d646c83a3006e008429b84ef120e021c3b180bb0f66478447a93d3111a21d4509891f0cd20284246487596360acc40243a389de241c4ba83a316ea054c8e78086874725d429784ef120e02ec0108087187a66ec25189c507462db44568b8c874713bc48389750a5e02eccdd84a30042271461e8875074602ec61e802106d25b441b495ba938b021c5b89839239d21d6483804f00422d0c0a9887492eb13140354907912e02ea456c1530f3e4eccb024807a0364e8c7294729a6126594ae444ef89de1ca44038153115a02ec3d085790b0e225ccab88d9004200dc6a2856f02a602ec29799bb08ea225c3d0857900d6256415980ad293e5eec40b837511ca1fac34696f727021b7246cc0bb112e013c5a048ad81761ecc2bc8021009e225c61e978d10ea5bcc9e9487596922d1c6394807817613bc44b8b568eff301405d472989de1dfc649815301760084394856f00d62da415980ad293e5eec40b8375100e666cc4e477f804202ec394856f0a5e30f444b99bb16f62e5425180ad078e2e64a24944c8e53225c5d144ef8176013c3d384ef071e1fac35e80750e520d7cbf28f568e5346f45a0460986c2210cbf2904e89df46f45b444c5817624c41d1d9ed017505a6043876302d213ba05dc609098a124404387630042330c2b780bb192213bc97d816991e2449c06b944c81771824262837b010e05342488021198615bc9e9851b13be27940278c5713c6278401b823306ba0e8c05d97b9123e284c0dc82b701425be4080816910222054c39964b11421a3405c80c311b20a9465c82d50612076c83696832e0663121d1c35d1986053401b82ab055a0acc5e4806b123e284c0dc98590cd25be405881010126393c4808cb92c5632b205dc37b029a021c90b8b27169e0e8c09181250e2e1c9c435886d22ee61ccb259127261e17ec05d89750f3a22ca262c4c516ce0654094852f098a00840438cc30e525ee40a1994b02022ed465647298c1213148de8ee319211c660ed95288d4b0ab45e444c58c121a943cb8575010e1d8c01087191e722d7c28d8723099230ac1e48101121e184c45284c5078a532c78f8b5a8e33241c5af46a58a5e18240108129032a46f42ba8087028604042648c8910ea5812264c51b0e46132233bc2af0e31182633b86a50c121ca4159817300d65e3466046098d4a19dc304856f0efe3244410c0ad1aa91dfe35286770e5220840278c57004200dc608838f0f5a08cc1ae8a13123e06e43bf8350904305340438bc9064a5074cd2806a8e533364352c6770c12208439486a502e615bc075978d19a1208630486770d4a324c3048677010e146c0a68723227604040278021006e20841568c591796304c1ae8a1303725be2410c6090cee021c391804f18b2208403587191796460c6094821829a021c28d8723227604042b780a3293e21b440a83a511420c9478f84c5179632bc1e2985a8d4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ca17dca31146a22ca053c37b0922021c0108a43148a31dcbf984e7014d0b5e34088e10b910b3e0d4948881eb021c3e980f482fb244c2ba912710aa45940b687b7014219a4b9181ad219e0bec26c82cd0a9a46c2051c0a302fa009c010839703360084bf68c0a82fb05f401080bf18a2322c1bb814d010e668c829417d82fa009c01083970336028c010808710de2744605835f071e5f94a038ec1223a5d24777417d8146008405f8ccd071e31444e889cf1d46586c65e40bf8042009c5b040a3810e0084013839703365e6c5b04027814613141ce8027010e15a4990876302fa02fc95c8e211176231c45c90870ad2021c28f89b9136e322460083690372132c16b8713059e60a216bc1b9056e0da428f87792906184c08082212c4e60a40ed82d72b425cea0bec39d1c42021c01388bb118e22e489385692642147c3b1812900420e5c62389b9136e0c84732923928060dd44f987130a5215ec0be439d9c42021c01388b922ca15a49908021072e32443cb943d0db227ca05fc85b010e009c2b493211771009e8ad80cb0d1e01d41c6815f073a38ec013835f320e1e9c1a88c8104fa0a3cb7a8772804f0e7471088b922ca15a404380270ee638ec3478075071a057c0948c11017e1e5ca1e91a7181214a48c8477390b62eb2013c39d1c760b943478075071a057c71088b722ee021c2b493210ec604a41ae8d57046602fc3ca91a70fae009c0e1885b1f163d1cabc95aa873b021c3b98e211176231c28f838d02be1e9c5a59907010e1d8c5f783212472500c1ce8c088ee7388445d88c711722234043851f0ee61a3c03a915b010e1d8c62b89e119720c8491c940319861c4c2948cab331e13723b9ce2111724594043984d308e1b6629489ea8b930d843409064898b028c01085c920f2021c3fc87732e92302c64582b70372054c3cf96051e2e245c15988610db201ac19b8ccb045213123b9c5c900421dca3fcc021010e5fe43b9cee31915172604380210b921dcc605835d1fde5d241cc92288ee70e340108c0b06ba40022e4d15b01721a3c04380212ff2302c6288cb3320e332c2ba8797175e4884271890511265c6a1cec7130b9102be0af91a68147028c0574151893a47fa05dc06900f25d4407640a381760e7405192b300d61e845018e21118647ec043983f056647fc4b48ef90042311c6008bb906d20adc2568fa8814702ec1ce81510726280c77c8e211186202445c9127010e15a40108397190e3244243877313e61c8c0514773825221dc03480ad338105461c983f102a2021c28f8c57113e311a0a8ce21118647ec45d88c7010e147c19091ed00d61ab43f7876123d205421cec0bb1df2324a0becb550ff246d205dc129006e0e5c0af868f22b60e3403a80cb02fa1eb45a580bb320e4acc1ce87731a8a21c471d835f258a4c1474348719c4222e4843808724d62fba3b9c38d02be1eb45a5868f00ea25e205dcc1f017645f49ab40bb983e4d5c1cb8c1f0ede057c1a782df20820e343d68b4b22b603143478129183e13fc05c80751c42230c404849322460aac15980bb00d505f680c817c8b931a3c03a915b0a5215ec65591b482fb0e340be85c903565e4c4c945c982fa1724609817d1c4222e48b280870ad20d74675879519b250f4662464faf260b5411982bb2a5219fc60345c982be04a434780751c76469c8ad80b9071a388446188090b1a00dc2949191015a41445db82ad24921dcc5f5417d874627a40be43a399b23164a638cc482fb456c05c868f00ea388445c9165116e224c04381290b1a00dc25c8529195621c4b6485131976336462c83df090e5dd422d40af815e21bc1d18393140605f495980750252008404385c91816273c659864f00d60da415b81b9056612247d484af0a6601f4c1e919128020444a1d417d80420e8c501808711ae054c6598ccb0b0215d40568431293e27e40be88170e2632f444788edb31e6622327d74924822f0a2e4c86d224e10f446b43a3810e0084bfc85c923da0e8c0438021072e0db432745c9810e008401b85c92566235c0a988ed0042280c03a89cf12f123b66a294bb18a1235e0108c8a8b930084665886d22ca021c01085750b92488c62845c98aea008404385c918b9193ebfc8fee817723b402740af8042193c05d8021010e5fe41d291ed055621bc035838d02be1eb45a580870042456c062868f00ea04a41cb86ad24f6235cc3a834f0ede586482088ed17f230441b980af0e4a0d4414782412a4218bc0568221217a3922476c00d0d5a61d43b784ff1d8208ccb489683016209c4106814491b300343b788ed0a9202c43338271037a5482327c64f10df008466640bb81760084666864fa2fa302a05dc86f118e456c3478021010e00dc05d864f18160e340af87ad16965fe4347807522b60e5cc838c1f069e13fc3b0876f12f639a4820828b053a23640de82210c2618d49e785eb0f02137469e48d994923e92327c021187e357cc838c751ac502ee04380212ff202e41c680bb24f621b40108c510c9e332a46bc38d009e302a05dc86f118e21b48b28c3f18f23534c8382bb1ac61c9405d87b728961dea43ad3b5011a50e410f485b855a3cea410c2c501811f7e0dc82208eff388446191fb010e3cec4b48bb08e9f15d4911464f8aea021c2e4c725014514de34995fc898b0da4a44446186c2) (q (ReplayFast.packedGroup 6 0xdd41c38b6916822d9c01b8b5682ef1d7c5a08b6716ca2d5c3a7890f114a49acafd816e82a31cbc3958d6481eb02f4043819501ea009c092848302a20dd40c5854d213505460108c490042320c01b8c98824b008465040f5804218fcc988890817b02f405fc2b907020d640cc83b4817b46f4043c02116b1013e29490252e2d00dea198ded09ca1f84482402f8e4a15d49034027994600860178ef9006e30040138021072e066c01b804f005e388445d88831172421c45b90a7010e02fc0a685a1017a0adc64892b906d227ccbf4837502ee048427984f5329605f4642806b09325ce416440bd810e009c0108397033602fc2d0802f1c4202f401b804f118647ec5dc89b71372324494f83690f420dd45d5815100d502fe013803716ad02f601780bf01ea4b1c05e8c1281eb02f401b8c00817b02fc05e837b006e009c0108397072a066c78240bd817a0adc02781b9005e388445b80bf006e22e48b2912710be009c1cb8c9306ee197c1ca87f719b102fe0438037005e15a401380bf26422d5a05fc02716d102f601780bd017e02f40178037010e03d41928909179d03d60438027005e388446191fb006e02f428f90a92b164a7c5dc40bd806e00bc2b48027010e03d419280bc81eb2cac9908b1c817b009c01b802f1c42230c8fd958b073d00de0108027072e0d7c01b8c1f033603d201bc021004e013c1ce8375006e02f4cce835e817b0e5c1ae834e806f0494017803700d60e741ba837b010e15a405e8c1f20ce1d8434686bd259a250c5df42d78e261c8c91f8d44817b02f45e54037806e049416b9657005e388446191fb010e009c79c83a485af009c59d4037824a0e74027802f1c4222ec46380870ad2009c010803706ea0d7479c8e3b0a3e0b5c3d68c1f20ce13fc28687610d7a1e0403a86130c92378c256842a85af3ce40358b1b2eae2da2092c2d7073a021c1af837b18264a4417d802f1c420d7c46191fb010e009c010812507490e760178e21118647ec45c9127116e429c2b483a106be0534bd0435f85ae009c59742fb864a2eb216bc04f06ba009c0108397241502fe0a68e21116e0dec043964b1172449c2b480bf02d905f6027802f1c4222ec46388b9224e021c28f802700420e5c0dc82c51b3a0da4a4480a12ad60404c1487130ef2184c110828d25c503d6017939f020219c205ec2af1e75029ea7a89d8809f00bc02780a7017a03d44848c4681eb00bc71088c323f6021c0138021072e3994751975906ea562c4f989b71372586a05ec02f1c4222dc02788b922ca449c42f8027017a311c87580f518ad02f6027802f1c42029c46191fb1176231c45c9165010e147c01383211cca25a41ba958b2eb60fc48f480bd0ec24d2c035404f805e388445c9127116e021c2b4817d029a05b4027837b2c9602fe06b8782809f013c0138021017e0b5c17d8c5917de0e3c1cb8361069f0adc97142fb805e01ac04385690642625a16bc0bf005e05f433881011c42013c45d88c7010e147c94882bf13da27a462c83211cca3a8c1ba96af0a52136c9b387130e764cb4a6692ff01720aa40ed8cfc817f05f4043802700420e5c16b802f1c4205f405f806b006e22e48938569029a05b405086710202013c46191fb1176231c8b2808706423994751896906ea35141558529017a27944f08cd9182225ec2dc81bd2e4653cc2f884dc817b1c9405e40bf82fa021c0138021072e02fc16bd66f18ad02fe02782bf005e05f433881011c4222e489385691176231c043851f006e0e5c1908e6506ea0b5c60f86ad09fe1d8440e877d23d21c4cc238b55069e586405f8c1085af021c0138021072e59bc66c417d805e388446191fb1176231c45c9087224e021c2b4851f004e204c1cf837502fa500c5a0871324d62ebc5af8b670a522d54834417d810e00bc71088c323f6009c409839f06ea22e4843803702fa0b5c5b48b4112b62564935961b1a890b5e0be802725222da20bec02f1c42230c8fd8087004e204c1d282ab073e0dd402788bb118e22e489385690a3e008401b839716d20fc460f84ff0ec21dbc3c0877d0c261c4c7cb8b55069e2d2c16f9041004613740be906712f61af41e785f9164a34ec2538eb305f23d3a0bec0230ede1d8476083f10d5a02fc1b98be10482174c2f886f708ea2cb46798c10817f1ab4011801b0ede3b041f882332d062362027c04f005e388446191fb1176231c45c9087010e147c013877f017e0dec1cc8b1b1682500c082926b2fb61c4c597806b16be11845b3404f805e029c3bf80bf0732013c0be806b2cae0d847f7417d8efe0aac9488c591d463314609857b05ad013e0178e210efe22ec46380870a3e013c03582af17922f2c5d88c1f02d31d848f4404f805e0e5c3bf80bf0732374c0178e21014e1dfc05f839906ea19c408082ab029a22e40438397009e0e8c62c8cd90a521c940be4125872e066c2d086a4817f388446191fb010e39941cf83251761029e0438397004e204c010819b1ded028e39e88ac805f00bc05180bf014e12440108ccb19164ae40b4856f1979029e0138021072e066c01780a3017e12449408cca805f021c01097f9014602fc053837b029a021c3b1802122da0e7cb2a97fd24ae14e43ce879b10d621b42738123024a040438984eb2c96449ca5185fb02da175c017808309b60bec75189ab134e) (ReplayFast.packedGroup 6 0x383c489825b1e8e3e2c804832d12852566420882b126628fa489d0091c9609d422480d5200639dc9bb90cf0aee580c143834b2d9a25c2118cf8b2012192419689591d3e096c73b8f47011208c4420882b1182518443d94ed082e10841409003200e244c7ba48c1826e3fbc75682f3118125668048e4b04ea112480193772aa6432a498c9291f16402415b8649065a24c4725825b16423d1c707894380562324420882b14b224ce0fe8fee926340240508275216e27da494c2330c91247e14b8e76922707a40d94909811a39da483c42d1c1d23d68058f750c9a3d72470c3f709511dfe22284430efd236606f80db200a383c03e84b091af0e4c3568e5a915b1294448c6a9200919263248ac1032a3bfa438d82d15d5216e55c9613156d1e76295986c88ab04a422a46498c921e74530885b158121be97d8afe90b7216c55c8ab72f1a2af42748ac715221e846f2485b97c6216c5ac46a981ca037c07386a890c7299c1e38a6a90b70e54ace900090a306cc7a347f9878e2bd2324c8510c921fe44b58677b0162b2c1be8aea8c9321443248db50f422b048d1857932ae67b433b95c5110e1d0cc5f8929034a52f4c6a46778f4236d42bc995723461f3c2f7886310b619da431c97b035606a4431893290b701ac42d892d1cf1216e14486bd053e3eb473b82b310ab030c56f4677a3461c4c3d98a6514e229bc33b82b314b631c47d648518c92207667c8ac08c9319243cecac103323bfa324c649103a29b45328a6f14e6298c3f0867320121e7453882b3092a3eb48f58617056e296a40ec6490ff3299453a8a6306f225aa324cac100d62b1c324867320121e743fc87e090272b9c3918ae08ff31fe4800980915711fe633990092d662ae41598fad056e0a1c13d828905025aac8828e771f16402c7ba8f47200e194c2fd81e921b51926324980b12d51fde258900487570ac41d547e18d121a9480447d7a14212ac802479d8ed614b4a9c478395d22b945708add0ce60f1c3bfd0092e8a400a324ca6515d22b94565864915d51dce2b898668e9f19cc5c446d98e9e1b6467f8d328e9f2e145d3837916e91b661bd837d19c11aa673b8fa11c951a9654d867327a519c6bb08b0a8cbf0c3418584de8c93582caec89048c7f303cb3d8b2e8baf0084a2e89f909e6204439195d9170d13ce0108d232f962e0226dc52f0795131666f8ce30e463392253c0211a7227e467343cb82522fea1dac4d3218d0e8e0f68f24831700845dd4179b172344a05fc3c71a1502f629a91c30e863a449ae8f34806f5c5c0c7402facc20e8a013c027181605e401780bd004e00dc66683b5017e3fbc9ae8fdd18a20bac80687431916062c0b740bf817e33321dac037004e02f40bc8ccd06ce02fa1afc2352ab60a9a05fcccb2d7e314405f8c8a82f302f4013817906b23664674417986b25062017c027181602f4017816f004e00dcc028cc8805f02f4013803702f231440178367199251c4b5f8ccd1fde0c8c6458bc32bb2665c47882c310220ba41da80d702cd00be66496bf199a31440178cca82f302f401b802702f1026604c83ca82f30d7c3d38359070208cc86e81790b9a2f821dac3ab1db90d7e6668359029a33246288381046653b41a5835f0202332c2ba879722b90d7e294835e82f31e9c2bd852906b205e21afc9b12369062e0a6835e817b009c05e40bf9bce5764ccb890505e230aa013c037017e33e43d9802727a5054625c86a8804f009c0108151189244f429685790b0e0534010818b13aa320c64c835fabb225da0c5c0210f4e0d843e68743137a270464c810906bd05460108c49333e009c0a883b5031635121dac14d004252ec64f4151829a00840a898611905062e30484f282a312e429785790b0e008449887a706c201ac17d8151192a13cc0568495093e062a17dc021193d0546297857905f63fbc093813109b63a9470240bf806e0ed40a88199098a5e9c0cc80bf094e315c4288c47267a6102262c199006e57ecbd381990eb205bc0a684c518ae52ec66a44c5829a131462a945f0ec6452477e8359188d054662c8037076a05440cc97a7094f57ec65a8811214e066477b8eff02de05341ac935d1dda0bac17390751d96139c12c826502ea02e4c754151806e0ed40cc8037029a57ec0b7875902120544a5d8efd1aca31141ac894d1a050ed625383b489af62e468c44a78042129c26b81491941129e253802689e70084272d8b9192d135ea138021194205340108c953172672464b94531931129e01084a6898b1cbc606929c894f327c0a6802119421c94248cc2b121e2064a4f44838d1a351a23dd0951fc11186050969a879f0ac403543b5804231221cec02119310d3e23d9196806f00dc1a7839d076a2d820bcc233070252e48378d6b17c216e4386873b236a66f408c817922890ed60c98c0b06ce0ae41c383ae87470e1cbbb439d806e0d3c05e435f8f4e0d8442187cd1b623ab4341867b0262471c951912a869f33e444b808685f712e42c383f70c2a135c803418b8d52391a0bec021190505de0108c9c806f00dc605803702b7008460180f583325e9a01bc037017a03d45b091392586529c4e380d10196273c01e80752a6503d605e8b61258615340ad89cf1bde05bc6668ccb18a215d408484c9199102f60108c9a806f02f407a82b9033205dc8b783b702de))) (q (ReplayFast.packedGroup 6 0x19444b8900712120fdc20b90030fee06cc805882f116a1a62484c971200e00ec84b8f8b09621bac80585fb121258d403f8e7700b2436c7ba49098076425c7c58211058a3dd405990db121125c6379951491eb078401d97471f1623d480382051fdd23d6328842112ea12c4254963500b21b0437384571cee3dd480590ed33723eba3c1c58f03aa177e249900483ab3eb401d90092aa6400c2ef97471f161e0c1fb842112e2401c73b86d121da075442090b11eea234c4239577056a402c14d91f08f07402425884a908ae1e0c73b976d0d82086c4ba86e700b223d24bac03b2b4d25c680490070baa3eb43688045011a02cc1278f8b0ca225ac7ba829d20161bd4abb85fb095a233c22b97ac92d717f431088b5107525a6a8484b092bb0a3c7ba4671afd63dd406d867092673d1c4998e0e8d331b0caba461da1da39da142c285201506867c581a1010a159406b8e77115a402c36586530bf655ec34c884111a621e434595770c3a0f343b282050e2e51d24adcfad1c96039480249438be60974ae649319d7e07ec41788b501ae24a6abb8e77201622b637294c49087210c0f485fe9087194cab081b28fef3c6c1428e771eea07a42d68827036513de9078e7687f30384707410d852e402a079c083000e163c07990071db2209c85880d51cee3c6c13e900b2af63e2a079c6f1000e163c2f395c71f1603542568e7708ca24c202ac19f077614741fc83c709ee0154079810c80a73d1c0d98ebf00a51f5e7258fad000e163c07287f68f0700fc02b9507043601fa354c601043630ba144c2891c9519c61478e76898f1b0470780070b1e038c80286f30dd6402c263864988ae12a2263c64d200e17ec7078449200642dc7a395af147e5eb44134083810a020c26344678b1e12c43f0405383c6401c6c68f74801317c49a840079582119c05a8e4b001201a40038fad0d52035c8028eff00a6129425181371cfe2a54549808b152d119e00480071f5a1924354900508ce129425186711c963a7c01d8e77016257bc11c8eff2e2a04dc8018dd910c6030c57b83c715d919c60038fad0d52401423384a50012192405080d71cee015c1198f8b04e609b404286e5007e402c03f957b03c208344208f75106a4362233c0071f5a1aa480280090c920cb433884170842400c80384671c963a7c01d8e770162020411c8f8b04562104415883510ba3dd43c182691e8e07ec0d94783a00e3eb41378bc1041a3fbc1028a8688cf00240038fad0d52401433884172006108480385d9093e01d41fb8649065a36c46da80a101ae5b0477f8e770b36015c1198f8b04e609b4042822b0be600fc42090df1fde234c86482052aee1e9c233900a8ce3001c7d686a9200a00243248db11b6a19c4725803b016208e477f97150b3604dc0cc9003208637643d3878305662bc41e38b008ce31f5c22b80071f5a1aa480280090c92028406b8e7700ae4bd480582331f1609b4042957b007e211403f88690436401c36590588013001c7d68e0f001202d4221c0e11c95002670780071f5a110c7258671115a383c2218e4b0ce20fdc0038fad0c9236c46da86a901b6401477f8e77093e166c046950f0162400c1198009008601140698ead1e8e09bc0af990703f2431c34280390bde58e2338c0071f5a19c43bfc0db1ced19c633880071f5a22442518649011a02c400491bd01a519c60038fad1122192419680db1cee0234a8792f50162400c80580451e8e07e40d98827216208ccad58f8a8887383c003828981c23eb2003c00705122a6405a8e4b0ce21dfc8fe84a50aee4014421900920c2110c8014843816a03c472544c7898e39da3bfc2891532001c3bf86f3200e0afc1608a9318062eb410b861b15391dfe05a8e4b21961dfc80246719c1e0a2405a8e4b000e19c480486f10fc3038c80246719c1e0a2405a8e4b000e038c80286f3057e112480190ad16990a2615d800681e311142249005082e400a003c007160e2a6424a9005096203c45428289082e108480190070ce209744898f468ce32c1c54286171612402433884490d861f2c3a28e4b20165b9c14295731e8d0a265428b07092a4014707828904c609747258f4701aa079c73b85ff85063dd2144ce0f150a19248048671108615ec14485ff1c96096c4998f468bff40240508449302609d2144c245049256bc118ce4b036f10544fb40f1800e0adc54c4007800e014ecf687e0800f192419682310496098c12e8f8b1c963d1c0d0808500620a2470785ff0a9615342bc857729da0d4cb52906105020a1c8018f751cee0eec2f2822b00a62104003882b01e206dc17282de8bff0a2470785ff0a5608c41318e4b04ba3d1c1258f8b010a1924196859f082e10841159003200e21042f2882b2aae244e0ff8fee851308c412e8f4704c6392c1258f8b0c92244ca768289050224a2489c5ff0a5608c41318e4b04ba3d1c1258f8b010a1924196859f045621044158ed901aa401c73b84150506400c7ba81e7036517fe11882631c9609747a3803104963e2c04282b70c920cb42ff89131c1e038c06a90051cee4bd4498c2831253402c95a8f748bff1f5c12e8f4704963e2c2a4857929da5acc1408f7505120a1c805846f1cee194c2ff8ff321b607a48034913aabe04dc7f78ead1cfe0bccba2822b2006551c42042318c920adc49489310462) (q (ReplayFast.packedGroup 6 0x5734acb85f70f151aa63b599db27050926094819083af075c12480b484b72f640108a8683af075c8048f8b04b60ae405a425b9eea001c05082ab0596096c7a3992700422f645eb8569093a26cc83d85ad006a209c52c41d783ae0b1e12d80b483af1a7416381d68d3b0aec003869b8042300a34cc5ed11dd19c6328883a8cab17f42ed861f29a6555a329c4b92465177e2f685de8c9b0a544bd46498a46254a250d3f7094201d48e3461d8bfa187a2fdc0dd1cd517ce09e81350a25177e35e807503520a54a0544578bbe115a2f1d2f30321177e07380e11c8d09a61348e0d01be373a2ecc1a3151513de069805d21a9131e28285550fcd11560ca845488f34ddc20a90ca88af37140728e1287b301fc29a805a80bb017406943cda18a5faa1ddc3f709550bb61fb83d884d3039c06d8e748497194486d41e79b1a383a0ebd9271759072e06a8e4a836f0a0c73b895921f506860f390ee833b037c73b40f3a76a39da05bc2973365022602b807e80ab108427b405383d63fba019c059042a25d2018c0e72009001e0db80f30066250c01890050926001a018cf47006203cc003858f006606dc37884b1082e400c2088971200e12b423a84051c96020c15586691536014c34686dd140e23a2029c6892016014c239970d0a92156405b868680a709f44218f8a806303cc003858f006606dc37884b1082e400c1dd8971200e176c256845707ee11d42028e4b00620674041824b1f161fdc80585fb0ca6210c73b90fb1082211441588790d1621a4b0883cd0d3a1c7ca0b879b0eca23dc45b82ed0e0500ce7d688910112401c0798053007e06dc2f98fad2aa6400c2ec805507ee00cc4c981cb2016078410686cb0bf618847ba88cf21a24362019c05507ee03cc0299553200606dc1de8e4b0066022480385d9077611d47d680070b1e09440d04055800e163c25480f300a600fc0db85f303ae072c1068f75077a392caa990030112401c7d68db11b5e36cc6da80d71dfe39dc231813d026e04d475685130ec200cc5499527014a015445b41d7800e163c25881b700a60ef472582511f1602140449007000e163c36086e5201655ec42288690c924162044c05301e606dcacb826912b606dc07980070b1e2652029cfad11223d1c7d680f3036e001c2c780891c96014c1fb8421200e176c49840539e8e001c07981b70112392c7d6858f2ce2400c02987d710521b0437686e51092401c80580d703f639dc4d38f8b052647c415a40f3836e383c0eb84051c961f840db81d701e617cc12e86f12d561a1c32c847926ee47bc8f3447983ae06dc37880f30be60974003858f08f25aac6c584c70a664d82263c7b30432489c0e491f9039642b41fb82e50eea1d140249003201a178c75640f39c1e03cc80284c701c6392a263c1d7080a06da079ce0f1e8e075c0db840501e6392a23cc1d7036e1bc4003858f0961101613180b483af383c7d6844303ae06dc1dec26901690a2623c8a8083af383c7d684431f5a383c0db800703ae0fdc4488f471f5a163c456900712523b620ebcfad036e001c4488e0f0b1e22b44ae9006836f06dc80281d71c96111480441b783ae392c80481b705123d1caa989f68513001c14481b703ae392c80480f10b1e25c4803847509621b04375900b122617ec326819d0baa01a47a694d50892209c417851d20061fec45a82d100824b8446d861f117640344418715080a0ef42d94467882a42da0dbc1d71c96383c0db80d51ced06de7078289036e401c23381f50bfd119e23383f7201206dc80385d50512001c2c78f1b20161a6446788c50bf61b0c32684c7095a115c34d44c78512131c15f8bac898f0aec14444678512075c7259009000e163c26384b0836f383c14481d71c96402400386f3036e119a27bc6e70d510a267d688910512383c0eb8e4b20123eb4003858f01ae11240788e77200612c42548f952a0d0a2614481d783ae4024003858f016a096c7a3800509ee177a220c441200513de4bb8908800b02d412d8f4704923e2c2c78e0f092640144998a3f104e42c430e80b504b63d1c51f8827216243441248f8b1e36402c00285fe83af075c01d8fad2012001c2c780b501620244137878311ea22420ebcfad1c1e075c0228451816202343bf41d79c1e40247d68f4703f228fc41788b5000e163c05a826f012202c40239003088240140eb900b08a2401c36898d32092036c27b4451a06e1dfa0ebce0f03f228fc41390d10ce100062ed85fd2092233c46890d11052075c000903e816755ec001903e81133d1c7d6803b0cd202842c78475132a401c0fd80892d3e02cc7c58081134e402c372935909621a246f583f708a102262c78995200e07ec23a86690142095c7c589a720161b94a6284b11cee0fdc20b808908a3400ca3e8039104e158ca0b90b1117208bc446865508a1269e4ca90070bb607ec4d383f7082e55dc80188d1105251f24d3c995200e1b2c0fd84a92ce2115c80190592ee251f24cac6ed2a29264e37293589253176c0fc882f116a036c494495d9e8e176c7078fad03f212c4372900b0012400cc69957711a220a40d948ad9e8e3eb471290030bca163c37684b107ee11d40fc86690142556401c88270ac6505c86890b11172036c4468e7708a222b4219900b2af65fac4ae8f8a92ef25c44899006921300ec84b8f8b0bc2) (ReplayFast.packedGroup 6 0xf32016cfad03da0144016406f833e383c7d694c5006100b625883f7082a400c016806e833f39dc0cf8fac83f34e54288937883cf19fc33c81a72846259a05ad04f0169075e35e8075035219320ead663231d06de29387370f1104b609698dc833b1ce4c5741778c7218dc03f410d83d607bc7f540f188ae37d471980e31f5102de90080b681671cd441240338bde63c2002c6831cf10006000800505224024000800504f23eb480586c700d609e47d686f5051e36340784005a0120004002803301663eb436986d10d8e4014803900b00aa0a74078c77f1c1d02ce01980052012000414286c10d861b1480390050c0e39841189226806700140038021201200040198fad04de1b1c0ce8c028067000401990090426401c00286c3050900ce01980f300020a140198f8b20123d1c078800080673e2c8048f47000a001c0108001180609d414286c30d8a401c8028033036e383a002c001000a0434059820b041a06ca059c10d03c200148048f8b000e00840008f470bc205dc7d680b3033b067480540b3856a212c423882b216202ca0cec29b076105de00382c32335043603581771f5a04340028f8b000e0084804800103aa09cc0ce82730dea1be401981b38762383c14c81b31ced075680490ad2006112405a8e4a82ef4024002810d058203cc15c8fef215a400c0bb90070412383cae686eb0bee455c62041779cc21124725410d80023d1c0868fad04de2eb40fc81fb02ed04367c58f47000a00041429009000203c4079c2b9175903c67f781fd05020a0c70783b31cee04dc87d8ead10820bccacd4005800203c4002820b041e083470781b31cee0a7400380210dea3272002c0f12012001c0108001180609d41378211058a001469440f19f16001c0109009000203c40798fad180609cc086819d853a39dc87690b1108e0ad406d80df1c1e23d4802410d81e203cc0038021180609cc7f7800700423eb4000810d17b20814101817783ce401a086c0451f5a000437a86f90066114470740f38d3a05dc00340f1800e00847c58f47180609bc00380212012300c0008283057639dc5ec8fef21da07f44208eff1c1e20ac460408984d202246fa4001800203c408680f3033a3eb472580d703a906760ce8f63044106760488fad20120674363900b052e39dc7d680db2986383a0cecfad033a0756cdb8e7681e704347d680070042402400081e11f1619440798e4b2aa264cc8588f4701c2211c70782b50436276a079c10d1f5a001c0108f75201200040f080f3200e1b440ea87f71c1e3a7c73b40f3821a03cc1378f751f5a03c40038021201200040f0821b1c1e0ec40d9861f1cee0a7c80540f3821a3eb400380211eea402400081e103ae401c36881d50fee03cc70741d7821a3eb47ba90090002075c36990051c4a400c12788751ced093e7c581e1036616b47078827043621420ebc0070042078415a819d109639dc41593b5011a383c51f94391e8d043607882bd000103c67ba90090002078408690070bfa03c47d686d1000e0084ac341d5a0123eb43688007004210b20e8c007004251aa0d9c0db1f5904360038021000203c47d6810d1c96300c13b821b07f104360788fad2012000408686c10d8e1b4c80590050366086c3388e0e83673eb400380210002300c137829711b239da086cf75021a086c70780511f5a001c01081e103a20ad2086d0091eea3eb40ce8e77000e00840f08c0304de3e8400380210c3e04320cec1e1033a3d1c10d819f81b6383a0cec0070042178415a884b105655640d98e0f1f2a400a078c007004251ac00040b7ac8a1f9a044c5fb1f51014e1fb84b08003075c8048f751f5a02dc0299007033e000401f819d1c96035c73b80f1011106767d6900703de2eb405b90090da2067c00085d503aa093c8028f8b033a19441fb896a80033eb40f790090da2001c0108f47175a09dc00082b507ee212cb1a883510ba39da0cfcfad03de001c01085fd1c1e110422181ef175a014480486d1130217542fe819f008a093c2d78f8b0f964034328883b17d22334b514441a0123eb436887e080a7075c7ba80b71f5a40243c18e0f00a601ac36986c7200a015480540538f06383c8048fad00a62eb413b8441200a10845904441833a10742204783816e001c7d6900901ce401401080530c3e402c338c0db298a39da30fc6c7079902de7d690090d8202dc3ba8671200e1bf437a85fd0baa07bcb97861f1cee233c86890b1120e210c14b81d51f1666d472546719f5a001c010863700a62eb43388e0f0fae1b9c802878304e6037c48f4783a00a3eb40ced635033919c6029879a816f1b047d68783200e1bf437a81ef0ce2210c0ea8e4b175a02dc13948439f5a07bc0038021175a09bc14b8e770fef431442e46718d821e0c80385fd1f5a07bc3f08e0f08863eb480381ef201217542fe86fd0d821fdc1fb86211ec622d43388f8a8fef3eb406d89691ced16becaf884d1d5a3fbc7ee8e050b5e5f7a3f0ce0f201217547d68f471db22eb4417827701b622d473b86212a1e634a3c1cfad000e00843c1879b1c1e1f5c3739005201218047ed84408faf3eb45d686c1000e008437c900b084263bc73b80892c6a00fc13b479b8d820f3480586e700611e0e0298fac8e0700fcb4c442da18a10b21ecc7850f0e450c1ec41d783ae392c05680068dd7)))) (q (q (ReplayFast.packedGroup 6 0x142105c13731ed043e95c852f25a615e43b1858f004e2a942cc9347159648ec47884e710aa23ccb99860915ba18545724051805206c4028810e84072d14c5d879a821f14bc96985790ec6163c0138ae1154a16643958c0306c22b2c47895d910aa2274b9994dd15b9014601481b1304900a60d88051219653e401487630b1e009c5748aa50b321e5c2b88725223224144499177262e043c56e852127be0f2456f861509462b92087c4a5093e2142014c05129f2432c2bb84c1036214bc32f8d59023652ac6db96c505ca065485983952b3e38447578f491fbe3fc40fe8029035e203408740518362082c1018051015a328430885d709222daa028cacb15d22b842b5879f10264464028890514ca45dcb3d420b83620a12101d0b30363008456483cb29f2432c23a8577004214bc0d892b904062114421837b041618241fc82b310b210141d08acd06425dba105c37b0ec6008427983212e6e0e7cc3b8ace84071ecc86584a5093e3f6426441b1879653e40ca80210a5e06c4101836d023639fc0a2820b024222b49548ad8840706c4a7c819521960084041864d0ae2098cb92837b122e246cb14847f23ee2a9c10193df1225098e0108a6714be148413141b18ec653e40ca85772196129424f884d0ae221241b686d9036248fa424c84d0042212446d837b04060accca648db804220dc537484d804223a4456484980420d7448f88490fff20cc53743cb83ea00841e587b3108a1ffc5689737292a2aaa3ffc8970f6600843ff860907f20acccc08a6311b6525455147ff8a5e4b4c3d9876300424f4c1b4884311b613ce551935515510f2e1e5802109e61ffc55f8021109a2bcc4568ad9091e664a3ffc3cb00424a1c22a829f06ea2afc03480b90042585c579808b01a22312279c3cb237a1ffc0108b0315de13cc2b8852106ba098c55547ff810601bcb0b43cb80422b241e58579187a5ccc42284c9912e0fe415988f50ffd0f2e01084c9157e15ac1e58083109b15ac01087232c3e587453143cbb23a4a1c22a829f08ea12941ba80b900d221341e544c98042132458191bd09e61e6c1ae837b2cbe2aaa264c56b12620f2c1598495237a1324975849f139a4eba264c021125223bc4b288ac8797008429788c10e461324b0e8101079629ba498c021094a6474498835d0eb2577c494847d205e1c8c3958ab292630084608979914b924a601088c52f3229a248fc35d27a5244e2518aa8908b1ecc7ec442d8cee01ac42282b3085a46720bdc17b15912426c2f9503323d080e5898b1104062aba483c35d152123fe1b499ec91eb05ec422484986f62a6c159994d109123be1bd961711d32bf40bd88c091b70c841bd88ff241123660cf8ae6919b2c540108d34918b2bf40108d1a918334c40108b10915b2e240108a72914b1dac29687909123562cacf48799c9a404c0728fb090eb0d8c9e94871a7a60d8c013486f8f6621a61b393d290bb00842c79825004d21464388ae48db31f541bd83790db22dbc4b28b78909b0acca1083a089e7008454b42698e5e09a488c43f980420fe41b48a9a80a3014448788a52f0a040426d4491829a12443ba87b30e4613cc262484982f62bf2422c2b31071210e010819514c629d4b9b8a5e907300844378ace880b00842028ab4906f008441b91bd14e920de8de883380422594534447f892a11fa412c2b308ae0e82411c2b300422bfc24a847f06f63b0a3ffc02114ea298c4118a688fef067c64f435f886a0d7c01247e18aee5e0a3ebc021156d1e6e5c0802114d51e0e5be802114cd1dfe290923085af1dd416b46ff8f3e607a375c0e11c851a768b280508ce30df455b412fa99204ba326c35d03a117fe0108aba8bf7008455045af8e261c8c91f8abe8b5b0084c00445185665c748b28021092a593cb2684510dfd12260108489156e0084bd58a608913008455b8a2310d901be010806e88ff4594228847e8887008448891fb0886298223fc0210882593455a872f1609115e010980288a319cc8b2847f111a45948a6444386f60e82220c6730ee510b6244985e880b008442c8aa287f300845898b0f155e5cdc56a43cd89124612193c8e30dc10b2e8598ce2853f065479942858b1e009c55c42798ad630ea134cc4329b9098e3cb87632cba47a2127d1bd06d908c60108abe84230084530420b8042562c5308ab72c2e4aa455f812110ed080e1bd965e83eb008456441d180422a420e5c0df01ca36fa0e4c0e31c3106ce78f8adc833f0084562408380422b1a037c37b14c101462b6943c806300849e98a9d0b422972016c02114f10006003802d00620b2c037900b005a0004028827d1f16383c131825d1c963d1c95a85fe80df00b414580519c1e01bc0164031805a001c0e8402d800e383c7d680db01ce39dc8028eff033603442564007805a001c141819f005b06cc003c02d058200b43608f751c1e001c0108fad03da00c41e6900a8063383c0168fad00021b94018402d9eea383c000802d0392401c0e5900b00a239dc13e8f8b01061014725408383ea020c41941cb8516067a0e4c02d1c1e3dd40e5828b2016000413e8f8b000e00842028e4b256a3d1c12e81c905ca3fbc0f8956f106e0c9a0e5c02d033f383c037ce7700a3000420281ca805b3dd4707800700423eb40f6806f20165fac0738839200a1ffc01690070d96) (q (ReplayFast.packedGroup 6 0x1440b983e3073602dc1b78ac7157200a4bc6805102e61ab415d98ab0b3a166c03a83a103ce4a5428887710ede5a0c37a83c9073e046c105814487931e6455b41e780a200a4bc683a10ae205cc35682bb3156166c03a879503ce1bd4b22839f0c92548c53c439f8c2611d4246839f09e258b455f439f8ae2123429085af0791079e15d80290d5a5e3403a866904ce19fc37687bb2a2624441ba91fb073e4dac0f38220816f066401486ad2f1a01d41b7852f0576167cc5586fb0df2152c89b867f0cf202dc32243e380a205cc1cd839c87432b5c2748afa873b47f42a584a500525e3403a92730d5a0dbc94a82bb0ee21dbcc55895e87375074014405180a22984922802885f32b743ce8ade853f64240144279914a4e143a290ff0f91098e3d085790b0e12e42918751214a4d6434392ab0306431a10bc06b092a2adc03582b323d5073e950806a82f72adc3e98abe80a3065453040298052163c02840c38f32546a014cac90b1e00a4028c02700a20d8c17c97a68053030c014805105f24c1ca7c847502de05ec13c8abb22b21c4ca6e88a11216073a0bdc05100520be4a7c816f260e11d40618217267a098c0bd829f22b21c4ca6e889d11264f7c55e429f81862aea0bdc797267a53e40b7930708ea299c53488630862456438994dd0d6e0f8c44e86130cd20b040bd427980520be4131d13d158d030e17c80c300524c1c296858f04c6009a061c02901861e5c17c93070f3a11d414f8441120a66ac55e4263afc60c3c3c5878d08424dca061c2790b06085c014805105f24c1ca7c909b227a1e7423a816f0ac229cc5888afd096610c40618693297e47dc608835904c62b640aa88ae85f30664028429f80d609e6a138028849f1e641274269914614fc98c424f82a622aa10bc75f00a107e6a6e81b1a102527a083c02118ca62e45a2405180a221740288021194601442c780270052014408381b10ae602b40fc8125029a05b440d8911039d07e60108b8917262e120d8c7e1284e0e740438021192a02b4c5c83c7091e325c2518806820f00a4c8e8455020e06c4cd341cf888201aa045c6890d4a3c42028cac91572022c0288845112e2adc530885900d5022e5648ab9005201444ea8897039e581c2518075187a15e42968845011625045348839055a3d9c540408b849e0f840458a6b15a20dec06197b32e59022e1e3808b00d201b40378395202265949e5937703f23abc80a8f4905f229da045c08b0186297c5318379042d093e03a92c12d421bcc37398aa842f14641e3827901165f6406b88811112421c8fd94dd28f20bdc1cd41cfac0e128c03a8c3d08ea2bb444b8a6706f6617c435893d07420ab47b38a7e82f7224cbe686f480a301440bd81cf15d62c6458982b3042e29d454f824f06ba11fc4368824849f2bac56d86772935085e58c8b130ce66474928849f0aee2bd45828729078e407c7db82610d11073e0bd8051158e073c55c806b0566110c22041cf81a211520bdc0510052073c5758b1315fe085c0bd8a74842f64748de84ab020e0db20e7c051158e073c10b8ae510a22b7c5328441323e241210bc1cf0052014456387ff042e093c134896500d509a64118af8849f0d74035842d1065073e0288ac702e6073c5728adf0b3204a424a93e50881073e0b9802900a22b1cc8e84ab020e0db441b806a820f647414f81072665014655c802900a2128c86581cf160a509c57a87f9091e406c9e5937721ee4c249c78f4f204e384c1008a8c839f00a429680510946167c2a490cb039e093c1348373284e112c1bd8abb091e404c98182bb32023f04197c639055a29e2134c0290946509c134837b042e0d74197848f07f10cbe56682bb25f650bc156863914fd09a6202835d14b9093e296832e80a32b240e785710052093ca13844d042e1244530837b00a263443899119120a617c55e405186f62aec0288af7155215c41344491889a00a43f0835d14c20dec2468abd0ae2030c274985f15a221ac44583c701165cc41d0448d95da13a4566444d891e11f4576444b94ce297c3cd8863091e1cbc80d93cb205d10165338a63091e0de41fcc3952025093e127802887cb0ab485541cf805214b458c81cf0946432c2cf85492c561abc57993c708d6123c2868f292035073e57e847d049e29cc1bd80c325b6617c843886b07420ab45459427039e4e3c5798b03278e1c4c28c974c849f647425281b1049d0f8e2b887bd08950f2e6a18dc884c71e5c3cf8ad88363115426d829f00ae0c3c9c79590820f0c3c210878a805300a4afd858f020e06c4013410784c61ecc0838029033205bc1e58ab10eb251021e5c36315390a1605698b9029a4f9c6a7849f1a81098e014810710d23352083c02919f206c43ac816f127e041a0d8c02901eb0d8c07a410f82a6420a083c029020e00a40cc816f19f221d43ac9764820f163c43840298052327c014819e80a30f849ef972d23ee13d448d92ee805314bc2c781b100522bac50d8a1f00a2225ccdd8b8b08ea62e40a68d1d293e182424f8815102e34cc68888831142223c0818d272572009a081c6150a4202b42b983c7176a5cd4a6e848d089a041c08183e307ca1c9c38b866d307501465758d3900a2349c86594f9032a2e2cc5c8d1d094631d469940519a721c8c57580ad0b1e2bac01390b3094d00a60d88029021e) (ReplayFast.packedGroup 6 0x11d40b784b301d63e5c05b92f9093e2e42075d8b92cfa32da045c051011600c2061c0872bf602fc3ac816f0186021c1ac8029032e014401880ad01ea03ac03540f581ea2d4c0878b7881eb05348418c5681d71c8c3398e5904d640ea061c0bf010e06640148371070a0edc0148087227e1dbcb4683850332636c2a6854b273e4104c9f40bf81ea021a05bcba9172e030c5bb408b80d631d49e940878062161c07585790052021c1f880b7011602fccab938300421af44438a093172258205fc84501d502de0758579006200a404383f100a2161c297808b337602fc0a8810320aa008405680b71ca9040e01880eb0af2040c010973309c9040e0188021010e022c5ac40bf88ea00846a280bf029a0beca5d8c691336267ca4f8107102a205c24f88831142223c0818c62817f00845c380ad040502de0358c950c2a327a043c087016e0da401487a10af209e205bc0b705f600c2043c52f016e014401880210052161c0438173029a0bec3b588a5221e56e47f48739017e042c0d68a0d1416527c3588811098e4e0c22c90a70ab259b4951410bab721c4c085814d0ae600840568495293e205440b881b1142223c48894dd1a1e19cc9a2410b829a00840fc8d0a817f3fa4309876b02f24fdc31392bf00ea053401098b9092a527c4628a0917a6205c33984590562239436d408780a200c40108029010e2294adc8fe90e260c3c9998b85015a1d3c24a80bf221e1e0c97c879a817f25844b1862707f102de02880310eea02fc6a292b900a200c43ba80bf1a8a15dc29190cb016e00a408d99cb247e52ac6db873f2d8a0514090812518ea05340108a0f02f2527c25588110d62429c4a79512817f23fc05b8051006200a40858723036231d40a68021017e527c840974e836300c405b8051005231d40bcc02131724afc68b410b829a00844608a15143262e4a4f8495118a205440b88831142223c08192bf1a1d02de3ba808780a200c401080b71a8a042c5c285732572021a085d4f900a200a4075836904c503ae02880310ae603ac09240b780620144010829f170a23fc2b78087972622b2028c02900a20fc49398051011600a401880212f1a1394043408b8052306405b405181160144014408b80525e34018802118060da41ae810b114a443c04586130c6e285c50289ef1412282c1f083c708ee14640a9879917e22204201410b806200a4bc6810b053e079c0d9410b806200a4bc68075041e0534297810b02f253e42bb811b3146082c6db96c7028a003c090968906ea4f8ccb4881e821700a4018820f0042300c1b4810b029a5e3410b98b91a0a06c478f42178062083c0108c0306d20d740b9839c841f00c40108c0306d215cc1ae80292f1a0a7c4568b7f16d602b423e820f0f36046ca55945d078a5e22107c15308621604259824f2455079e01084d6836700c4010896101162e1a0d6c79b02f300840bc410baf1a62e4462408b80525e3403a852d184501460cc95e0806300a4028808b006225fc562408b805200c4028808b108a042c1f885870af2655c562892d110d042e9738ac4811700a4018805106da30b446c405180a221bc018802900a2065c045810b07e22b1c5308aa100d62adc2b8879902aa593c482967d07122af43f5868d1c11042e018802926560142045c05106b22a42028cab9005200c4028836b06da022c2bc877502161fd423a85ad00d606b455e973320aa2aec30a8ff8835b0acc1d2886b14c26024c2f410b8062014405bc89706d9022e55c8579256630f4bc6844d0b0e16b455e8431157a0fc494a876f0a0a144427f86810f921c4c03a877524f61ab415d837531561bd42f49331292e1d6c11b8151100609c4c0781ad041e040415280b915420bf4429889330be4c2c3c14051908a00a4018839b18320e3c202906700a21a340458ae5154a2994574885515be593c3fe94be81170e3c833868d080a01442d6808b00d60acc22883a5118a2424435408b94e611445374051892a11f457c403191fe042c0188363016e022a018c031021602dca7c8051005206cc5728ae115d22b2c259856b092a05543cc81e715ce426c2a593830d1a1af42c2885515be10c4b77845c83cf53e4570856b09665efc52982f8836700c408580510792079a018c35706ba300c0148c2d06ba02dc02881730061042e05b94f900a200a4bc69499042e042c570839f2bc215ac2598ae915ce2b7c56593db03650e7e1ab90b2821702dc10b80292f1a01441cd810b158d085e014909b114a4c1c2a586e72705042e2d083a0816f23fc0cc83e3016e0b94014852f073e1dac452910f1e52612cc5787130e720c0c186830f085a2b1c08593830d7a085a085c7ab088619cc75b8fe31ea6407c01a810b0bca601a221c6131292252c5808af126f64c4c0368a86842f184c7f484ab0b3e152c89b8216885b00a4616839f873e241c1b780b700a2079c29783e300521af421685770236082cce596c7028a4df4007865f1b6e3764288897b2a9e1f9c3f18293050e09c2216c3c915ca2b7457397bf15c10f260b983c8880b0e3ca7d43e383320f8a10bc075042e24e424043f9a31e1acc22c43e380524afc1cf43c9891201aa1cfc0b7120e2ae402881e702e6122456a84e915f1079e0418ae8816f00a4bc6807500a205cc35680b70a5a229496491330a963f4cc5540b78332))) (q (q (ReplayFast.packedGroup 6 0x14ec29c95d6824b33948ad868f01723494cd48d1a81eb03d40b88125158d05c607a811d86c6304207ac0f5023a05c20d6d30d158905c60108907156d047603580f5002e07d41bc80ff8ace5c7a07ac0f502e2047407ac0f503ce03fc0d683631392080c54840ff802e03fa101c97d02dd07e64d7977283cf01ac79b8ab8836b0d8c60041ad86c62a449638b2e82f32d949638ac482472cf49638a9c81ff0d8c60940f581ea05c407f410b8d1e3462052cce30a3e055c38980a5098903fe08e80f580d603d41b18c0f0a3e2dca07ac1ad193d022e055816e81031d24a094017802e06cc040408380422b0200bc08b0ed602041cb8029002e14d4041989901fe62bc8bd830f1a95020e04081d10102008400b8083158e0d740108ab7042201ac2b3934917e605541bb879923660abc853885f22c60cd427381232829005e045876b010200841cb81291ac2005c07a836f072246dc98a80b9052e1aac180937900d22a5c54d904705661274a0d40f5811602040108017010603d456340178ed6005c18798ae81eb0d740108ab707261dac512856702523584cf0802105ca24b4497892b00d660fc55f8abd312e515c1598517117622f40bd968b0b26220c47286130e361cb433586df0d1a1a4443f85b31576215c953806d065102de0da81370181022e040802101062b12040c08101ea570c181836306ae39f44d295e30ed614d42c5940d0712150c03a940b0fd2075c00e855509ee10d41d6808a810302dc0409899005214d43b5917b315e0c3c00b8d4b01ff003c008907e802f1dac8bd98990a6a04a4cf0814520fe005c007807e8103042c85989bd194202dc0bc836f010200a40cd81a318fe1dac29a81e70f1e1c4c39c8749061e0c0c18686b91d7626b407f824704c20a041418e891d8a3b4c78188311dd1079e014819b0346570c187830d027e3b2c77b8d8d03ca3b420cec5172b1d03fe1ba87ef0f2a055c28b8c988103042c04080ff216627ba07fc0ff010206743b585350fca0dbc3b586d70e721c4207fc08101fd067604182ca810305e419680b70ed614d43f281e10106162c01482e506de06e415b94a90336613cca497b5137a06740f3878f061e461c4e0808083cf613c4e081e6833b1dac0ce86b883cf18a415b853503c2020482f8071042a009411a82a5019212bc1fa8d850a250206287812b004a020411a9625095e3c2c7798ed52af620f4195417982f204720dac63d0c5207841729379230e4e9c10d8d8d07ea17cc6ca8da7036a363a0bdc5350f1e1c4cb4541798052326c05b817b02521dac6b0817903ce56f457441e7a08e22f4472851714060e4ccf0876b0a6a04a42c5968b032e1c4c49c8a7d15ca1e3c24e82b10c261b7c34687ef10fe15542ae99c5290a4f440c8419782a61e642b1857f0966411c45b88b91156449c8b2816d087e1eea0bdca0302521dac6b08179096600a40bd8d2d15c634a468a856d02a6294a0bdd9e102521dac6b081790ac6145c196836f14060e4c82388b9224e05ec21e8ae882f722f447288bb110622e48b288b7112614d43b587e50f325a2c3dd87130cd243cc3c786130c5205ec49c8ae515be2b748dc83e10e021fbc346937e82f71e6445c9127116e217c0a9816d209a0284080976a82f300a468f8ef915c105c61b183571801055e2b38c28823b42cc64140ff86ba320a05bc083193d02ae094921e814b3944cc440838eea02940bd80830eea02940bd8196814b02940d9811c814b0474041811d00425e1c46191fb014a2adc1c9811d00421dd407a8029148e45f40bc924926d60e92052d7871172459444688b71126217c2b3811d00421dd43cc91890fa602dc38987150e422afc33480f507260cb41b78799140604a42b3811b247e66242a5854d078a1fa40c8892f157a24ac05c950f02e2121cb8d866f20ee03fc1f383e9014a02ac0ab41b1844e29e208ec775023a1dd407a8ca10eea03d4601917d1906147cbb988b922ca223445b889310be0e4c50181290ace1dd407a8c030f324624a1e80b70e261c5439086691df224ec570893715be046c91f9989090e152c2a683c50fd20644b93866f087e02e40b8950f0156029422d80ff07ce0fa40abc157116503fe07f81a5035209c20b8c28b0fd503fe501807502520e4c17f80ff271a070c1e98271046e05c20bdc17b042206c20bdc1b10366159c0109787116e22e442f916515220d7455b817b0f3205541bb93492312046c19a936b0e26334a0d9c021017d06c607a8c0306ba047464181ad8a3e227c55c419781ea32820bcca0300ea1eb40af8391169604a471d8c1f260a4e2a090c0210215047607a810b8052326a07ac363182203d41b1810b023a26444c791bb16790476085836306ae00a408e81210a3e25cc44f8b308243262c4c691bb1671047608583630052302c1b1835718021e642ba8c15016e0b5c2a689832c29042e1b1810b181d043e77b98e71aea0814787410b829a15d41b1805111ce041e45c91272a6e05b2081c101023630d48af816e81eb0d8c54840eb823a030e29283d0817f00a456040b7b0925e1a045d52f1311021e292895680a30d8c018cc0b005300c401497e1010d00c6043886f0052021c02880312bf6636c29781990ae6152c2d380bf0186022c1ac806b032e05bc0758673016d03ae5d4828518f902de056819705a6) (ReplayFast.packedGroup 6 0x1a41854435a2b6032c05c868f071a1b0429a87751df200bc094858d0ad2008421a8c6d1a4a285450c8d1b0212121c47b89270e621c7c34686970d2a1a2c420884b180608b411982bb1a8e365cb7181e10c7222c415a8f80886b456c05c868f071a14d401781290ad2008421a8d13090e629405688b71172230c4499127111a202462799c11a0e01a431b8302886b00bc01094c718910f3663294c71a3508ee010802f1df205c429a81290b1a08ec6738a211c760f348ad838d015e355c06591910c9e1554b7143cd805e1a6a11dc11d0a6a04a42c683cd0972046c6b0874b339e5e0c226843526f2021cc1e87610ed20c741df90ad0a92152c2a69683082e471c5cf845d08f608ec1ba86670d1a1f74230ca071239117677c802f00423374c5295d111d90f3608e802f025215a401084511c76456c19a868f015e02e408b937900d201e401f803b033a112c2ca88c3101203b41558cef328d05c6017802102e207541e68d3318ea34e21e6c68f22b602e477c802f0ad2163c01084ad079a28446348d311a2e121c49390050b2e1a5c1ab88b9046645947c69867309a177438e43cda2b602e4347802f00425ca41e688b688b7348463494c71a61075601780211df2339463a8ce082e300bc2c780210a6a04a42c6811d08a238ec0af915b071a1a3c0d6817100ea045c9bc8079007e3424257831d1b720a7c0ea4451804200bc77c8c82889b046c3a599cf216e0c72225c49930a106462c69641035a50ec0c8855711b910f60d581a50629015e5cd8276809f008c1df953d023d00be02b8973009e015c1c1802f087a112c0b789b7032604a44c1854d2cc23c72225c109232a4b4221ec04f070610f462341cd85723002017c04f032604a402b838b130615344d298df070634044ff8a01183a073463094c7005e05ba0e6c193197d013e0c9812900ae0e2c0c78983029615344d298df0ad225cc0e685cf07d205bc294804f02865bac0808b55224e22e44738a33149907360c98129243e05bc82388c31012015c1c5811d075e0aac4b9818f0172260c0a5806b093a03b403481cc888f04fc1e4803f07650edea968eec80af39cc02b43b3870e04ba02bc3870896015a0e6c1290ad2051c09f8515020244a2079c6470a6660c202bc387089a064c094858d2a7e53240c7910d0aae0ecc2288057088e0edc14180f31d7600fc0e64447888e191a228c3b3032604a40c794c9089a051c09f908b0a52191c08f8049076e0a0c75d80f28767064c08e83b2889b0e1c89c81012a7e052c519806a88970af46b74447945654746e044438d863ef221fc38709c110f60c9811d23a510d63b69260885b12642438cdb22c23372202cde11dca0384715440391ce0fe634e88b887d304249cc43cd80d60f3464b43e7a86e5c4a0dfc1bf06390ce619c91cc82db1c4c0b641238f324c3c48b912710c24594091433986721c4c080816d859a0c5a0b3c1b90ad2059c05094650cd21eec3db83e324e1059e2b4816d02ce150408083e724090ce60a9945d0f321eec230833887cf1c4c18e43e38e26040418e43e183d219520f6c1ed0c3d0f4e01490068597141416543d1823a48721e4c11d2c4d0e9e0148fee87430474013439f88f242da1cec7b118350e6e08e89e686e70474b654371823a470210ac2bb04290dbe08e93ee86db04741d8436b80525ac20dbc769036d0da62858f0086cb0474a274363823a63a21aec0291bc90c6e08e831a862f047418b431d823a0c7218ac11d06290c4e08e831286af04741b94337823a0db219ac5d111290cbe08e8eaa865704747b441c7823a071a194c02923450c3e08e9662861b04746da430b8aca533a11fc11d047d0c0e23e9368844b04741124301823a48d217fc2e52f5d0bf608e844685f700a44e542f98562201216bc11d09950b4e25f8be6826700f409942cb89f21e42157c50926810a7e3b692a2850b1db46764017802e6162140c11d2df109e600b937484c7005cafa424f8052400210ac36117fd08460f095be841f07bcb97420b80523eb20dac02126d506b60688075271505ee08e81c3063a010c13641718f624fd2091c797023a054cc87911930ce0cdc16687130cd208a494141219576248455e411d823a005c1b481d080cf04a4c1e8111022e4e2c033411d802e0d94c1240ab86f605c200bc0ab0042005c56340ab802e328400b811c80a30aecaae8ca9024500de0948037251d00c60418c9a802f00a400b8ac1002e01440904017802e0d740e88030802f005c3eb8031873e005c0da8c82802f00c400b81f50155048e29a86230f16622437a4031806202ac1bc8021035900c605580310246145c4e4823082470de49eb802123ca1d84197817a815702ac77c8ab88157005c1b180ab1826159ca02819306c62cba055c3630062005c0558c1306c60cb42b3820b0246147c97e863e84170b041b1820a815700c41b1820f181e02acbe0816e841f04a41b1820f0422085431c818f074e4e5a10bd6ff2b2a53f210ac30d06161e2c92d959726f108464e39139041e015c08b8176821f0edc1ba810e82f34c440bc420b8052082c10786392b2e3634b7f81a2841f55743c5830f273d082e29a93732b5204fa101c0f530cd079e30686fa81eb24149e0890e817f2e0c0108a6c806303d405f80f502420d8c07a803082e321ac48a90a722ee)) (q (ReplayFast.packedGroup 6 0x5bc0a6849d0a2e15a42ca88b9111a02b433993ab027d017e11983eb054e589402f413f8a2e15a42ca88b922ca02b43398e070f6a5112081c02f016f0e04b1181f880bf08cc71d969100be02dc0128f2b03b902de08b81c30475019e0368408805f00bc62b802f188e019c017816f258e62c438980b72b863162033c1d5005f019c6488067005e4b1c608909319b1019e017814d023a05bc28b85690b2a22dc8bb90a700ce065c16081032cea323c28b85690b2a22e40b88c9282070b04b3f813f06d9019e033806b002e05bc28b85690b2a22e48938197180222f447291650b1e127408181cd02ce068a0e6c2b10323185c16b4103832e323a033c02f00ce073408e9675005e019c6008c9300ce05bc03581030ad2145c2ca88b7214e224c70e8c87029a22e424e9087032222f4472916522ee005c2c7996723960dd44dc853506e6068c15882070f1e184c16bc6730dc1081e3b09387040d019e0b785170ad2165445c9165224e22dc42f92c731621c4cae18067182508ee08e831d217e09ba017c1bf03f20ae401742078a1a1db43b483d1038a06e48e3823728fe5c32017c16f0a2e15a42ca88b7002e217c45c9165224e00ba0fcc017165d00be0178b5683ab005c5a041bf802e2d9a0c8c1ab034a0b5a0b8d1650ad21c8c88c413f86ea472c64940e9b2be1c0c09f40b787d2517cc588c5680cf0ae4017c11d0ad20ce40fc401788a21a3c22880b7032200bc010801712da328409280b6802f02dc294806701d200bc0108d37002e3474473857b090e22e444680ad13ae0f1426c810120f502de0c88171256602da0b8c0171406114400b8207005e008403381d53262163c6a880b90f5a0e4464c88e71186202445d88c71172421c45b88930a3e005c017802111ee49acc228171020231b41e2848725ca510c3bc86132d022ecca6581bf18c5081e0ea8067005e00846918d35298e31aa0eac451002e00bc01096ec802f03a40178021143a005a0dfcac30a7a0fe20c8c0b7140602dc228858f005e4cdc3b78e69032235441c8815f01d23be40b98021052e4c9416f801b001a12b414580b110f20dfc433883f09263e344658e528323008401780b72dda1142085c117037d02de017802101d2328a033c0e9005e008403380b713a6288450e8017187219f46378e271a4d02de0338535025200bc2c6858f0042042c05b99530ed635448db865301721a341ef846903220cd4698419180421274b9488b71126117c63a8d1a8217019c017858f004202dcca98d510216116c05b876b144a00840178067016e654c0c88c751a490646033839102be0084017858f1aa202e424e9729180608cc99288b71126042c3b591b70d1a654c09485350b1a05c422f83df30ca144a0b8c0210799042e3b5820681771d2418e40b7805e03a40108a1d02e2042c033c53501d204a477c802f004227bc4f88ce70ed6019c66f84b9085a0c6419b81d50986401485d878880cf3be401780e90042339c9738ef9005e03a40108ce713e227bc672806720fe531c62d40679df200bc0108ce501d2339c670849d2e52531c4618c5b101202dc3b589f113de14d4094839300ce2f34158819126f24fec05d41918252045c0888190816f163c010802f1df23384b9488bb110622e48438ce5298e316c601849d0a2e03a4673876b0ad2289466d8ce10ed627c44f785350eea04a42c68cdd095e0e4c01b823b179a06e415b82d73086434c05b87de847701b44a24207823a3a1a0ceca3d27ed03a6228810b033a03a429987d5005e008400b8335142d067610387d5005e008400b8a0b208e22e4843819c840f042c228419d8a2e1f5401785690042005c50b81ab034a1e5c61382d7133903a6228868f01d1042e01780212d7503a60178021089603a4b5d845081d315a42cb88b708a21f540178021002e069c504915b071a02e4bf28537316a0d5c2418a0e814b01b4a044017805e0084651802f047604a42c68021002e14a4052915b0d1e02e403a8cab024a233468d876311ce121c45b88b91186224c44688090216313c68780ad25ba275c07483df078a01a487384291cf61372085c8e711862024017868f0042346c243807522b602e429481290ad238ec057919102162f72092c5290669042e056926d01d241ac103909e814b00bc11d8ef9004233946719705246e029462d4017805e08ec010845d194200bc01080170806326200bc0170a661a3c03a915b019602e41c6802f025215a40108d230216145c8239433090e66a492e88b7117231ac697868d1126223471d8067015e01e40568303180656946a340178d1e01d48ad80b91df200bc0948569004206742258595116e22e445d8893210e220c23c8477024a23346878d1b1a6249ac9338c6d17ba38ec15f8017015d11de017868f22b602e4010844b0ad206742ca88b7112611e43cb83f908ed11e60108d1325be341a1fcc56907f2165223bc569005e00840ce8595116e224c8ad80b91a1a313c085445d805e3be40108ce5098a338cb82920488071e5c2014435a7ee28f49c7430b8e8e533211dc23b0a6a00bc010830b1a7231bca638d27066b15a4778430b847605c429a802f0ad20084228915b0d1e02e419a8d1b090e165c45b88c311262024185802f0d1e008468d915b0172313c6874335866a11448ad898508690c2e31b80ad01d2) (ReplayFast.packedGroup 6 0x46c0ee416d824e04441b9983d0e26164455d412382ce2b04091830e82c32b14091caa1291e2ada045c08b0a1e0fcc481408b913211cc2ad85e2806f5524a084007806e06640458007039a2f0a045c00714f1021e849932a800f00dc00383a906b204740439411059e523401b800700520d641d4811d010e50441678160810f001c1ac811d005200dc0458087059e064c5368a7314be29c4a478a62811700dc00383a906b2047404382cf02e6047401482070116048c58c81d51565021e01b8007005204741ac83ad2656021c0d183cf1f4a0c14664408783222b1a02fc16d2399001e0038199006d001e0038193006d01463b6853130d5001e02f8285006e021c0b38e67004e0ae429a8319001e188c10b81c50386399c01382b90a6a274499480510d4608dc00395a302ed0c665b096bf075601aa043c2b9034600bc1c089c92d0e021a142c285070e550a142c05f039a332402f81cd0572399c0b3802716c2332c6458ccd2d7e0c5a0f2c1e51bd1077688b816e80bf00dc0cc803703262984733816107025a1c01b819314c2399c02f81619582019e56483350ace2b1a02fcac71cce00dc0c982b902c22b041c082332fce437415c8e670ace2b243cb828503ba272403583cf02de127428b9047116e22e445d88c3117a429c449917722ca220c40488e51c3a2af40338abb00be1a34974428585420a8c346983700d60f3c55e849d08ca622c7ad8f9f117a07cc92f41dd84660d2c6b58535010e077414297d482c30ec41c08207156e058453042bd9ea23fe40fe8e1483232b04562806b2f0e22f447282b1093a064201bc2b9006e043e01483b8806f043c01b831906b20af4a239139138e00f4491892507650c6608782b9075e1fc41c38318821f0ae40874339a272271ca5394c9007a0344b0781ac866b501455b420796122c5456b8a712b1a2c5a045c08b15a5048e0918b0d155a07561be83231fe1048e2b3948f280a2ad2045caa30646075201bc0370052644201bc1230fe2081c0d18ccb16c23324645803706ea0e2c666802725e2022a01bc9cf13a2322ca6480370a2a14a40b79929225a04042238c50840f048c21f8a608247081c5e38335040e0ae43f88173063200a41d7838906ea163c5dc8bcb02462f2219ac20714f10c66b5c81a30bb1081e103836b005201ac15882b91db9081e3f88207061f2b140d18cc8840f1fc410381a3061e5784b5f82b91916332c66681238aea048c01343178aea048a187c1a305720c3c1c483a107710c3e0d182b9197e0c141e78eda840f1fc410395e1156e05865608161116e576456442078572081a182c32318a10c0e27e850f028d0b5e0138a78859f068c01342c18346332a15ec1a3178508fe30381be8477005c0134225a58e009a103c3cf1dc90076564978f00d5003e00e800f01625b020fcc37d14c1075656b8ad915b622fc55141bf83aa06fcc6b83a283bb619415382a10c1a35a403180152cc907560df8de903c637c20dfcdff31ae3cba0c6cb130ce62c620b0d787158d03ae5f280171511021e2948d6b046653b41a580871d4a26840b08b28810f53b429497a5236a433c025818d328609b203dc07b2856068a03dc02f0346163c0e680eb02360c3c294807b057a06fc39f87530d725a3203dcec10f5a0e140ea811b061e38ec294811d010e077443b937d0a2204ac9d886bd00ea12b4112823f1902153403d84b683bb1eb403b807100fa32042dd83c10b9a0f0c03a86b92a99021e76081d502360c3c2948087037e1cfc3a986d70a2205146cd95952185075608d85290e9611340df983d0a2243ca075c1a3005e046c0e68529070203ac1b781bf0e2615a40358c0f0a3e5e1c45b88b9117645dc8b288c727f2304a0dfc31d037e0c5a075ce3b023604743a59783339e1134075854b077e4fec64041cd82ce068a043c6471d9216d47649103010d06fe18293c283473be46488125005d05c677c8c91005e052e2938334816f00bc887897e81675764623402f986600bc05b816f0a2e15a42ca88b9210e49ac0ea402f82de145c017814d01660424a2240b3816602dc62a402f816e02cc0b7801716a2052c084802e8297005c5a883e916ed02de05b816f015a3a82083c5690b2a0534083402f82de145c01787a70166005c59e94690296511205bc0b702e105e613b8273038a442a0b8cc33002e2d5c0b8816f0a2e15a42ca88b722ee0474059802f002e57ac15c83b106ea05e45b44171805e57ac059816f002e2d5c28b85690b2a22dc8bb80170c7e2cfa059c0b3005e27f4081413f827e0694167413f8d021f2c3a094cd0dea18e45fe8293046e3094a5b40b3805e05bc08187a706b604fc172810907024374b1180b311ee3ab45f08713034609040b841a38022013a0cbd8af2f861f2a09fc02f02060e0409f962317dd05c6c57878b286e471a09fc38106b61d1496096090fb60f9a081c16f1c4e04fc081802f2bd6311c9638c58827f0754081c02f2582040c080802f02de047447c41038e8a372c3b483d10eda496c21e831726f20b8cacb8023242100be0b7802f287e05bc01794c7037d00be0b88c57027e00bca0f816f0ad205c4081814d0a2e165445b9177214e2fbc0cb8375239631620cbc3592d0d04fe0b8813f18ad05c6017838102e2588c6084171827e50ac01741678702588a09fc06b0206))))) (q (q (q (ReplayFast.packedGroup 6 0x9d46dd429b8022188cb41428589a615f213ac49508fa124c6a442738d0200ba137d489005d08ce7658eed05de3c52112d24730a507460e88217800e26f2103c6f1020507f615b802e83a716342af41d1804224b20e0d6c1005d0666137802e82e318e4110415b80221f2c01985790a5a63ea0a5d90d005d00460088007800e00ba011c53503a6557200fc233005d0066139802e80230044011801f00322704010962e820f15942cb410384ea00ba05ec7492d0a0c72055c0ab06f6414a05dc0ab252502de7458eca80f7070405d402f82b6302c54880211806041c017807b2386052c608407b952200846018107005e149c25c807b077e05c43a1857b016e047459996091bd61f6c21e8509218e471a05bca910042300c0178107016e05c400b815b017a2a3a03dc10715220084601807b22820664081953d02e1066654880211806041c0ad898b131a485203dc07b15220084601802f03a101ee0e881072a7a30445488021180601ec0cc41d182b6302a0ccca91020e54f4608814b004e2a42083c20703fa2a4408381d1004230440cc875917ee3c52083c1071815081e5488021180657ac548810703fa009a083ca91002e2cbc5488c0f0a3e041a0fec15b152200846018c0b005e4ae403d8c1082b7056c54841f986fa1bfc98841998332300a0f6c79720b907460e895fb180505be155816f02e507ae0f9861c83bb2f4453e8b1f17ae2f6c24b8c7a83ab06a4a3141cd963e008452d41a3b1863f3481a86d52059065e0cb8fb91f861b147e24197832e1b3c3648fc8832f110c7dd4173a0461b34369903082df1b2c36a902882cf0c7c1908a8882c70bd478a413f8e562fb2043c1630472550203ad8bf23b60b72027c76d2f9d00762bd96f0800f001c00e8167009e021cb0486830e8a10f4960990d06ce15e4c7980b30b8601d40dc97330c85021e027801d000e1d1421e836705720ec41ba81672bd6372c95c81970ec205bc043813f0f3e27ec0178934827f1f6448e91af208e2742043c951005e292a027c007003a0d9c0b3804f19f2021a027c0230022013c0ee4087803a001c1b382b90762075439a8173027e14d43a08397010e15142a385490a961f0c00781a3039a557428891c7028a192c11b827304de199c4d08e9f041a1ad40f0807d095a42848138f7b1f1a27d474041cd8f86152c2a485350f0a0734ac180511b12670c30084b102da04d47bd902b1c263f040f6902c839b08dc3338bfd0d6a4fdc2568cfa8347003c29a87430262524481e829f04e608dc8954087803a001c1b382b90762075439a8387027e14d40b387410e8657ac04381cd032201446c48123096205b47bd8fc11fee07ac5d84087803a001c1b382b90762075439a813f0e86059cc5f8741010e52f40c8805103450756003801d06ce0ae41d8800f19f207520eec2ff132d07563e5925b302e1e2c29a98af032e14340088075009e52044ca8144839b26d44d489a3133256244aa41a3896205b4802419d8aaa153ca428b3483273f0406d8e8083232cd4a7841778a52433ca8296992f4902ce8ed83d0803b05cc0038cf9032600745b080b3003a05cc0c9800719f216140a695eb199233343b1816729ca322c9aa8225262248ecaec88f10f3e32cc95c891709da204444e88df017205bc2b787f3085e05dcae7962b0e2653746534177885e32cc4e889cf00d659a424a922f0d1a1aec35a8101226a5cec1b98bc28167007440e8006803b05cc0c9800706ce57ac15c816707620dd400e856901662d945b4917916ad02ce0b38007003a00bc95c836729ae0b742b482b907620dd4af5814d314a22dc45c90a7224e4f8c27381770166021c080944482ef31646499811010d00760b9819314c2059c00395eb156e0d9c15c8ac50a3e05dc0b794d7003a1a0400787cb0e261d34a6686f50c265f1456441778ac65fea0b9c90d000d05b62498495091e34fa0abd4dd07c64e42087d73d0796036c0708e1e806f3dbc6f881fd1e49001e00382c3021e055c0bb803702ce0b02087c007058605b40cc810e82db059c0b9803702d905ce00382c3032200dc0b9419186b259ca0bbc037158d05ce66581a3158d05b61678ac682c31704314876d322d055e0cc95e4806f00dc0148007058606641dc4153804e2a82091c62930e1021e7028fee81031d743c8406780e228da01bc00700ce0d34033811d1cce00dc0b381a3000e53940dc8c8b010e04040404087991a25341668713062902063cc815303720c4c18e82cd0e2647344fc89050142217ccc8837080cf00dc0338167059d019e1f89273029200de00382c3006e019c043811d0372048c31c95ff271e0204110874b0e7205bc14d938f0e260b0c31c8221001e1bd437d86690cf211d42508157128e60ca0abc56d282e22e48439165308a4c043fc41239582019c0918037010e05b42b3816102ad05b608e81932cf105861038ab703f245e20abc0671591048e04383812a92001a043c0371ce62b040918167000e00dc9c7871300ce06745648797309a055c07a851d0ce2299a033c087006f019c00383872a92059c01b80070586019c0b0838703260ce20b0c1611581019e01b81671582019c5304037800e0e2401b816702462b04035856703720b0c24e988b1176220c56281730a3e06e4093811102da0dccc1e84f130362aea0b9c3c90202) (q (ReplayFast.packedGroup 6 0xc40e88389024103fe010806b00520e5c018816901fe2b1a090c76b00422d8cc3a93630d1a048205dc029072e00c401081af1592115c05d916b04061e5c9eb832f0e260dec253806a86f718e43c7876108c24bba0b4c0a70fad02ae0b48021072e06bc0148031159202ac56241698fae029c3eb8021072e06bc0148031158e2b1428f97871176307c46381688407159c1bd8202896b0e5c19b44b38226009215cc35b24990aa615c839505510ae6152833d055106be00382b9035d0e2e356838a894f46cc36384ea8573008415c44a1802e2a820d7c11d189100ae01581ae892f2a8c0108c5a89233b3473780d51c71065e3708f6105a105ce2b18abe82df065c0b786d102e5123614a80188913005c01844879c7e388c1788e588537411c39794ae84571da43b6835904561f42017c29b005d021e043802e803b007401741d583aa00ba007c00f005d015e02b802e89072084017417b82f600ba18bc317005d120625a802e86bf0d7c017439d873a00ba23fc7df005d11ee2e4802e87370e6c01740a3814600ba1b9c373005d0bee17d802e88f3200c01743c1878200ba23bcceb005d0016002802e88e72ff40174469934200ba10ac215005d0bf617e802e8183030401743ad875a00ba22fd2ad005d0dc61b8802e88bb5a44017445b942600ba1aec35d005d1166b74802e88a3573c017444da91600ba225d071005d08ae115802e888f19ec017426784ce00ba12ec25d005d06ee0dd802e8387070c017426184c200ba12cc259005d09ae135802e84cb0994017425384a600ba12fc25f005d095e12b802e84ab0954017425184a200ba126c24d005d0916122802e846f08dc0174247848e00ba11ac235005d08f611e802e837306e401744438cf200ba162c2c5005d0aee15d802e84ef09dc017427184e200ba21fc683005d06f60de802e887b19fc01741c5838a00ba136c26d005d08e611c802e80bf379caec99130202241402f4191832200ba0bcc179005d10be09491910286019c08881ad324a0092216c3b30f1d102608e82dc8807023cc9d41f982aa07e20cec66304010046008819c803b004400e4191802206420eac01103a905e60088178819f0044067408b8022022a066c011019904be008812e86bf00441af40b5802202d21fcc0110bc50fa6008845887cf004499443e3802221921e7c011109d0bee00882fa879b00444bc43cb802232aa1e1c0112875053e008814e878300446544005802200121dfc01124850ee600894b6876b0044a3643b38022471a157c011055d0ec6008938c815f004405743af802225ea1d6c0112d050eae0088c1687530044c4743a38022502a1d0c01127f90e460088f6687170044cb843898022464a1c3c0112e750e1600892f2870300444b7437f80223c1a1bec01119010dc600898a886df00448ef436d802259da1b5c0112c890d9e00890de86c30044315435b80225e021acc01116690d5e008918e867f0044895411580220452180c01106010ce60089200860b00448dc42bd8022425215bc011120508ae008904e840300442e94025802200920dbc14d29d104fe27c8507028d04ee15e813b03fe0804705413ba5163d02053c361005d01961918c9e80b70b94013404f87ee190a019c05b0066149c0274033827600cc003835704ce0474053404f802204ec2f7805b03a21cdc0328657009e174a032c033000e0d5c133833700ca00a4003805b02761cdc2f7803306ae099c19b811d2d6604fcc568545036e066caa541b7897204a40a2802904ce07744ec8261023a3a9400681b7299633da0eec4b102da55120dbc99507b2551431e816c8317415c752413f800e0cdc014803306ae099c4ec83450276016c25c84cf056e5ada09dc033000e0d5c1338eb88103062c53c40658676276202dc033000e0d5c133811d1d7227642f793528067001c1ab826704c20cdc08e80290202016c0db803309fe14d409d81390a661d6411394fd1e6a096c19d9335222207740108065027e2a0a019c1b700b6001c1ab8267023a08ac182803301010c1608e875928de3cd2115c00706ae06dc02d96a504ce04743c88759067106de02d83590a4e06dc2848790836f06dc1ac852700b6001c19b832d06ae099c12a826104d6047401499770ed2410479a8319211e0a145948ff91e82057c0fd822a836f00441ac852700b6001c19b832d06ae099c12a826104d604740e880290f1606dc019879109aa14248e39041060a0c640af833f04550d66003835704ce0474b5296ad06710d367fc8f411f0e391475f808521110cfe0fb82051ea10ce68208f34866b066c1878ef6865f2ae418f8a788267104c09943199e5e3e941738f9a84570c3c7a08f871c8a3fd4042822b21e251f2187c19b076d016eb52805a85eb1da43c640658052296c53e8a8d151645ac542405b8022047482085e7000e0d5c133825504c20cdc0e896b3212a0bd41aa85511e6a53ccc3487850f0e046402d90df2d86190a02dc0110aa2155c08c90df0256016c03242f5823a4104003833706ae099c19f82f4860b047419783b530d10bd608e8f3529e661a43c384d316520bbe6d58d9305ce3692167cf4f05ea40ba161cf2f1f4a0bd47e741639dee058c76542c18a6a1e3a15cc11d154107c67c18f8d0d9a3e3a0f2c2e7176100de01b8a5103e2079215bc589095a) (ReplayFast.packedGroup 6 0x63e401f8557048a154c1a081a5097e01cc012809f0516071c2aa80070a0a0a1c0d6837d0fde22446d6434d9ae2361c2248d82868f04746d8434184ca36c218bcf411eaa1ddc7a8430b86363a7414242fb8236673216bc31d1c6e0a1213ac47504ea42640b642d385a63cf40f48f6a85a707cc0ff8f210d863c8a103c20704d90b3e2fd8aa4850b001c14242c38a6a188a15fc4a118a10ae637986ed04ed0a162fd8c4883cf1f340f387ca837706ec15e426783a210b2052c49b014906ee2e281ba833f0c840cf419d8352067212ac4430739021e0538086835706ac3848200842307bc4b541e78f460eaa0f2c3590f9d05e61d682bb02f1078e2a58fe4837717042da82bf0e3106d6abe88ce82e300a471b94ab0eb1039e30381e681bb16c47708e5f01b6377a054c4a30d5e02a411c40d981ba384c06c81bb1b99037606e80e68153095413e80d1051e0a4c35784a32f1a00a40d48237003e02a429686f902e210f41f3800711224d747f38fd71f4e3d0c7b881e303c902a611b825504fa0a3c35784a3035206d405482110c4a0882054c01f01a206d412a827d051e0a4c0d485b90b820bec13384a310f6120c23f80a92dea04dcb63827884d71cfc9914267800e5e3444880290b1e3aa40138fe7154a16b45584211875a080431786f6836b09f435784a30df2084400f825504fa034414782930d5e128c13981b521964ebc9f4993907a106d6003978d112200a40038a551fce06d45ee8bdf14fa2f3418b8bda84235e3413e828f0d5e128c2c782670dee084416b426784ce128c37c4267a75e10f425186450d4e1524130c52f0b3d095613e86af0946094437c423988e211bc27e942883ab005c53e41cb86ce0d4a0ddcecd03950676300819c82c30c8464d80171571049600381af1572327cb008125193103a6019811d02aa03a40038337317e07440d7835b0571034ecaf8703028902fe05398be806700cc03580bf02aa00bc7878f110da207f477240c9857a07541aa403382aa06bc0198127230e03e40d9803302aa049c8c3811301ee417cca5801b0a6a019c16280bf005e047413285f7041a032406981bb290e058438282d31ae6360406b8d7a837707443e39395055e1bd2064c02f03a203241dc86a10de903262c4824d024e12fc29a802f023a521c38285130d5e1bdc23182a48067055429a8067058a02fc01781d1000e09541308239037600941da8033019108e629a8067058a00bc08e81d1000e08e2130c2c504ca089c03b94c33286032212ac155058a02fc08e825504ca089c03b8ea504cd08e6113827100ee00941308239066d09560aa82c5017e00bc08e81d10052001c1da8337003e120422c81bb2742074412a811f0e6e12a4a6d42678a6a019c08e81d1004a001c130833706ce0324162802f035e00a413280b7295212a408f86f90e6e0c2a064c007023a098419b82390052162435784370192112cb12809f0682143c2819043050a461a130c1d1145252449d04255b29601f409390e32bb907267679297230d02fe31c863d02aa02fa0d9c3b71ded02fe0148007017e12c4786416782ce1b34369903882cf40ac363902c82ab001c014819a81bf0c143f740d981be03646e140dd81ba1242073ce6f01ce072205fc0291a1202ac0b380be8187296c0558a7c80670d9c19b402f818604740d9802f035e099c01980bb9d7204dc0b140338366030c0aa8267035e047401986ed005e0b3c7fb402f887a09cc0e893530e124304293802e806706cc061843d04e604741a390c104ce09841138007018609cc08e81b3068e53f4019833704ce06bc75c810104c20b0c00380bb02aa0954135832d069a03fc53e8bdb18f62c7a1a3c43d04e607441e087910f16149c9a942db93b206ba0d9c26704c206bc0d98318857322441ca95248367030c1398007066e06cc12a802900660cb4376826704d606bc187834c84070af41aa41b3806600a4003819b04ce055476381ae8067001c16d8033237e0cda0c2c15f066d00ce01980c385b605a2019c0c3030e030c0c0818501a200cc16d858d02aa0954133826103a206bc0148007066e0d542a585550f5e06cc10184a902723a3a061c2db000e456c19b403385b6001c19b811d30ca0b6c2c6825504c207440d78029071a057c1a38033088604a498a868f0196031421d855f0afa14a406182b904050dee003833685b7099c3e280a7023a06bc1b782db1d710dbe79a81ae857317043d783f5105a0d5214dc0070061030e29284b9000e0cdc0af838d0b1a0954130811d03a2456c09483cb0366152c1aa820305b2030a101c43d1bb60eb2061c1d1015e3a9406141b397ea10f4221815f071a163412a8261023a07448ad81290a66031421d836f0b8254a4307855530ca0d520b9c49500d505a601981ae82cf127424c8b8e82ab00a40038493006104860108abc820b09cc03540bb80522c8c5eb80ab83a2048405580bb1452041403540ab817606cc055802102aa05cca024155824200840e88ac90a6a0ae2090c1b3015606bc0cf83210aca4d22082c1b3015605541bb8c2081ff00840b340bb81560cb425a40ab8fae0084055853502d22b1c05d87ad259202ac3eb8535004205a456380bb0ed61eb40148397006206bc03580ff06ea1fbc9b18abd090a622c46191fb020a29e40908abf0ce60a6a090c029072e))) (q (ReplayFast.packedGroup 6 0x12a2030c1d1072101260fe812300c2032407c81330f0a089c024904b022504ce08e878b0c7a074409180c90c660d646f99491271e03e4014903d06a903e606480610ed204748208123035e01f403b80f902271424282811d03a200a43c287430f8e0cfc3e2811f01ee198437a84b1075103260308769023a41041bd80c9026e044c8df8032822706bc07cc78b04363cd2064c0610ed204748208123035e00a49b980f90f1618cc0038f3504ca066c003837b03a206140648187021d03e6030837b0ed21444091811d03a21e141138049290e17dc0898033057a053a030c1230a6a0474014939527ee1e34aae863301f262040b4813303a6094c09880330b1a144c035810f0c1601840b3816d1f81094e0e98535068a1e320e9c133272a03e40b4837b0a6a1e3408e81d1026e01dc038808906ce09c419e928f006504ce021955d0c6604740e8812301f20dec15e85350f1a04cc10081ab0e6e52cc1b3803304a630da099d55d0c6604740e8812301f20dec15e85350f1a620452784d30066163409940f9a7ee14d43c68333023a54f4a48903d0a6a1e343e087c5024604740e8833f0f8e4fdc199953d272a00a41bf8077011212c4c64811f04e2001c0b680f701f219940e983b486ff4fdc9ca802906ab12c40b68ef4868b4dbc019432b8e761d3410041b5836a1882101c36704050b4e00f837a83d30b4c7b681e91e7d0c3e0148d5106f50bbe00f838d22b6057c4ee8355035a152c23c41ed95162a0c0f68a8c823304246a240d38dee01aa04bc5350252034a01cc119076e00e404b80070052066c0d780a721f206ca08cc3b702320cac01c80970f8e06bc05390f905de1f04099d043207904660148007091200bc1db8097000e0464847963c8233067c0d740978072029c1db81af023a3f52032c1af005203fc04f403986f600a4003837f035e00e479a833b068a0d0c1db802f023a41042e080650476291c0cf8f411ff63e1c04b825f05063914c9981e1006e11247ed8ff4812f06bc79a80f9005e0744138809700860e12032c19b02c500e61bf83b7023a17a48839881277a1d649e68e7b21821d5c26984cd00720ee2031c119096500e60d782ef09820edc0178007023a00a401c93e9058a026c031819f04760c3a031c02f207a58f201cc3b7000e06bc08e83f70c7601940318039026600da1dcc1af023a17a486082ef076e1d6426684d31cf64f349de988106f600bc0e893cf220607f400f809b08f2044cb61802480733d0401c8ff486ff0dec1db811d03a206bc1f883b91e6a17a41bf43b9823a03e419d96190fd10ede0d78eb905b617a408e80bf21810eae2f590e080c3018420f846307e9026e821809b04e10bc60948394833f067c55c4125805234ac09288cc85d70964132811d319a06bc24382f105d6375c0708e9685d706bc132848704b20474c6683ab076e0bac0708dd4876f038452042f1835e09942438259023a633417883ab05ee0ba40708e0285e306bc132848704b20474c6682f1148203847d142f184b20474c6681af05e23e4c0708e0081d708ec04f80eb14f65cdc54643b5835e00a40cd8ec6876313fc3998338870b0e141d843ab87560bdc1748f9887573a641758e94812f025c0468270875305bc03543a3804a026e04d909c873b00a4244439780d6059c7e58fcd0d8a3f021c4ceb9035d0dce5eb80211509048e29a812286c71c4c1b94269815a15cc4809479078e09a2169c6c305a506a60d281a903310d6e18d836305c50d1e83387e90cae0ce2067c0cf1eed0d06c6a831386260a12016c02d013d06260948189050e4a3a18ac3050d3e0c4619c87e683f314d41f341d5862a0a12032c0ff00ca2eea0cec19b013f07545eb405597b62f7c58f81f91799014602895b903a214b4354854b0f520fc42cf8749075e1ae4143819c80a356e40e880510a964e0c18880510a964e0c927835b2b7200a402a829508d10156028835b0a964e0c927802900aa1232044d8cd0f210156296876b0f22014402a8045016202342a5802927060d04c66863d0d7a12ac044405586b601442a59383249e00a41a3405186b656e40e8802900a2066402a809f06231ce43a486b8813f0a54a08405580a2027c84d852d2b72074402a9382833b4e0c2ac81d106821dac2968fe90f220ea41f486051e8901563d5876b30ea162c1f8835707120a7a028c52d0ed61e44adc85f7013e0d6c0e880290b16014431483e9060a177c00c8045208602c2028c0512b7217dc0e8835b06a600a43df84730b82177c1f44051ab7217dc0e883a30a5a167c1ad834100521ce41888055040244dc300860500a215640ce82931e890676adc81d10bee1ce4014852d06b6167c04f831100aa0804300858b290a181c00c80450256049c4c3802480ab16fc3d583e900aa067400c80450702051204fc35b06a656e40e883410052131c45285e9097662041a681b9013e1a621a9c02906a50d6eadc81d1068214b41ad984a87130fc4093813107910d4e2bc9694869b198c32b8198868f0a540cc4341999e6754374409f813e091625c9376813f0d1c0d2834106a600fc122824d0052001c2ab8553097e141c0398025013e0d3488d83c303350d36017834c848b0d4c01f824500fa5ad2122c341048a0d4c01f81a5097e0064039823500490d4e83185072119091625c84bf303a) (q (ReplayFast.packedGroup 6 0x3a6c0fb80551d2602244ec832d06763abc00a83990072232475a90b10f25029e0d780891d7200bc032825f00761f1c04dc09b01610226132806580ca01540d7811d1aee35e47188e45014e071c01f98cd1c7a39540178e57019202fc717820d2d32396404480aa817f175432882050bfa561441d9593045a1fec45a843302b219d40f585710485029e0328e45035e38b41798e23011304dc715408580aa0222032c085035e01944ec813703650196053811d017e00a406180a7002a1c2409b815500aa0284017808504e206bc08e87570bea03ac03282c500fa0772075c02f01d63fea032c007035e019407f83230249030e0538085017706bc767954a814f021405d81ae811300bc13840858112029c08e8085219e02840e380f70185022605081c7007e029c09b811d010a5a6401781af2076022475b40a7823a00bc04290cf1e221124784408985ee030a042c0a1038e01540d780c3010a3b5c09b8e9305ee0ba47c88f85026e005409e807d2146029c1834085838e0284061820d005e0474c66808501123f1c08f8fca81131b0410681c7010a3d7c08e98cd1f8e17f40f08029005e3f2c074824b0d9e39c407c8fc0810b071c08e98cd005e021436080e901121b4436a902b005e00a406b8e8501f31194a9540898d8200bc01490330da6409c06b8e8308ca12bc224841701110216091802f010a02840f0811d319a00a407c903301ae17f47429585045e55ec2d59039022628bc23284a907ee06d2089c02f023a63340e395530dfa01aa07cc123038e0284061820d03c20474c6680f9336a210441a880f0b52044a091c02f038e0284061820d023a63347be8f7f0da2047e2ea80f90227194422290b72aa60fdc8138f7b04223f0207cc11d319a06bc0f0820d08923edc80e8f790baa66d442090b111a6211c0f58321056903de01f811d2d3204dc22481af20420bdc75840c380aa04747d28f87005e09c47fd98cd1ff2030c86780eb88923fd2061cffb0baa1b44328820d1ede08441fb90b72c7902ae0d781651c45029e2bd98f680ab04cc02a8015049a091c01c8a55052203e202ac0ab002a0b4c0538007045203ac02a8021018503ae00382d30052005405580a7035e047407540ab85a602ac3d092a1049a04b4123811f05a6029c07b80ab0252044c11080070052047452a819d024616e416e81af04b60acc18c4113852e0a540c740ab825a048c2da8113023e0934123813314aa02aa099c12d023e09341238220825b0a4407b412383ae03da055c015000e06bc0e680c3015605345ed94bb17a9047e00a824d0071044e07b866305a600bc0e8832b313d03de00a824d005e091c01c80f681f300bc12380f78dea01ac074c0e9206a40cc3638fc681d355fc7e586c30da23f3204bc2bb0df101862c78051004d00f62de85cb0d0a06a201bc0290af20792019c38905ad00b6003819a802b001c030811d006e0054014819b039100560748061023a00dcc5f8383067600bc094853500661634c328ea5002a5b8c767800d13a6062c04b802927fe0a7c1ec803d149e03dc01680f881ef006ca618480807b04a401980610b1a047401b98651d4a003401485351d9e62fc1c1833b27fe0f6401780152dc6006c0c58343012e1c240e88747298609c41b8802d805200b401781af00d600f4145832f03d23fe2074c061006e047405f403d823a274c11d4037800e00dc01e85350226188c0308033023a074401493ff057603a43a187c70e821cd41df80f729665334120838d145903a601b81130576018401980290a6a00f49ff995f023e188c08e81d1035e00bc00f82710086314c0ef80e92a3e049c0a3819b071a080c31688d506e608ec0f640e9805e0184019995f003e0aec138853503a21cdc3a3806305de533404682a8806f00f429a81130c460184019811d00520dec00380e90e864ffc04b94b303be0e7401b8a78823f044c0e8838a8227001c08f837b00c200cc0148535007a4ffccaf81af066a4dbc089915b050600dc016411f80c200cc0148535007a4ffccaf811d0f8203dc2c68129023e097c354823b024604b409d8a78825b14d414f80610f8a00cc3c28513075643942078a2e824706bc6c88da305ce36a208fc033005214d401e93ff00c2657c07b936f022706bc014806b29fa0c64159819c81ef029c074c0e900c100f60308033035e0474381802f0226029c07489d90252163403087c10f8e1d0c08e80330e0614d40e88137007a632408f829f01ee04b419f855f0cca65e40c482708227001c08e806100661c0c0d7802906f60b6c09b91bf06690186089806106dd044e08e853502260bd4820411387120186030811d006614d43c598cb001a0bd416f40f986f64c5422e80d10d7d032672b86d11ca9022680f86d12039018608e80330f16489417540498a9a54d2019c535035e0124019878b24b6051410d8eb88067012408e806103fa032403e802f006602241bd806b01f20b6c384834306763cc474f827081f3047401498cd096205b481590270da23f02044c049019200cc0178077274e048c29a811d03a21f1c19f87c10e821cd40538409259e00940ae8439047a199c16d82af011103260249379025200ca030c00700924e543b484350c724e8409181d10052066c16283a1005e1bd4030837b01920ecc2fb8221053a456a064c02904aa) (ReplayFast.packedGroup 6 0x9560038d1284a7001c5bf424d800e325a125c0071891091e0038b588487001c5c04241800e2e2a11ec007072908e60038c6e8463001c64d401b844a0aec05480190d5e128c0d28045019e006c058422f837e0202112c2410462089437184a3275e04748659745045d089611886e3094615e411e90cb044a04dc10d82430065089625182310dc608e474f854908d60fcc9d786ef00fe00fc11242438c72086c5d281ea8483128c130423d8b4e169427e8e8c84630aeca17422391aa088c040422b85aa072a112c0a9030d083e4ec82848297052c00141fb884e04720fbc07d023904662b784c1023246b20c5c2730d5a46940c5802f01861dc42a48189040208dc18a41ed9dce20020e6ca55010106de00387f6836b06e411340f9800e03e20d9c1fd0101066e33980a682d7147c190822482b71d14096c1d102b504762ff811c82470e3c1a983290bde07b208ec007192903ae0dc81fd031d03960038ca081575acc2c396a90bde15dc1828150813f00ec01f818e8007000c15d811d013e079405d812d01ca022204fc003036a047415d80ab013e02ec0b481f7023d027e00380210c6e558c050828517a2027c29680eb265e2f52075d0cb0aee579c376816b0365027e003857300420dcc04f848b0a3a06dc0e640ab836a02040328285063e047a032c0071571000e0038123036a047415d86c10eea066c05d806502d207ec1b980ab01c6000c07586af0dca0224ab280210511066e15d942f024609cc33481b5023a333c360877502d202ec032806103f62a345458a81015611f43b98571086239040cd4123823a1dd409141b58c7204740e887750462048a001c5db21ae233c46890b1105255ec00192d68157176c12b812d1d7e0f8441780ab116a0a4486b80ea824701940b485db057602ec36081670dea0a4414b80ab041e048a08ec2bb03a208ac0da86f50d4604740de83b32729047615d822b036a1bd408e81b30f1504767b18297023906d611582bb050a18e40da92253196007c00681b0847701b405f423187824e52115c1d107824e54b5a803f077a0aec05d822b0259026e003809a845f05bc05f83fd011106ee1c6801f0376075a115c0e1017d020600380808453049c088814484230084a56420d86b205f2103c78b0f221db41ab420383b60a8209cc13930aa04c430741ed8f5a0d1a00ac015040d00f600a803c835300540d441eb802a0d020f4c0150615079e00a834c83cb005415c4179802a05e20f1c01503c5072e00a81ca83bb00540f341d7802a11da0eac0150899074e00a822a83930054137400f802a003a0adc01502b5070600a81c080eb005403a401d802a00720c8c015032102ce00a80b280af005402b410d802a0432078c01501e1071e00a8be0836b005423941b3802a11a20d8c01505fd06be00a8ea8833b00547754019802a00620cdc01508bd066600a837c831f005413b418b802a0db20c4c015286d061e00a826c830b00547b9417d802a1f320b7c015200505b600a87d082d300547a34103802a040a0b3c0150331059600a8faa82c700547f5415f802a3fb20aec0151eb1056600a8fa882ab00547b2414f802a0d2a0a3c0151f1104ce00a8f9c825b00547254125802a4032091c0151ced047e00a8fee81a705bc069411d802a3eb4cd98e4a822700540af838d06a103fe00a8efa81f305f455b40f7802a4002075c0152015038e00a8f8a819335142b78e1681871ea443940bf802a383a05dc0151f5902ae00a8f74812f1ab404b40a7802a402204dc19b0069022600a9004810b00540d486f5033217b418a4065802a401a02ac0150f9500e600a947b03a900d600a8efe8003005400040318a524d3c1c0402f8576529200ac007002900a615d806a802b0224014819b023a00c411d801500ca06bc0cf8085011200a40cd811d00aa00c411d8015035e067c0178065006a00e47a08e451f0e3fec09d9932810b00d412c808480630224014819b0062019412c8015006a06bc244819f010b3e9472280e11c1500c60328085011200a40cd8031066e0c3c1458e6880630224014819b091200a401880890052066c00a8065010a0aac0e883cd035e067c55c95ad046102260328e2b006a378404480d51cc5022601a8de100ca38ac044825901c23b92044c0351bc2015476b80651c56021476580891e2600d46f080651c5600a478d80e31e19022695a82831da1019601a805500520994044806506f6097c01787b31dae37847658ee52e863c4451f85e1104e20bc85887fb21da416c73186d10d8e1b4c7878f13206e3c32032c32d04ca022401a805504be00bc76b8ecb2e863c44ab880648113001c014819b04be005401a803929fa12240d84065806a37840178a3f1e2100d601a8137011206bc0b18089000e00d409b81af0052019405d833480cb019401a813701360234201409b80ca40f401ac035000e13ea01ac1af01123ae404d8da91e823a9c01a80a7005e3fec032825f1f4a02247a080551f0e0cb400a803911923fe442081fb256d026e0178089035e026c7a982f31d6d026e0d7808913b2019412f800700aa02ac7938f2f01360cdc196833b1e9200541cc803911923d4485882050f25026e044806504be36440d78eb9005e00ec3e387c1013502ae04481af1d720bcc6bf80ab014f0dec3e080a68157019412f81af05e6)))) (q (q (ReplayFast.packedGroup 6 0x47206ac525023902661f7811c812b0fb408e408b83ea097a043c259004224aa03ec25b004224ba03ac58f0135018e28196e480bb18f408e4031894a047200ec27f0115004606a801101b6038470d40119b8e035c6e8400780ae01349bb90b70bf23c6400384df0e764ae429281a5028a4fec09380fb004a021c0d88284800f4ddc95c804d0bf23c640bb90b70a4a09140d2908f000e0044155803102da111c00e933904cd00c6098854f0f4a061402e401d80220aac0038131211e4ddc95c804d0bf23c640bb90b70a4a09140d28031082a615400e817d0a9e183a018d377006209cc1de81b70022001c95c8057005a05cc15f81610dd6384a018c0110556001c9bb92b9009a17e478c8177048a06942c3803102720072018c057211e01541de80110556119c0784011800e04c49bb908f009a17e478c90b70a4a0694018801102f900c6847804d0bf23c640d2803103a60b0202ec13906b100c6018825d00a900c60db98c51f49001e9bb92b9009a17e478c8177216e149403381a526ee018c84792b9009a17e478c8177216e015c845850b000e00c40b6825d08a6025404c4031a6e643cc0db81a50f4a1e8c1b095da800f4ddc85b80572116069403192b9009a17e478c8177211e0b1c1de8f632a1e00c4b1f96d706b2001c10140578082015c2fc9377216e3c6495c807d02ed015e7ca804102fe423c2fa92e11e320f7403e84170836020402e805704e605cc0c08f4e80bb4ae43d3807503d5015e0e8807300ba015cb1984b90a1600c409383a30205015e02b81d1097201cc130802d02a20554081813d0abd017695c805d050a040c4ec801f317d05fe7ca8055088e10fc13990612ce214a403e8417010205fc0db8173062e06067fb81ff204d05fe3a1826682e30dc4035416f851e043a0b4c5c10e7a07720b2c427023a05940b481ef1bf505a61fd84011bf105962138165023905560bf815482cb3ee46fe83fd1f6905560c08183056d054e1088264827b027413e827f213104ce080836281cb2b1c01080e48243127c08e4001846e0002086c13302aa04340b2411382420932084c535322a1e3a073c27300a9038e247826902120a14036861b26261c4c22840b7857609cc0dc8625048e0e1a05ac533023902ae15d97008153171c22183708017071421e81668013061c454802b02ce10f400582850156088401d80a9094a00240b881371ffd02a6054887a8157002c1428187115200ac0b386ed219656d4a8f81708017061c629801b0056059c21e800f0002002c37686e3219602d43038279008602aa05ac2a3054a0e34ab6400b830e314c00d91bd2ada061c6298167087a003c0008221039a00ec05581db0016129403f40ab84020af4115402b800600040b3843d001e07e2005c0e7212100060c38001001600ac999997924ee0654c9d402b830e000400588a90b9600ac0d6845480bb148c02e402b82ce061c000800b0056171c454865902260b8c2c78043008e2764a5580ab02a500ae2e585b7079d002e0c38c53115216fc00081e700160a8c15381df32f2543c0f0816703ce192c01580b507920cb40b780e302d253fca3e40b58cb2171c0e38283049d00ae32c87ea8017061c454800102ce171c00580b505be00ac09b820e816b079c00581870b7e059c74f82a51b1a530c00085870886172c2e380b50cb202dc09b813d063a0174b4b806b0346166c1659042816f079c00581870b7e059c74f82a51b1a00042e585c7016a02dc0c9878b06125da20c9c1b729f25a5caed400b801600d205bc001016e14b4028823d03c6168a05bc167030e00040158c530b96171c2df80b50cb202dc11e81cb29f2010cb4b831a816f00041c794f90157061c2e585c702ce16fc05a969707a100ae45484430b96171c2df80b50cb20b7c1428587115202dc119951f2d5a149c2698150801708840c381670cb20004297805d1152110c2e585c70b7e02d4050800b05c608f402880ab036e3cd41e88289052217ec13689f901c9002e0c381670cb20004297805d2b6a314c45485bf0b0e079c196800b2a3e65e481e82e5054a077c0f0802b208635f46b680db1b3d00ae0b3844300d600040f3864b0b3607c4116884110561254709802b1e9d01762c3857702a1002e2e581870b8e059c2df80b50886314c45480010b0e19640f394ab00ba002c04681cb054a0b7c0ef98f905fa4df482194a92c4a166c0c9405d8b96061c2e381670b7e02d422180010b0e16dcc7c805d0b3643241a481ea80bb0004297816703ce110c0a2937d0cb61094235805d032742840c98e128003059c221865b03ce0004c1a8275011100060c3816708863a7c0004247846e059a110c22710fa0202102ca610042091a0e6c221039907ce51c811c83df3ecc1ff8fb8830b0d84385841882c710a408e40d59bee38d406a8e6c82bb1404c71410d821a06120aac20503e60572099c163026607bc0aa42a1831e19740c3429d87d6047214bc75902490a56295811c84c7638408e40a9a19614bc09b99bb04c61d64019401b8152006a112d5c9305e045c012401b8036089415d8166800f001c178419f800e067a148c007059d058600381608513001c24b4283800e224213bc00710b509c60038a3a84df001cc98426d800e319a132c0072c850986003956684bf001c651425b800e26fa12cc0071375) (q (ReplayFast.packedGroup 6 0x2042fc804d05da0354186824500623e54aa98135004900c69bb80e32f3e06e4040811b0bf2013417680d5000e05140568031073e295a018d5a503be35a402f85bf006201ac34280e881c7026c2fc804d05da4ddc08d81b902520354186814501024ddc2fc804d05da03541228f952aa60096012810c81974ddc2bb85f9009a0bb41cf81e700d6185c7fc40c98f1e058428940c1880e138c20540b7825200b2059c325023d02b602685f9004204ac83940a7864a009a052c1d1032101d6018806a80cf068c0354005800a6052032c00503190186002827680b7001455f4027800a0192010c0b50a52061200dc005033d005e00f90ae800b0084030801b002e163c02d873b0e9a009c0e8801706a61ae4002405b8042006c00b858f0652009a010c01700c215dc291801b0b0e0084072857300ce01d4035867300b606dc125964f014e243c59496ad10322d5202dc01b002e163c0108051049a016c1a7823880eb005c03085770a46006c0e882850b3e02b405283f105761ab4a0e87e70e66030c16e83b10eae3cd403a84672bcd02b600d8002814b006c1428199002d028e0fe82a080cf03940a4801680c3028c03380a500d6006c00b8061036e351493588a11216593a052c0170036163c033802700a2028c0728d45002e006c2c7802700a206dc93588a710360744091811901f1028e010801b0495019e00d80170b1e0084030802707e20d74137829680bf143c09a811c804b5b8c85c80730239006e0658017004a006c052403d83ee06d2012c02500d6005c04082b1007a082a012c03d001e005c02f82950b0e07dc0dc80c1044208a4303813900ce028c0568201097a09ac05980a90132009411a8167030e6544049808f0af20d642af40b382161c241cd40ad807a0002051c05f007a06e40fb8221027201740608607001e005c2cd817705f6078c10085c700be00f40dc81f7044201746a281b70182181c00780a301ca0bf4ca8810132520792051c5c7070e028c0594067827201740fb80c10c0e0a5411481b90b0e5e7cbda80670606101409f80250152023c11a81e30242059c10099510f4615e4bca40a5804262e412640a18af2079a01ec0a101920aac01e8017004201440ad824d01ca02dc12082bb323601aa050c0a501424ddc02f80ad00ae038c0bb813b0365038e056801700be0a5407140ad836e032405283c5014200f401080ad016e090c12982710a3611f49ee40e3b376005a064c05f053a005c09082950222005c145942908d5029606582ab002e017c14a80a5016e006c090829d00d605f40bf849500d204d4a9d880911d6005c00d861303ee01ac24a829d02420aac2c386e10dbe19a4339868d01ca071c235815b1d3e09f42a980f3020502de15581ed0225029615581ed002e017c07f81128143005c2bb82fb078a0aac00b87e1257206dc07282bb03fa01ac0408617015a12543399647089d017e02f811b00be005c87a94ab0e7e148c2bb8db7014a074405040a5802e017c2bb85230102029417d811b1b6e0bb40e190e929f9029602f811b0576020402f801729ee06dc30d85212fe203942ba94ab078a43d4389806b09360294a7788851232238c48588fb226a47349fc87790d1a03e43b09875011502860dc81fd000208040ed96e105d9017e065801700be06dc05080810c3602dc0c083d2816f017c0db80a10102186c03680b701ca032439198fe8193005c00d8021198e0952050c0b701ca017c0db80170042028400d82c5019204040718fbf04a9038e290814d278903260dc82fd0502089c0c781670122530a050c0b700be039406481011a8a06e414080a0819306dc6a2872300d6185424d8575029a5e14064889d1146229c27a84f1214e221440d817522ea1dfa050c1b701ca1c8c07580a113f2079205bc05f036e005c01080b7010201b466381330036038c12a413380d60be46a240b780be06dc0a6801703fa003c03d806b1a8a202c099890080f715e413980e702d20d9405b837080bf005c02f815b01c9017e0d4802103de06e40fe800119e2017c16183e280bf005c028802104be07f40dc80010f66053402f80f908b61a14480810100f507be040806d002e331c0898149803605220f5c051011503fe00d812100d6125407f4111a85211b2065c03d040900fe00d806a807b005c0ca803f0d82225c22a991d250e0344143803d0776044201fc01700d6065415d800f022214bc217812927b21154c8e928701960a4c1128e9f00fe00fc00a41ad8b6a16e40bc4141803e03e2088c12927b202d4088982f0282045c05881ad08a5044609493d9016a01e40398111004906a6010821683170aec13981a90315079622d80f8824b1c940924017802e008411841998b1e016a0a1c0470331049e0a8806a813f1bb40f2809f2a15044608881270285079e018826283c700040dc96ce80b3016403f41dd82aa46aa0e9c1fd0415072e162806a838f0a7423840a9823a58dc0be40758b9602a200bc01700e901fe1fb807e83630fdc257419387ee0f520c2c3f707b5060e1fb83d683030fdc323411d885604720bfc423023905f6212811c82ef105408e4173882e04720b6c41102390586206811c82a318ec08e413d8c6e047209cc635023904c6313811c81f7104c08e40f18c620472070c41d0239035e210811c80e701cc08e407980f2) (ReplayFast.packedGroup 6 0x163c005806122fe0394082804901ba035404880b10076088c146828f003a0924016402180161c9407281010195004628f800b02a61df2006c1cb024e00f2005c029001e019c005804d039e0f3c06983f1018a00cc07981c5005e65e405885e9001a0082005c09b144e00fc0058577010a000417d83f0801700d401f80c3144e131c014858b0a5e004403a859b010a0fc4005805700b23d8c12881b901c200bc040948500da04d405f4057846a0fc4014800f051a0ebc01980f3005e02c402b93ec80b3003c0e68057013e08ba005c03f00ce030c29780110b3600a4035808507e201440058755014600a4007803f018614bc008859b010a1eac1f8800b067201d40dc81c3010201b402c801300fe02fa02cca27098e00a42c584f7016202ac02c810e810b030c014800f144e1f9c3b880a70112059c0428019008a024c058408980ce030c51387e70ee200a400780a7005e131c2c5809d046e08d42af831101ce02242f485ed03d10046014800f144e167c04b80110a9644dc053402b828200a401540e183820382080d737011502ee01480ba81ff0a540bf401b8d82006a00bc6c1002d0086196802080d7062c035407b80f601aa029c6c100a503f636084ac81f30cb4a7040f3835a01aa04fc09f00d50286050806a805700ac03540ab815601aa005c00b00d50026035800901f103ae0a5806a8007000c03540e981f206ec0354085810a01aa04bc09700d5030e061806a81cf0cb407e40e381ce01aa017c02f00d503860bc806a81bf03e423d806a81bb075403540db89de03e206cc35d00d503560e4806a80cb1b040324061865a0182069c8d700d503468ad80f8819703e410a806a816f067407c40afa37a03e2056c0af01f1029e1d6806a81470cb41e84089865a51ca033c06b283a03e202bc36b00d5013e71d80f8809b46a403540478c7201aa020c62500d500ce21e806a80470cb411e401f843608740c7401ba90a013a00bc3b30c061902000c001057601ac24a80150111004637d806a800300540008067002a1bec000c01103c2005405180070002005c00d8f9507ba12e40118033034e080400f80410a160572020c4b903c2359c880401b802e0054051801103c2001c00083dd05da12e4098813d0082069c1d9806b06d2006c1d540419f2a0044019c007037d005e0088015000e010400b40238022001c7ca823e802f008c0df40118022020400380171f2a087a00bc011002e0a8c00a80d304ae001c111801501461bec02b82a0803f1c143868038802f00440408007002e088c00a80a300660a4c00f80d9008e0bb40a883968067061ca8782a4803f095c14980d8802f0054051804105da07da008c0150146001c0008023003e0a340b382ed0022038402b86fb0d09004600380150046007c0088299051a00540038017219600b406e4023808e01040c3828f01b1007e05381a7002a028c00380010102076c0ec8033009a08d400f802307ba06bc08a8284809b54341534033800e00040d381db03b2063c0c38235003e008c62f8033035e0a12019c3012b65008e01981ab2e7e0c4a008c0a7034e00540518007000202040ed82010022008c38380ac80470a641468187008e028c17681c7002e069c0ed8201097a1634011804c815b069c0ed82010e1e00e2008c007016e02b40238041002102b60ec8007015900460c3828f002102b60d3812f02aa02b205bc0c5046a0a9a056c1a707f20a3c0588186814f069c00a80a3000e00041ba80ad0102076c0538061057a075a056c0ad03b60202056c375034e0054051800700020804053808103b20a0c00f814f057a0b640a18186814f0ce406f40a38be217ac069405f83fa0882026c0470162023cbca40318236135414281091e69008e26784d1006500860f4835b0e1a0b8200ecedf1bba036c72e401782ce56d40c34015802e001c00a817702e6088200bc1b3002a05dc0b980070275005600b8015006a00b400e804700a6238415d80d1021d007600a802300a5005e01a8007008204dc00b8021006617d4b6d810304fa01040038015006a04dc01985f5002e5b6c081802103a200b401881b104f60072018c0410047005c15d8021800e009200bc5f105d900560038021004a005400380210be20bb40c9800d008e012c0c390f52fe20a1400b89d880430084035801508ea0f1415580310cd217c417681930096492c87a81b70e26008a018c015006201542fa82ec806301040fe823b0101008600a800704e60aec0124015800e00840358031004a10f437682ed008e010400a816f044500c60108028804b063c0b380472a15008e30a94ef064d008607286c10042066c00385f105da011c05140218102186403680bf1f2a0f4a00dcdbb1b421b346de400780460e7c0118025219e17e402682ed0042006c84780070f1606da003c025219e17e40268021000e039417680230036423c0928284803707dc14281450a221e4400d83a68047009486785f9009a0bb40fb8031036e01743c5908f004500c601a8025219e17e402682ed03ee001c072828500421c940138321016e057c8478144804b00d49bb80310bf2013417680d5004a00b408d8129028900969bb89c9036e06e4040802504ba0b1c7ca9553057601ac30b928d204e11148194031837202049bb811b29ee06dc05380ca804b4ddc071979f0372))) (q (q (ReplayFast.packedGroup 5 0x3f047a78e13042606847bd402582ae016a00ec035005a04a40038321050a46440dc829b004262dc45d8883008a0074012811d10ee00440c18005202d009601098b71186202445d88830a3e00ac03481f701de00440268449081500761ef805f00d201040fb400785360084c5b88bd11ca0114015803b06ea0154309801103ee07ec00380010d1a007433481fd00490156c5b88bd11ca22ec463851f0086003c3c0877b0cd21a343b087630e261fb402a803e808b07f40248047053a00d40168015016a07dc0b1861300560a6c01081290b1a014c0db98b7117a2394007868d018e147c021866900ae0114142405783724644058818e80971a3435e84eb0115006e024801a8063012c00393390062060a029c53500ba07dc9bc801b023a07ec2868503211e032200dc047002a0a740f940038036000a026d8fd0005005e00b80028093014c001404781fa000a022c16b0005010e0cb800280831dfc001403f80ca000a01ec441000500ee164800280734f540014037b236000a019d2e9000500beb05800280570acc00140298d26000a011c6730005008624e8002803b1b7400140198c32000a009c49b0005004630a8002801f1b7c001400d8dc2000a005c495000500260c4873502620642001c02700060394006829b0052003c06d80d90142002406a80dd046a22a405894c300860f94040807b050a03e44ec400981b21e8c07180eb036e0414014800f0bee00dc0b88041255e0202001c0090006002c03080f6801300240068082801300d4001800b032a008a001c00301020ab405d40038282000c3d98029001a002414d40038052003c00581bd037203a41428003036e022c0379628801b629445c9165001a06dc07580e50016022c3cb801d00220694c2b86690052050400c88a9008a02c4009808f011a00841ba806f016e0d7c0e280e880430074005800d036e03ac072808b02821e5cc5288b922ca615c33785670f72177445b9177010e01f49eb87d9055a1d943b38081210a22c40238146803b00340db80eb01ca002c0308799011662948b493d7116e1c4c1569177010214d43ec80472261004600681b701d6039400887990016018404598a522d24f5c07a88b70e260aacc2b885f007219a4166833102cd0046006802b036d0036008832501020c84142800b0116629445c9087037200340ab805b2572046c072831d0e26226a008c011140e23f2008c51f0016004430981530f01004600e8011005200847d28713055a02040dc82850e4a1cacb9b80e501be15ec02d40218016022a00ec0110e26147c2c78021050a007404d80290282061c454800f025205ec056401d8052) (ReplayFast.packedGroup 4 0x3b48d580ee800700d40038081064a06dc29a831f050a074401681290b1a0a6c010802b002201a409b8017001e02f42b281071172230c8b2880901da02e46dc85f300061e3c389874501a246240724003800603ea007c0210a1a1dac04598a5118622f440488e501da003c05c868d005211c4089401780d214d40108047009205b406b8107118622f440488e501da003c05c868d2e1a081a008c035000e020419281b70a6a0c7c14281d1005a04a42c6829b004200ac0a28229022e046c08388b7117a2394007868d0022011c024801b053a033403180f12e1a005c28940118102384c03680a9053a02641e1839306ea022c01c8112800f0a6c01080070a2a14d405a852905a206dc45c908700220c8414281b90049004629a81b7016a004414d8021005600ec1ba8054800f001c0db8035005a04a42c68053003a0514018829b2a4e22f4472851d008a0084015801f0c26010c007866902b20864020401f806a001c0db8045003a00b4094858d00a60514018802b03fa059200ec29b006a00b4094858d000e06dc0299527118620248fd8021005601a4038807701da03bc0e881dc800f011401a802d05360084015851f316e230c45e880911ca001c1908285003a184c021800f0cd201340349263003d01360949191037221dcb1b80419e96)) (q (ReplayFast.packedGroup 3 0x20400a81d1063e0a14001800701ca0144297802b009e022c01b811302420a7400b88df00960004067807902f9005e0118033001a1a34309800101fd005600380e50013000c028802b074a21b48b2803d0115001e001808102b6581c1428015063e07442bc852f002e001c0368e0a800f001c00480f102620832003c00702c5005e0e8913d0af214bc2c38135025a36a414f87410e6a0642008c02b03a5003e01783792cb5001e8aa80950e821cd40524003823e001c040829b00420c940db80030c260824007801b1c25003e00380810006082400c803503a200b4094829b004200ac03c807302aa041c46191fb1012) (ReplayFast.packedGroup 2 0x9c0008011000500060008081016606da000c081000e000407280030056004c00c8009050a01b40024009863e0022002c7e1000a0304011888311c60032000c003000e03940158001001602bc102400b801e07aa000c00701ca000c2b880510056000497d879906ee00fc8c540018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42414 : (runProg 6 (evenMask 217) (s42414,get4 s42414 0) p42414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h38 h64 h76 h78 h87 h91 h92 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1005,Z4544,Z1005,Z1005⟩,⟨Z1856,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z6829 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3653,Z194,Z194⟩,⟨(R u87 Z1179 87),(R Z5081 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2055,Z5652,Z2055,Z2055⟩,⟨Z2775,(R (R Z7162 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1339,(R Z5179 u78 78),Z1339,Z1339⟩,⟨(R u107 Z2230 107),Z5750,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2908 49),(R Z7372 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z752,Z4299,Z752,Z752⟩,⟨(R u87 Z1600 87),Z5271,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6248 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3077 u64 64),Z7573,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R (R Z7832 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1037 u92 92),Z4588,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1882,(R Z5474 u22 22),Z1882,Z1882⟩,⟨Z2651,Z6905,Z2651,Z2651⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R u87 Z1195 87),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2081,(R (R Z5670 u27 27) u91 91),Z2081,Z2081⟩,⟨Z2816,(R (R Z7247 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z512,(R Z4124 u78 78),Z512,Z512⟩,⟨Z1426,Z5199,Z1426,Z1426⟩,⟨(R u43 Z2250 43),Z5775,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2957,Z7407,Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4442,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5301,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2483,(R (R Z6492 u64 64) u128 128),Z2483,Z2483⟩,⟨(R u109 Z3134 109),(R Z7647 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1083 87),Z4700,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u38 Z1955 38),(R Z5503 u22 22),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2676,(R Z6993 u92 92),Z2676,Z2676⟩⟩,⟨⟨(R u8 Z307 8),Z3763,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u87 Z1236 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2155,(R (R Z5695 u27 27) u91 91),Z2155,Z2155⟩,⟨Z2840,(R (R Z7297 u16 16) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z613 76),(R Z4162 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1496,(R (R Z5235 u27 27) u91 91),Z1496,Z1496⟩,⟨(R u45 Z2311 45),Z5814,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2983,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z924,(R (R Z4476 u27 27) u91 91),Z924,Z924⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5357 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6715 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3191,(R (R Z7677 u64 64) u128 128),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1136,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1136,Z1136⟩,⟨Z2022,Z5605,Z2022,Z2022⟩,⟨(R u113 Z2719 113),(R Z7065 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3827,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1305,(R Z5151 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2210 43),Z5713,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2866 u64 64),(R Z7337 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4214,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1554,(R (R Z5253 u27 27) u91 91),Z1554,Z1554⟩,⟨Z2329,Z5867,Z2329,Z2329⟩,⟨Z2999,(R Z7513 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z989,(R (R Z4506 u27 27) u91 91),Z989,Z989⟩,⟨(R u43 Z1789 43),Z5403,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3250,Z7718,Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1009,Z4562,Z1009,Z1009⟩,⟨Z1862,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z6846 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3660,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1183 87),(R Z5085 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2059 8),(R (R Z5657 u27 27) u91 91),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2784 u102 102),(R Z7180 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨Z1343,(R Z5184 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2236 107),Z5756,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z772,(R Z4326 u22 22),Z772,Z772⟩,⟨(R u87 Z1607 87),Z5275,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3099 u128 128),(R Z7600 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7837,(R u1 Z37 1)⟩,⟨Z1042,Z4612,Z1042,Z1042⟩,⟨Z1887,(R Z5478 u22 22),Z1887,Z1887⟩,⟨Z2663,(R Z6930 u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z258 8),Z3716,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u87 Z1199 87),(R Z5120 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R Z5676 u27 27) u91 91),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u87 Z2820 87),(R Z7257 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4138 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1437 u12 12) u27 27),Z5206,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5779,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2961,(R Z7424 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4450,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1654,Z5310,Z1654,Z1654⟩,⟨(R u49 Z2490 49),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3143 109),(R Z7654 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z4706,Z1124,Z1124⟩,⟨(R u38 Z1962 38),(R (R Z5588 u27 27) u91 91),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2680,(R Z7007 u30 30),Z2680,Z2680⟩⟩,⟨⟨(R u87 Z342 87),Z3769,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1245,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1245,Z1245⟩,⟨Z2178,(R (R Z5699 u27 27) u91 91),Z2178,Z2178⟩,⟨Z2846,(R Z7302 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4174 u78 78),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1504,Z5240,Z1504,Z1504⟩,⟨(R u109 Z2315 109),Z5843,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,(R (R Z7467 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z931,(R (R Z4489 u27 27) u91 91),Z931,Z931⟩,⟨(R u38 Z1743 38),(R (R Z5361 u27 27) u91 91),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u113 Z2516 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3205 u128 128),Z7682,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨Z1140,(R Z5066 u78 78),Z1140,Z1140⟩,⟨Z2041,Z5613,Z2041,Z2041⟩,⟨Z2734,Z7107,Z2734,Z2734⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3831,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1310,(R Z5155 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2216 43),Z5722,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2873,(R Z7345 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z693 u16 16),Z4232,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1563,(R (R Z5257 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u45 Z2333 45),Z5984,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3028 107),(R Z7526 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z993,(R (R Z4510 u27 27) u91 91),Z993,Z993⟩,⟨(R u43 Z1802 43),Z5413,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3260 u128 128),(R (R Z7734 u30 30) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R (R Z7802 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1021,Z4575,Z1021,Z1021⟩,⟨Z1870,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3677,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1187 87),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u38 Z2063 38),(R (R Z5661 u27 27) u91 91),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2793,(R (R Z7201 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u76 Z488 76),Z3879,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1353,(R Z5188 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2240 107),Z5760,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z776,(R Z4360 u22 22),Z776,Z776⟩,⟨Z1614,Z5282,Z1614,Z1614⟩,⟨(R Z2456 u64 64),(R (R Z6346 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7632 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7843,(R u1 Z41 1)⟩,⟨(R Z1068 u23 23),Z4673,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z5493 u22 22),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2668,(R (R Z6970 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3739,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u8 Z1220 8),(R Z5124 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z5687 u27 27) u91 91),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2827,(R (R Z7277 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1487 u30 30),(R Z5211 u22 22),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2276 107),Z5784,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2966,(R Z7435 u30 30),Z2966,Z2966⟩⟩,⟨⟨(R Z905 u22 22),Z4462,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5340 u27 27) u91 91),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2499 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3151 109),(R (R Z7666 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z4716,Z1128,Z1128⟩,⟨(R u38 Z1967 38),(R (R Z5593 u27 27) u91 91),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u49 Z2688 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3794,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1278 u27 27),(R Z5142 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2199,(R (R Z5703 u27 27) u91 91),Z2199,Z2199⟩,⟨Z2853,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u45 Z627 45),(R Z4188 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1516,Z5244,Z1516,Z1516⟩,⟨(R u109 Z2321 109),Z5853,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2991,(R (R Z7482 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z4496 u27 27) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1772,Z5373,Z1772,Z1772⟩,⟨(R u113 Z2520 113),Z6740,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3209,(R (R Z7688 u30 30) u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3617,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1144,(R Z5070 u78 78),Z1144,Z1144⟩,⟨Z2047,Z5623,Z2047,Z2047⟩,⟨Z2745,(R (R Z7117 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨Z1317,(R Z5161 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2222 43),Z5739,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2882,(R (R Z7354 u16 16) u92 92),Z2882,Z2882⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4243,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1570 u78 78),Z5262,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z6038 u16 16),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u107 Z3042 107),(R Z7531 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z997,Z4516,Z997,Z997⟩,⟨(R u107 Z1827 107),(R Z5432 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3317,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,Z7819,(R u65 Z27 65)⟩,⟨Z1028,Z4583,Z1028,Z1028⟩,⟨Z1877,(R Z5459 u22 22),Z1877,Z1877⟩,⟨Z2647,Z6889,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1191 87),(R (R Z5097 u22 22) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2067 8),(R (R Z5666 u27 27) u91 91),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2809 u23 23),Z7236,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u76 Z500 76),Z3883,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1357 u92 92),(R Z5192 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2244 43),Z5771,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2950,Z7400,Z2950,Z2950⟩⟩,⟨⟨(R u76 Z822 76),Z4426,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1630,Z5297,Z1630,Z1630⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6454 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3115 45),Z7641,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R (R Z7850 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1076,Z4680,Z1076,Z1076⟩,⟨(R u109 Z1936 109),(R Z5498 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2672,Z6976,Z2672,Z2672⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨(R u87 Z1229 87),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5691 u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2831 87),(R (R Z7292 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4150 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1491 u30 30),(R Z5217 u22 22),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2300 45),Z5788,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2976,(R Z7447 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z920,(R (R Z4472 u27 27) u91 91),Z920,Z920⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5352 u27 27) u91 91),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7673,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,Z4732,Z1132,Z1132⟩,⟨Z2017,(R (R Z5597 u27 27) u91 91),Z2017,Z2017⟩,⟨(R u113 Z2712 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3818,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1299,(R Z5146 u78 78),Z1299,Z1299⟩,⟨Z2203,(R (R Z5707 u27 27) u91 91),Z2203,Z2203⟩,⟨(R Z2862 u64 64),(R Z7332 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4206 u27 27) u91 91),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1547,(R (R Z5248 u27 27) u91 91),Z1547,Z1547⟩,⟨(R u109 Z2325 109),Z5858,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2995,(R Z7503 u30 30),Z2995,Z2995⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4500 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1780 u102 102),Z5378,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2525 49),Z6762,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),(R Z7700 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3635,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1175 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u38 Z2051 38),Z5646,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2764,(R (R Z7151 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R Z5174 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2226 107),Z5743,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2890 u128 128),(R (R Z7362 u16 16) u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4250,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,Z5266,Z1576,Z1576⟩,⟨(R u109 Z2358 109),(R (R Z6099 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3073 u64 64),(R (R Z7551 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1001,Z4534,Z1001,Z1001⟩,⟨Z1840,(R Z5438 u22 22),Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6822,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3326,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1006,Z4548,Z1006,Z1006⟩,⟨Z1858,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6837,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3654,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1180 87),(R Z5082 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2056 8),(R (R Z5653 u27 27) u91 91),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2778,(R (R Z7166 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,⟨Z1340,(R Z5181 u78 78),Z1340,Z1340⟩,⟨(R u107 Z2232 107),Z5751,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2916,(R Z7373 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z753,Z4312,Z753,Z753⟩,⟨Z1601,Z5272,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6266 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3078 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7833,(R u65 Z32 65)⟩,⟨Z1038,Z4596,Z1038,Z1038⟩,⟨Z1884,(R Z5475 u22 22),Z1884,Z1884⟩,⟨Z2659,(R (R Z6916 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u8 Z249 8),Z3712,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u87 Z1196 87),(R Z5116 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2083,(R (R Z5671 u27 27) u91 91),Z2083,Z2083⟩,⟨(R u87 Z2817 87),(R (R Z7248 u30 30) u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4126 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1428,Z5203,Z1428,Z1428⟩,⟨(R u107 Z2269 107),Z5776,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2958,Z7408,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4446,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5302,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2484 u128 128),(R (R Z6530 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3137 109),(R Z7650 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1093,Z4701,Z1093,Z1093⟩,⟨(R u38 Z1956 38),(R Z5505 u22 22),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2677,(R Z6995 u92 92),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z309 8),Z3764,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1238,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1238,Z1238⟩,⟨Z2175,(R (R Z5696 u27 27) u91 91),Z2175,Z2175⟩,⟨Z2841,(R (R Z7298 u16 16) u30 30),Z2841,Z2841⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4166 u78 78),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1497,Z5236,Z1497,Z1497⟩,⟨(R u45 Z2312 45),Z5816,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2984,(R Z7453 u30 30),Z2984,Z2984⟩⟩,⟨⟨Z926,(R (R Z4480 u27 27) u91 91),Z926,Z926⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5358 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z6719,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3201,Z7678,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1137,(R Z5062 u78 78),Z1137,Z1137⟩,⟨Z2029,Z5608,Z2029,Z2029⟩,⟨(R u113 Z2720 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3828,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1306 u91 91),(R Z5152 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2212 43),Z5714,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2867,(R Z7338 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u109 Z664 109),Z4216,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1556,(R (R Z5254 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u45 Z2330 45),Z5868,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3005 43),Z7516,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z990,(R (R Z4507 u27 27) u91 91),Z990,Z990⟩,⟨(R u43 Z1792 43),Z5408,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2530 49),Z6779,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3252,(R (R Z7729 u64 64) u128 128),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1016,Z4566,Z1016,Z1016⟩,⟨Z1863,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3671,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1184 87),(R Z5086 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u38 Z2060 38),(R (R Z5658 u27 27) u91 91),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R Z2786 u102 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z480 u12 12),Z3876,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1350,(R Z5185 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2237 107),Z5757,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2930 113),(R Z7385 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z773,(R Z4350 u22 22),Z773,Z773⟩,⟨Z1608,Z5276,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6304,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R (R Z7839 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R (R Z1063 u22 22) u23 23),Z4616,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1888,(R Z5480 u22 22),Z1888,Z1888⟩,⟨Z2664,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u38 (R u8 Z260 8) 38),Z3733,(R u38 (R u8 Z260 8) 38),(R u38 (R u8 Z260 8) 38)⟩,⟨Z1201,(R Z5121 u78 78),Z1201,Z1201⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z5677 u27 27) u91 91),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2821,(R Z7263 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1439 u12 12),Z5207,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u107 Z2273 107),Z5780,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2962,Z7428,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4451,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,Z5311,Z1659,Z1659⟩,⟨(R u49 Z2491 49),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3145 109),(R Z7655 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z4708,Z1125,Z1125⟩,⟨(R u38 Z1964 38),(R (R Z5589 u27 27) u91 91),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2681,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z343 87),Z3773,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1253 u72 72),(R Z5138 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2180,(R (R Z5700 u27 27) u91 91),Z2180,Z2180⟩,⟨Z2847,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z618,(R Z4176 u78 78),Z618,Z618⟩,⟨Z1513,Z5241,Z1513,Z1513⟩,⟨(R u109 Z2316 109),Z5845,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2988,Z7468,Z2988,Z2988⟩⟩,⟨⟨Z932,(R (R Z4490 u27 27) u91 91),Z932,Z932⟩,⟨(R u38 Z1744 38),(R (R Z5362 u27 27) u91 91),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R u113 Z2517 113),(R Z6732 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u128 128),(R (R Z7684 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3614,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1141,(R Z5067 u78 78),Z1141,Z1141⟩,⟨Z2043,Z5614,Z2043,Z2043⟩,⟨Z2736,(R Z7109 u30 30),Z2736,Z2736⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3832,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1311,(R Z5156 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2217 43),Z5732,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2876,(R Z7347 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4236,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1566 u78 78),Z5258,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z5992 u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u107 Z3031 107),(R Z7527 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z994,(R (R Z4511 u27 27) u91 91),Z994,Z994⟩,⟨(R u107 Z1815 107),Z5414,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z6794,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3261 u128 128),(R (R Z7736 u30 30) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R (R Z7807 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1022,Z4576,Z1022,Z1022⟩,⟨Z1873,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1873,Z1873⟩,⟨Z2628,(R (R Z6873 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1188 87),(R (R Z5093 u22 22) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u38 (R u8 Z2064 8) 38),(R (R Z5662 u27 27) u91 91),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,⟨Z2795,(R (R Z7226 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u76 Z489 76),Z3880,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1354 u92 92),(R Z5189 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2241 107),Z5768,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z809 76),(R Z4366 u22 22),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u87 Z1618 87),Z5283,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2457 u16 16),(R (R Z6348 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7633 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R (R Z7845 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u87 Z1070 87),Z4674,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 (R u38 Z1899 38) 45),(R Z5494 u22 22),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨Z2669,(R Z6973 u30 30),Z2669,Z2669⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3741,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u8 Z1221 8),(R Z5125 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5688 u27 27) u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2828 87),(R (R Z7282 u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4146 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1488 u30 30),(R Z5212 u22 22),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5785,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2972,Z7438,Z2972,Z2972⟩⟩,⟨⟨(R Z906 u22 22),Z4464,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5342,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2505 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,Z7667,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,Z4720,Z1129,Z1129⟩,⟨(R u38 Z1968 38),(R (R Z5594 u27 27) u91 91),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u49 Z2694 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3795,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1286,(R Z5143 u78 78),Z1286,Z1286⟩,⟨Z2200,(R (R Z5704 u27 27) u91 91),Z2200,Z2200⟩,⟨Z2856,(R Z7324 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u45 Z628 45),(R Z4196 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1517,Z5245,Z1517,Z1517⟩,⟨(R u109 Z2322 109),Z5854,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2992,(R (R Z7485 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z4497 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1777,Z5375,Z1777,Z1777⟩,⟨(R u113 Z2521 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3210 u128 128),(R Z7691 u92 92),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3618,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1145,(R Z5071 u78 78),Z1145,Z1145⟩,⟨Z2048,Z5638,Z2048,Z2048⟩,⟨(R u38 Z2748 38),(R Z7129 u92 92),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u1 Z408 1),Z3858,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R Z5163 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2223 43),Z5740,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,(R (R Z7356 u16 16) u92 92),Z2885,Z2885⟩⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨(R Z1571 u78 78),Z5263,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z6040 u16 16),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R Z3047 u91 91),(R Z7534 u30 30),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z998,Z4520,Z998,Z998⟩,⟨(R u107 Z1828 107),(R Z5434 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z6819 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3321,(R Z7748 u92 92),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R (R Z7822 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1031,Z4585,Z1031,Z1031⟩,⟨Z1878,(R Z5460 u22 22),Z1878,Z1878⟩,⟨Z2648,Z6893,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z237 65),Z3688,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1192 87),(R (R Z5098 u22 22) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u8 Z2068 8),(R (R Z5667 u27 27) u91 91),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2810 u23 23),(R (R Z7237 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u76 Z501 76),Z3884,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1358,(R (R Z5196 u27 27) u91 91),Z1358,Z1358⟩,⟨(R u43 Z2245 43),Z5772,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2952,(R Z7401 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4429,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5298,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2476,(R Z6456 u92 92),Z2476,Z2476⟩,⟨(R u45 Z3117 45),(R (R Z7642 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R (R Z7851 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1077,Z4688,Z1077,Z1077⟩,⟨(R Z1939 u102 102),(R Z5499 u22 22),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2673,Z6980,Z2673,Z2673⟩⟩,⟨⟨(R u8 Z302 8),Z3760,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u87 Z1231 87),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5692 u27 27) u91 91),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2832 87),(R Z7293 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4151 u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1493,(R Z5218 u22 22),Z1493,Z1493⟩,⟨(R u45 Z2301 45),Z5798,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2978,(R Z7448 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z921,(R (R Z4473 u27 27) u91 91),Z921,Z921⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5353 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7674,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3583,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,(R Z5057 u78 78),Z1133,Z1133⟩,⟨Z2018,Z5598,Z2018,Z2018⟩,⟨(R u113 Z2713 113),(R Z7056 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3823,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1301 u91 91),(R Z5147 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2204,Z5708,Z2204,Z2204⟩,⟨Z2863,(R (R Z7333 u16 16) u92 92),Z2863,Z2863⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4208 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1549,(R (R Z5249 u27 27) u91 91),Z1549,Z1549⟩,⟨(R u109 Z2326 109),Z5859,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2996,Z7506,Z2996,Z2996⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4502 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1781,Z5379,Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R Z6767 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),(R Z7703 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z183,Z3637,Z183,Z183⟩,⟨(R u87 Z1176 87),(R Z5077 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u38 Z2052 38),Z5647,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2769,Z7152,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z3862,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1329 u30 30),(R Z5175 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2227 107),Z5744,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2891 u128 128),(R (R Z7364 u16 16) u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4252,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,Z5267,Z1582,Z1582⟩,⟨(R u109 Z2361 109),(R Z6108 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3074 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1002,Z4536,Z1002,Z1002⟩,⟨Z1849,(R Z5439 u22 22),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6823,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3328,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3394,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1007,Z4554,Z1007,Z1007⟩,⟨Z1859,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3656,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1181 87),(R Z5083 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2057,(R (R Z5654 u27 27) u91 91),Z2057,Z2057⟩,⟨(R Z2781 u102 102),(R (R Z7169 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z476,Z3873,Z476,Z476⟩,⟨Z1341,(R Z5182 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z5754,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z755,(R (R (R Z4322 u22 22) u27 27) u91 91),Z755,Z755⟩,⟨Z1602,Z5273,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6270 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3080,(R (R Z7587 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7834,(R u65 Z34 65)⟩,⟨(R Z1040 u92 92),Z4604,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1885,(R Z5476 u22 22),Z1885,Z1885⟩,⟨Z2661,(R Z6920 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u38 (R u8 Z251 8) 38),Z3713,(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨(R u87 Z1197 87),(R Z5117 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2092,(R (R Z5673 u27 27) u91 91),Z2092,Z2092⟩,⟨Z2818,(R Z7251 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z530 43),(R Z4128 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1431,Z5204,Z1431,Z1431⟩,⟨(R u107 Z2270 107),Z5777,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2959,(R (R Z7410 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4448,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5307,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2485 u128 128),(R (R Z6532 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3139 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1122,Z4703,Z1122,Z1122⟩,⟨(R u38 Z1959 38),(R Z5507 u22 22),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2678,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u87 Z340 87),Z3765,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1240,(R (R (R Z5135 u27 27) u78 78) u91 91),Z1240,Z1240⟩,⟨Z2176,(R (R Z5697 u27 27) u91 91),Z2176,Z2176⟩,⟨Z2843,(R Z7299 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z4168 u78 78),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1498,Z5237,Z1498,Z1498⟩,⟨(R u109 Z2313 109),Z5839,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,(R Z7459 u30 30),Z2985,Z2985⟩⟩,⟨⟨Z927,(R (R Z4486 u27 27) u91 91),Z927,Z927⟩,⟨Z1731,(R (R Z5359 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2514 113),(R Z6722 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3202,Z7679,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,(R Z5063 u78 78),Z1138,Z1138⟩,⟨Z2032,Z5610,Z2032,Z2032⟩,⟨(R u113 Z2726 113),Z7070,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3829,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1307,(R Z5153 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2213 43),Z5715,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z665 u78 78),Z4220,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1558,(R (R Z5255 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u45 (R u38 Z2331 38) 45),Z5872,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R u43 Z3011 43),(R (R Z7522 u30 30) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z991,(R (R Z4508 u27 27) u91 91),Z991,Z991⟩,⟨(R u43 Z1793 43),Z5409,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2532 49),Z6781,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3255,(R (R Z7732 u64 64) u128 128),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1018,Z4568,Z1018,Z1018⟩,⟨Z1866,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R Z6850 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1185 87),(R Z5087 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u38 Z2061 38),(R (R Z5659 u27 27) u91 91),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2787,(R Z7193 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R Z481 u12 12),Z3877,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1351,(R Z5186 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2238 107),Z5758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z774,(R Z4352 u22 22),Z774,Z774⟩,⟨(R u87 Z1612 87),Z5278,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7622 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,(R (R Z7841 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4620,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1889,(R Z5490 u22 22),Z1889,Z1889⟩,⟨Z2665,(R (R Z6945 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z3735,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R u8 Z1218 8),(R Z5122 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z5678 u27 27) u91 91),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R u87 Z2822 87),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1466,(R Z5209 u22 22),Z1466,Z1466⟩,⟨(R u107 Z2274 107),Z5781,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2963,Z7429,Z2963,Z2963⟩⟩,⟨⟨Z883,Z4458,Z883,Z883⟩,⟨Z1665,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1665,Z1665⟩,⟨(R u49 Z2495 49),(R Z6570 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3147 109),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3553,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,Z4710,Z1126,Z1126⟩,⟨(R u38 Z1965 38),(R (R Z5591 u27 27) u91 91),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u49 Z2682 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z344,Z3774,Z344,Z344⟩,⟨Z1254,(R Z5139 u78 78),Z1254,Z1254⟩,⟨Z2197,(R (R Z5701 u27 27) u91 91),Z2197,Z2197⟩,⟨Z2850,(R (R Z7310 u16 16) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u45 Z622 45),(R Z4180 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1514,Z5242,Z1514,Z1514⟩,⟨(R u109 Z2317 109),Z5846,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,Z7475,Z2989,Z2989⟩⟩,⟨⟨Z933,(R (R Z4492 u27 27) u91 91),Z933,Z933⟩,⟨Z1755,Z5363,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6736,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u128 128),(R (R Z7686 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3615,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1142,(R Z5068 u78 78),Z1142,Z1142⟩,⟨Z2044,Z5615,Z2044,Z2044⟩,⟨(R u38 Z2737 38),Z7110,(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3833,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1315,(R Z5158 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2218 43),Z5735,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2878,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4240,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1568 u78 78),Z5259,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2335 45),(R (R Z6026 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3033 107),(R Z7528 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z995,(R (R Z4512 u27 27) u91 91),Z995,Z995⟩,⟨(R u107 Z1818 107),Z5415,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R Z6796 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3262 u128 128),(R (R Z7739 u30 30) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R (R Z7817 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1025,Z4581,Z1025,Z1025⟩,⟨Z1875,(R Z5455 u22 22),Z1875,Z1875⟩,⟨Z2645,(R (R Z6877 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z231 65),Z3682,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1189 87),(R (R Z5095 u22 22) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u38 (R u8 Z2065 8) 38),(R (R Z5663 u27 27) u91 91),(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,⟨Z2801,Z7227,Z2801,Z2801⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨(R Z1355 u92 92),(R Z5190 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2242,Z5769,Z2242,Z2242⟩,⟨Z2947,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4422 u27 27) u91 91),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R Z1621 u91 91),Z5284,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6378,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3105,(R Z7634 u30 30),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R (R Z7847 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u87 Z1071 87),Z4675,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1930 109),(R Z5495 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z6974,Z2670,Z2670⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3756,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5126 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5689 u27 27) u91 91),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2829 87),(R (R Z7286 u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4148 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1489 u30 30),(R Z5213 u22 22),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5786,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2973,(R (R Z7443 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z907,Z4466,Z907,Z907⟩,⟨(R Z1675 u128 128),Z5347,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2506 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3179 u64 64),Z7668,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1130,Z4724,Z1130,Z1130⟩,⟨(R u38 Z1969 38),(R (R Z5595 u27 27) u91 91),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u49 Z2700 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3800,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1287,(R Z5144 u78 78),Z1287,Z1287⟩,⟨Z2201,(R (R Z5705 u27 27) u91 91),Z2201,Z2201⟩,⟨Z2859,(R Z7326 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u45 Z634 45),Z4202,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,Z5246,Z1518,Z1518⟩,⟨(R u109 Z2323 109),Z5855,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2993,(R (R Z7488 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4498 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1778 u102 102),Z5376,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2523 49),Z6753,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z177,Z3619,Z177,Z177⟩,⟨Z1146,(R Z5072 u78 78),Z1146,Z1146⟩,⟨Z2049,Z5644,Z2049,Z2049⟩,⟨(R Z2756 u22 22),(R Z7139 u30 30),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3859,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,(R Z5164 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2224 43),Z5741,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2888 u128 128),(R (R Z7357 u16 16) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4246,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,Z5264,Z1572,Z1572⟩,⟨(R u45 Z2339 45),Z6085,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3052,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z999,Z4530,Z999,Z999⟩,⟨Z1833,(R Z5436 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z6820 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3322,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,(R (R Z7826 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1034,Z4586,Z1034,Z1034⟩,⟨Z1879,(R Z5461 u22 22),Z1879,Z1879⟩,⟨Z2649,Z6895,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1193 87),(R (R Z5099 u22 22) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2069 8),(R (R Z5668 u27 27) u91 91),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2813 u23 23),(R Z7239 u30 30),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨(R Z1359 u92 92),Z5197,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2247 43),Z5773,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2953,Z7405,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4430,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5299,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2479,(R Z6458 u30 30),Z2479,Z2479⟩,⟨(R u45 Z3119 45),(R (R Z7643 u30 30) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1078,Z4692,Z1078,Z1078⟩,⟨(R u38 Z1949 38),(R Z5500 u22 22),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2674,(R (R Z6981 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u8 Z304 8),Z3761,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u87 Z1232 87),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5693 u27 27) u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2833 87),(R Z7295 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4154 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1494,(R Z5219 u22 22),Z1494,Z1494⟩,⟨(R u45 Z2309 45),Z5802,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2979,(R Z7449 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z922,(R (R Z4474 u27 27) u91 91),Z922,Z922⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5354 u27 27) u91 91),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3183 u30 30),Z7675,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,(R (R Z5058 u22 22) u78 78),Z1134,Z1134⟩,⟨Z2020,Z5603,Z2020,Z2020⟩,⟨(R u113 Z2714 113),(R Z7060 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3825,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1302 u91 91),(R Z5148 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2205,Z5710,Z2205,Z2205⟩,⟨(R Z2864 u64 64),(R (R Z7334 u16 16) u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4210,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1550,(R (R Z5251 u27 27) u91 91),Z1550,Z1550⟩,⟨(R u109 Z2327 109),Z5862,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2997,Z7507,Z2997,Z2997⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4504 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1782 u102 102),Z5380,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2527 49),(R Z6771 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3236 u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3641,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1177 87),(R Z5078 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u38 (R u8 Z2053 8) 38),Z5650,(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,⟨Z2771,(R (R Z7157 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z449 65),Z3863,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1333 u30 30),(R Z5176 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2228 107),Z5747,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2892 u128 128),(R (R Z7368 u16 16) u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z750,(R (R Z4266 u27 27) u91 91),Z750,Z750⟩,⟨Z1588,Z5268,Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6166 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3075 u64 64),(R (R Z7560 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1003,Z4540,Z1003,Z1003⟩,⟨Z1850,(R Z5440 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6824,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3337,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1008,Z4556,Z1008,Z1008⟩,⟨Z1860,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R Z6843 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3658,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1182 87),(R Z5084 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2058 8),(R (R Z5656 u27 27) u91 91),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2783 u102 102),(R (R Z7171 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z477,Z3874,Z477,Z477⟩,⟨Z1342,(R Z5183 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2234 107),Z5755,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2924 113),(R Z7377 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z758,(R (R (R Z4324 u22 22) u27 27) u91 91),Z758,Z758⟩,⟨(R u87 Z1606 87),Z5274,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3092,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R (R Z7836 u64 64) u128 128),Z35⟩,⟨(R Z1041 u92 92),Z4608,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1886,(R Z5477 u22 22),Z1886,Z1886⟩,⟨Z2662,(R Z6926 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R u38 Z256 38),Z3715,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u87 Z1198 87),(R Z5118 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2096 u102 102),(R (R Z5675 u27 27) u91 91),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2819,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4132 u22 22) u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1434 u12 12) u27 27),Z5205,(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u107 Z2271 107),Z5778,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2960,(R (R Z7422 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4449,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1653,Z5309,Z1653,Z1653⟩,⟨(R Z2486 u128 128),(R Z6546 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 Z3141 109),(R Z7652 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,Z4704,Z1123,Z1123⟩,⟨(R u38 Z1961 38),(R (R Z5587 u27 27) u91 91),(R u38 Z1961 38),(R u38 Z1961 38)⟩,⟨Z2679,(R Z7003 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z341,Z3767,Z341,Z341⟩,⟨Z1242,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1242,Z1242⟩,⟨Z2177,(R (R Z5698 u27 27) u91 91),Z2177,Z2177⟩,⟨Z2844,(R Z7301 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4172 u78 78),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1499,Z5238,Z1499,Z1499⟩,⟨(R u109 Z2314 109),Z5842,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z930,(R (R Z4488 u27 27) u91 91),Z930,Z930⟩,⟨(R u38 Z1742 38),(R (R Z5360 u27 27) u91 91),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2515 113),Z6723,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3203,(R (R Z7681 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z139,Z3608,Z139,Z139⟩,⟨Z1139,(R Z5064 u78 78),Z1139,Z1139⟩,⟨Z2038,Z5611,Z2038,Z2038⟩,⟨Z2731,Z7087,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z372 8),Z3830,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1309,(R Z5154 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2214 43),Z5716,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,(R (R Z7344 u16 16) u30 30),Z2872,Z2872⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4230,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1560,(R (R Z5256 u27 27) u91 91),Z1560,Z1560⟩,⟨(R u45 Z2332 45),Z5972,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3016 43),(R Z7525 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z992,(R (R Z4509 u27 27) u91 91),Z992,Z992⟩,⟨(R u43 Z1801 43),Z5410,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),Z6788,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3258 u128 128),(R (R Z7733 u30 30) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z7797,(R u65 Z22 65)⟩,⟨Z1019,Z4574,Z1019,Z1019⟩,⟨Z1869,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3675,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1186 87),(R (R Z5089 u22 22) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u38 (R u8 Z2062 8) 38),(R (R Z5660 u27 27) u91 91),(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,⟨Z2792,Z7196,Z2792,Z2792⟩⟩,⟨⟨(R Z483 u12 12),Z3878,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1352,(R Z5187 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2239 107),Z5759,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z775,(R Z4358 u22 22),Z775,Z775⟩,⟨(R u87 Z1613 87),Z5281,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2435,Z6326,Z2435,Z2435⟩,⟨(R Z3102 u92 92),(R (R Z7631 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R (R Z7842 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4656,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1890,(R Z5491 u22 22),Z1890,Z1890⟩,⟨Z2667,(R (R Z6958 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3738,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1219,(R Z5123 u78 78),Z1219,Z1219⟩,⟨(R Z2100 u72 72),(R (R Z5679 u27 27) u91 91),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2823 87),(R (R Z7271 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1477,Z1477⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5783,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2965,(R (R Z7433 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z904 u22 22),Z4460,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1672 u92 92),(R Z5324 u22 22),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2496 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3150 109),Z7660,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z87,Z3557,Z87,Z87⟩,⟨Z1127,Z4712,Z1127,Z1127⟩,⟨(R u38 Z1966 38),(R (R Z5592 u27 27) u91 91),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u49 Z2687 49),Z7016,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3793,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1260,(R Z5141 u78 78),Z1260,Z1260⟩,⟨Z2198,(R (R Z5702 u27 27) u91 91),Z2198,Z2198⟩,⟨Z2852,(R Z7315 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z625 45),(R Z4184 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1515,Z5243,Z1515,Z1515⟩,⟨(R u109 Z2320 109),Z5850,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2990,(R (R Z7478 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z934,(R (R Z4494 u27 27) u91 91),Z934,Z934⟩,⟨Z1771,Z5372,Z1771,Z1771⟩,⟨(R u113 Z2519 113),(R Z6739 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3616,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1143,(R Z5069 u78 78),Z1143,Z1143⟩,⟨Z2046,Z5616,Z2046,Z2046⟩,⟨(R u38 Z2742 38),Z7112,(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3847,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1316,(R Z5159 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2221 43),Z5738,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2879,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2879,Z2879⟩⟩,⟨⟨(R Z696 u30 30),Z4241,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1569 u78 78),Z5261,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2336 45),(R Z6037 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z996,Z4514,Z996,Z996⟩,⟨(R u107 Z1819 107),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z6801,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3263,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,Z7818,(R u65 Z26 65)⟩,⟨Z1027,Z4582,Z1027,Z1027⟩,⟨Z1876,(R Z5457 u22 22),Z1876,Z1876⟩,⟨Z2646,(R Z6885 u16 16),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),(R (R Z5096 u22 22) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,(R (R Z5665 u27 27) u91 91),Z2066,Z2066⟩,⟨Z2804,(R Z7228 u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u76 Z499 76),Z3882,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1356 u92 92),(R Z5191 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2243 43),Z5770,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,Z7399,Z2949,Z2949⟩⟩,⟨⟨Z813,(R (R Z4424 u27 27) u91 91),Z813,Z813⟩,⟨Z1625,Z5295,Z1625,Z1625⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6446 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3108 45),Z7637,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R (R Z7848 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u87 Z1072 87),Z4676,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1931 109),(R Z5496 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,Z6975,Z2671,Z2671⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3758,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u87 Z1228 87),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5690 u27 27) u91 91),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2830,(R (R Z7289 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u76 Z602 76),(R Z4149 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1490 u30 30),(R Z5215 u22 22),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2299 45),Z5787,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2975,(R (R Z7444 u30 30) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4470 u27 27) u91 91),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5349,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2507 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7672 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,Z4728,Z1131,Z1131⟩,⟨Z1996,(R (R Z5596 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3817,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1290,(R Z5145 u78 78),Z1290,Z1290⟩,⟨Z2202,(R (R Z5706 u27 27) u91 91),Z2202,Z2202⟩,⟨(R Z2861 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z637 45),Z4204,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1546,(R (R Z5247 u27 27) u91 91),Z1546,Z1546⟩,⟨(R u109 Z2324 109),Z5856,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2994,(R Z7502 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z4499 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1779 u102 102),Z5377,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2524 49),(R Z6754 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),(R Z7697 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3620,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1147,(R Z5075 u78 78),Z1147,Z1147⟩,⟨(R u38 Z2050 38),Z5645,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2762,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1323,(R Z5172 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2225 43),Z5742,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2889,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R Z747 u16 16),Z4248,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,Z5265,Z1575,Z1575⟩,⟨(R u109 Z2356 109),(R (R Z6097 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3067,(R (R Z7545 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z1000,Z4532,Z1000,Z1000⟩,⟨Z1837,(R Z5437 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6821,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3325,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,(R (R Z7829 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1036 u92 92),Z4587,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1880,(R Z5463 u22 22),Z1880,Z1880⟩,⟨Z2650,(R (R Z6900 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨(R u87 Z1194 87),(R (R Z5101 u22 22) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2080,(R (R Z5669 u27 27) u91 91),Z2080,Z2080⟩,⟨Z2815,Z7242,Z2815,Z2815⟩⟩,⟨⟨(R Z510 u78 78),Z3886,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1424,Z5198,Z1424,Z1424⟩,⟨(R u43 Z2248 43),Z5774,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2956,Z7406,Z2956,Z2956⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4431,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5300,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2482 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u45 Z3121 45),(R Z7646 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1082 87),Z4696,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u38 Z1953 38),(R Z5502 u22 22),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨Z2675,(R (R Z6991 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u8 Z305 8),Z3762,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u87 Z1234 87),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5694 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2834,(R Z7296 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z4156 u78 78),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1495,(R Z5221 u22 22),Z1495,Z1495⟩,⟨(R u45 Z2310 45),Z5807,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2982,(R Z7450 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z923,(R (R Z4475 u27 27) u91 91),Z923,Z923⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5356 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6713,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7676,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,(R Z5060 u78 78),Z1135,Z1135⟩,⟨Z2021,Z5604,Z2021,Z2021⟩,⟨(R u113 Z2718 113),(R Z7062 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3826,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1304 u91 91),(R Z5150 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2206,Z5711,Z2206,Z2206⟩,⟨(R Z2865 u64 64),(R Z7335 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4212,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1552,(R (R Z5252 u27 27) u91 91),Z1552,Z1552⟩,⟨(R u109 Z2328 109),Z5865,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2998,(R (R Z7511 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R Z986 u91 91),(R (R Z4505 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1784,Z5381,Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R Z6773 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3237,(R (R Z7711 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3652,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1178 87),(R Z5079 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2054,Z5651,Z2054,Z2054⟩,⟨Z2773,Z7159,Z2773,Z2773⟩⟩,⟨⟨Z455,Z3864,Z455,Z455⟩,⟨Z1338,(R Z5177 u78 78),Z1338,Z1338⟩,⟨(R u107 Z2229 107),Z5749,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2902 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z751,(R (R Z4268 u27 27) u91 91),Z751,Z751⟩,⟨(R Z1596 u23 23),Z5270,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6230 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3076,(R (R Z7563 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z1004,Z4542,Z1004,Z1004⟩,⟨Z1853,(R Z5442 u22 22),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3357,(R Z7774 u30 30),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42414 ok42414)
