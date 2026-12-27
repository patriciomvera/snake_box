import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s30681 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 6862963498122637312024) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228341815) (lf 116011094540324) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401323098192) (lf 1071950180808736804) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9740205143286557491204) (lf 107212585435160) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053944578930204834) (lf 954863182198259740) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135164195684672269221896) (lf 130856045281348) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638012073) (lf 103365501976618) (lf 15638012073) (lf 15638012073))) (node (node (lf 9731956875) (lf 918841538581725238) (lf 9731956875) (lf 9731956875)) (node (lf 864788446778294416) (lf 7600923344060025405484) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1504245711217672206) (lf 6493992581253686394892) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 13724936101521842143284) (lf 1062953972912341048) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12282159251) (lf 1134999474738790440) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 9298086860234290741312) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023641) (lf 6493992585651732906004) (lf 2023641) (lf 2023641)) (lf 3293453))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 1035927981128999074) (lf 7822257240352062128152) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115691421873) (lf 130856045035558) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876131) (lf 8707664933691781955620) (lf 1876131) (lf 1876131))) (node (node (lf 110512261177481) (lf 123158389719136) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390292645) (lf 927851479636181020) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 666607519426314248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742797) (lf 1071986465095647274) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026940559) (lf 1135014320964337722) (lf 14026940559) (lf 14026940559)) (node (lf 133602945179827) (lf 7379562419573154644020) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465225) (lf 7010528436916257636364) (lf 5436465225) (lf 5436465225)) (node (lf 1007731) (lf 130855843889232) (lf 1007731) (lf 1007731))) (node (node (lf 972861642219094152) (lf 864791193677463606) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511056563710483300376) (lf 950356287525617672) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101272277) (lf 6567833605142233874452) (lf 15101272277) (lf 15101272277)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 810740295393411100) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 950367285326413872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 8560145024297365651492) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 107214463729692) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 6862963506918730334248) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 8560081958509419560968) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 1062952877964492848) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 83572547616792) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 7527136373262611120182) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 801717707270930444) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980484285)) (node (node (lf 1269903) (lf 1008911879311720512) (lf 1269903) (lf 1269903)) (node (lf 138001528610987) (lf 950357387305697292) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 1062930883168108564) (lf 1007643) (lf 1007643)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 927836086473162780) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893181639) (lf 127557509644344) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 855775192826708006) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121271134789636) (lf 138549404860444) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 2886000655) (lf 7822338313941447966760) (lf 2886000655) (lf 2886000655)) (node (lf 130306960629957) (lf 1071964472581062664) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317388120112) (lf 1062947375842525234) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 117110136316053) (lf 102264245534748) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 9298023806540972556346) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 8707800028486463782924) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227907)) (node (node (lf 417827) (lf 819738698689249304) (lf 417827) (lf 417827)) (node (lf 139101174472885) (lf 950349691261059092) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389402717) (lf 1071986463619252244) (lf 8389402717) (lf 8389402717)) (lf 3473729)))) (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 8264916047727113371672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575611) (lf 1062965521542905892) (lf 12953575611) (lf 12953575611)) (node (lf 1843417) (lf 846773497975144484) (lf 1843417) (lf 1843417))) (node (node (lf 9740205152083657170948) (lf 100065222246435) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1417261) (lf 918836583665713180) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 130857723125868) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 93466273447978) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892722831) (lf 954870335600754742) (lf 13892722831) (lf 13892722831)) (node (lf 105564995911824) (lf 7822320301741961707564) (lf 105564995911824) (lf 105564995911824)) (node (lf 131405532717255) (lf 7010501415318493364236) (lf 131405532717255) (lf 131405532717255)) (node (lf 974903) (lf 107759924707384) (lf 974903) (lf 974903))) (node (node (lf 1253401) (lf 864785696119324716) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 7600977402648716738632) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728663) (lf 7674584206371291693076) (lf 1728663) (lf 1728663)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 7527136356769936703512) (lf 1384489) (lf 1384489)) (node (lf 1581247) (lf 116009885696042) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 855774093315080228) (lf 1892515) (lf 1892515))) (node (node (lf 7379454313395251101828) (lf 89620398440472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460059301) (lf 927853678659469340) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 7231862342004387381256) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 8707664940288851722288) (lf 8389500973) (lf 8389500973))) (node (node (lf 114908697043081) (lf 927848738507571264) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619585683) (lf 8265006135112823734324) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223437) (lf 1071950179198124044) (lf 6510223437) (lf 6510223437)) (node (lf 16980599019) (lf 129754989494380) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 1008906381753581622) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909034) (lf 950367282642059272) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272265) (lf 8707655917696434176020) (lf 15101272265) (lf 15101272265)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 900812289282998300) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 116010422566962) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 936838890231824420) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 107214597963804) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 9297933724652820332584) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 103363220275208) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 1071961176730484784) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1220629) (lf 819738704729260056) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 9298023804341949300790) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1044912086343680012) (lf 1728595) (lf 1728595)) (lf 25636585590)) (node (node (lf 1253521) (lf 1135017066924834888) (lf 1253521) (lf 1253521)) (node (lf 9224227824150620029098) (lf 950373879980359692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056413) (lf 882808890990297108) (lf 2056413) (lf 2056413)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 1044931881915957412) (lf 819754091852234780) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893165191) (lf 116011228954686) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 91267250192422) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 864785697394393132) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360121175547887630) (lf 7822230229749414133804) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 8707854109071898132676) (lf 1071971069650927624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1990771) (lf 8707718984583891894322) (lf 1990771) (lf 1990771))) (node (node (lf 954862087250813074) (lf 113259361976348) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638441930791) (lf 9298167921729048674362) (lf 34638441930791) (lf 34638441930791)) (node (lf 990909030104334484) (lf 846766899428884494) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293443)) (node (node (lf 1466531) (lf 918817891967795224) (lf 1466531) (lf 1466531)) (node (lf 1135012671898730676) (lf 950357387842568212) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6241820701) (lf 747687701855387684) (lf 6241820701) (lf 6241820701)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 8264952076524132401176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 950356289538883622) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 8707655926492527198244) (lf 942187) (lf 942187))) (node (node (lf 110511187370119) (lf 107214867136570) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741897609229) (lf 1135009369000722460) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 846753704886501384) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 1044938479052324906) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 864793393975787578) (lf 79724190736521) (lf 79724190736521)) (node (lf 30240126951443) (lf 9298167914032467279916) (lf 30240126951443) (lf 30240126951443)) (node (lf 936862535504150670) (lf 1071946880663191564) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880247) (lf 127551134302264) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 819754097892048948) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 8265096220299510841420) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108004269683425430) (lf 747678905762365460) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3424537))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 7527172385566955733016) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581233) (lf 950373881993625642) (lf 1581233) (lf 1581233)) (node (lf 1990851) (lf 130852890017828) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 878304192119652376) (lf 1138699) (lf 1138699)) (node (lf 130304812884139) (lf 954876376337989660) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772278987) (lf 7674593206973476683784) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639757) (lf 1044931877552980016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11879456905) (lf 1008916280780783688) (lf 11879456905) (lf 11879456905)) (node (lf 8929061901273753084066) (lf 8265096207105371308084) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858316945) (lf 846773496364531724) (lf 114912858316945) (lf 114912858316945)) (node (lf 1135045111048913082) (lf 1071984268622495824) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 12550627475) (lf 918836588229263418) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 130856044789768) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777817) (lf 846774596413046804) (lf 1777817) (lf 1777817)) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 1008898681950502940) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 950373882530496562) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 846770199574429734) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 107214866432028) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 7527091329569755938856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 74774575775752) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935630) (lf 1071984266475012144) (lf 16040935630) (lf 16040935630))) (node (node (lf 46732801155093) (lf 918817896531591192) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995749) (lf 8265096208204882935862) (lf 103915996995749) (lf 103915996995749)) (node (lf 1990867) (lf 882808890453426188) (lf 1990867) (lf 1990867)) (lf 210014909153342)) (node (node (lf 1843345) (lf 1008919575893114958) (lf 1843345) (lf 1843345)) (node (lf 9224227823600260169882) (lf 950350790370050062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 103364026073108) (lf 1728667) (lf 1728667)) (lf 3211577))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 918833285130780700) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 129756533588076) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 846773498377797674) (lf 7047028777) (lf 7047028777))) (node (node (lf 774698310208405636) (lf 837768497676632116) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477609) (lf 7822239236948668891180) (lf 4362477609) (lf 4362477609)) (node (lf 8707854107422429315212) (lf 6272559594774731063308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415221) (lf 1062947376379822130) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1677910035) (lf 774711504548495400) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730988573316399126) (lf 8265042170506912530496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729111) (lf 846770197963816974) (lf 729111) (lf 729111)) (lf 3178761)) (node (node (lf 88255274378863047984037892) (lf 1134990677302804504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 1044951121959649300) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 747687705881919524) (lf 15101305045) (lf 15101305045)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 7527091320773662916632) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223028280) (lf 950363986120392742) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 7010564478907416199204) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 112159850332195) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416805) (lf 954868679756480540) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 7674485120582419595272) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 1071961176327831594) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956873) (lf 918841538850160698) (lf 9731956873) (lf 9731956873)) (node (lf 92487031301390908245950482) (lf 7822239241346715402292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 6494019602851450667020) (lf 1712209) (lf 1712209)) (node (lf 16510681304) (lf 1044942878306795588) (lf 16510681304) (lf 16510681304))) (node (node (lf 10268893333) (lf 954862086713409588) (lf 10268893333) (lf 10268893333)) (node (lf 35737953443865) (lf 950337595827666952) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 765693304271880212) (lf 5973385241) (lf 5973385241)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 8265096191712208519192) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 116009886187562) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1044938478649671716) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 954870333587488792) (lf 5033271307) (lf 5033271307)) (node (lf 130304007577765) (lf 1135023662652096540) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 7674611221371986198536) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590573) (lf 855787295105073200) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7674638247921714299016) (lf 1008919579315667022) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482805) (lf 7822257256844736544822) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 792710508016173068) (lf 123709085556937) (lf 123709085556937)) (lf 16980599021)) (node (node (lf 1279072873654468628) (lf 900825488254632000) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399583387) (lf 950349690724188172) (lf 103916399583387) (lf 103916399583387)) (node (lf 680011) (lf 103364025581588) (lf 680011) (lf 680011)) (lf 3391789))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 837764092583575580) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 116010423058482) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 8560081975002093977638) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474035109892) (lf 116559171977244) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4228259879) (lf 7822284270745919422504) (lf 4228259879) (lf 4228259879)) (node (lf 114912724033677) (lf 1062952875280138248) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726385) (lf 103366038847538) (lf 7315726385) (lf 7315726385))) (node (node (lf 99516071190675) (lf 92368640737308) (lf 99516071190675) (lf 99516071190675)) (node (lf 103366241173668) (lf 7527136375461634375738) (lf 103366241173668) (lf 103366241173668)) (node (lf 64327135043605) (lf 130854501318668) (lf 64327135043605) (lf 64327135043605)) (lf 16913268928)) (node (node (lf 123158188458128) (lf 1135030261064368224) (lf 123158188458128) (lf 123158188458128)) (node (lf 103916399665325) (lf 116011094360078) (lf 103916399665325) (lf 103916399665325)) (node (lf 1126020867216195738) (lf 1071971070456234004) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3350935))) (node (node (node (lf 40134925950983) (lf 3441023) (lf 40134925950983) (lf 40134925950983)) (node (lf 90068884532266470469812234) (lf 1135006070465789980) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933166948361) (lf 130856045232190) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608430249) (lf 792727000690589738) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828891447050372) (lf 878304194132918326) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477613) (lf 8264979109117012951084) (lf 4362477613) (lf 4362477613)) (node (lf 1504246261309063238) (lf 846758103201513484) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 13724936101522781798452) (lf 129754989428792) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1253527) (lf 864783497096069160) (lf 1253527) (lf 1253527)) (node (lf 105015642742935) (lf 8265060184905422045248) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 130851413622798) (lf 974871) (lf 974871)) (lf 3326217)) (node (node (lf 95119098552453) (lf 7084306412609045069848) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592311) (lf 950352990869733412) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 846770199440212004) (lf 16980353237) (lf 16980353237)) (lf 3375437))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 7084324427007554584600) (lf 125906229502117) (lf 125906229502117)) (node (lf 516155) (lf 950363985986175012) (lf 516155) (lf 516155)) (node (lf 193520556802136) (lf 765702104391434276) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 9740205152082650513412) (lf 13087408156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1053936882281627786) (lf 1008906378532012060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 1062965524495695952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 882798990016839722) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431691) (lf 927848737836482614) (lf 113809185431691) (lf 113809185431691)) (node (lf 105564995944616) (lf 7822284272944942678060) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858300615) (lf 6567779557548658819084) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 130854634897464) (lf 2023543) (lf 2023543))) (node (node (lf 1237127) (lf 810742500590780460) (lf 1237127) (lf 1237127)) (node (lf 1107986125593821334) (lf 8265096213702441074752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777815) (lf 6567779561946705330196) (lf 1777815) (lf 1777815)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 8264979098121896673304) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953575613) (lf 116009617752102) (lf 12953575613) (lf 12953575613)) (node (lf 1925351) (lf 1071954578855313444) (lf 1925351) (lf 1925351))) (node (node (lf 110512261243017) (lf 138548129792035) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511147) (lf 954873077803057180) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262142083443769480) (lf 6567779555349635563528) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389501029) (lf 1062942978333311018) (lf 8389501029) (lf 8389501029))) (node (node (lf 114910844559503) (lf 900827140743299136) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816485367955) (lf 7527136372163099492404) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223439) (lf 7231889365801174908940) (lf 6510223439) (lf 6510223439)) (node (lf 1007723) (lf 1062977068025610344) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 900819990696493110) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 950357387037261832) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 792714902036152340) (lf 14564368585) (lf 14564368585)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 819747494782369820) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 1062965522348212272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1071961175925178404) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 100059182293020) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 7084324435803647606824) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1071953477464621064) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 130854501613616) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013723795) (lf 756688309945958424) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 7600923349557583544374) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322190992) (lf 103363488710668) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16980353213)) (node (node (lf 1564827) (lf 1135012668878323776) (lf 1564827) (lf 1564827)) (node (lf 102816351084699) (lf 116007872430092) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696388744587329562) (lf 130851816275988) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 954857684640038940) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 129756532932664) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 936839987327336486) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 138551552344092) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228210703) (lf 6862999537914772619308) (lf 4228210703) (lf 4228210703)) (node (lf 121509793800333) (lf 882780301540491272) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317387923504) (lf 97864319959090) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 117110136283269) (lf 105562780467228) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930803) (lf 7822338323837052616762) (lf 34638441930803) (lf 34638441930803)) (node (lf 8117540287063797563540) (lf 1071986463082381324) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3252619)) (node (node (lf 1351843) (lf 837753097467166744) (lf 1351843) (lf 1351843)) (node (lf 139100905971885) (lf 950350790772703252) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321693) (lf 1062930883705405460) (lf 6510321693) (lf 6510321693)) (lf 3506497)))) (node (node (node (node (lf 155659) (lf 3473749) (lf 155659) (lf 155659)) (node (lf 8412526040113757855906) (lf 9297933715856727310360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575607) (lf 130856045019172) (lf 12953575607) (lf 12953575607)) (node (lf 1843409) (lf 7010555471708161441828) (lf 1843409) (lf 1843409))) (node (node (lf 92918464454791) (lf 107214598701110) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131685) (lf 927843783054671900) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 129756532998252) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 855787294702420010) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706443) (lf 1008913531129298998) (lf 13892706443) (lf 13892706443)) (node (lf 864788446778294416) (lf 7822338316140471222316) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 113813078204559) (lf 7231862344203410636812) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023667) (lf 1062963868517138488) (lf 2023667) (lf 2023667))) (node (node (lf 31337759301641) (lf 954857688666898476) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 8265060189303468556360) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023623) (lf 8707601874500905631764) (lf 2023623) (lf 2023623)) (lf 3293461))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 7600923333064909127704) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559217) (lf 116011094589482) (lf 12953559217) (lf 12953559217)) (node (lf 1990891) (lf 936838887815708708) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793297612932) (lf 107212584484888) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 95119232770189) (lf 954875276826345500) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 7674584199774221926408) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 801737498480230448) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 954870336271843392) (lf 11879456909) (lf 11879456909)) (node (lf 133603213631667) (lf 9298023803242437673012) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223433) (lf 765688910251900940) (lf 6510223433) (lf 6510223433)) (node (lf 16980598971) (lf 1071971073274806334) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269907) (lf 1135007171320184886) (lf 1269907) (lf 1269907)) (node (lf 11585104751532957909018) (lf 950373879711924232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843417) (lf 1071953478269927444) (lf 1843417) (lf 1843417)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 918826688060915740) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 116011094655026) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 1071986464692994084) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 102258473984028) (lf 11476885643) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 7822230227550390878248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323595) (lf 936823494652919816) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877774) (lf 8707746005082144538672) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 15944596496403) (lf 837753103238774808) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 7527172402059630149686) (lf 64325255864341) (lf 64325255864341)) (node (lf 696403) (lf 1062926485121597452) (lf 696403) (lf 696403)) (lf 210014909153342)) (node (node (lf 1581209) (lf 927853683088670796) (lf 1581209) (lf 1581209)) (node (lf 9224227824150620029082) (lf 1062965519932293132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810587) (lf 1044938477575929876) (lf 1810587) (lf 1810587)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 837768490630152220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503777927) (lf 116011631607876) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 1062952877293404198) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 864785690951942188) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 8264952087519248678956) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 936823497069035528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679219) (lf 882803391284674610) (lf 7852679219) (lf 7852679219))) (node (node (lf 7822230218758660702340) (lf 116557896908828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307680295) (lf 7527172407557188288576) (lf 34638307680295) (lf 34638307680295)) (node (lf 729171) (lf 846767998940528654) (lf 729171) (lf 729171)) (lf 3318163)) (node (node (lf 1351717) (lf 927825091356753944) (lf 1351717) (lf 1351717)) (node (lf 1135012671898730668) (lf 116008409301012) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8389369933) (lf 846768000416923684) (lf 8389369933) (lf 8389369933)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 9297969744653746339864) (lf 1368103) (lf 1368103)) (node (lf 35738356228145) (lf 950357389050527782) (lf 35738356228145) (lf 35738356228145)) (node (lf 876611) (lf 792723702155706404) (lf 876611) (lf 876611))) (node (node (lf 110512261111943) (lf 105562780467235) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964965) (lf 900825483422728220) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 7231754255613330292744) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 1062952877561839658) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956877) (lf 864793387533336634) (lf 9731956877) (lf 9731956877)) (node (lf 63225610018867) (lf 6863008549512073887796) (lf 63225610018867) (lf 63225610018867)) (node (lf 1071971074416656526) (lf 738667312487628812) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577781943) (lf 129750157590584) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988180) (lf 837768496401563700) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 9298113888429124780108) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 846767999343181844) (lf 1777753) (lf 1777753)) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 7822320290746845429784) (lf 31339370061863) (lf 31339370061863)) (node (lf 565315) (lf 1044951123436044330) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 90167738564644) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 864780748853870616) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125901) (lf 1008919572671741980) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 8560036922513145774088) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639725) (lf 1062946276330897456) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026940553) (lf 1008918479804039244) (lf 14026940553) (lf 14026940553)) (node (lf 8929043885775664726162) (lf 9298113875234985246772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085573321) (lf 7010555458514021908492) (lf 123709085573321) (lf 123709085573321)) (node (lf 2072701) (lf 1071986467645784144) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 954865385248292922) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 116007604486152) (lf 103916399648939) (lf 103916399648939)) (node (lf 761931) (lf 7231925398996240449556) (lf 761931) (lf 761931)) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 1134999473395925020) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 1044951123972915250) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 792724797640802342) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888517) (lf 105564055535644) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288686631) (lf 7822239234749645635624) (lf 3288686631) (lf 3288686631)) (node (lf 130305886871693) (lf 882808890184990728) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040902862) (lf 1071986465498300464) (lf 16040902862) (lf 16040902862))) (node (node (lf 46732801187861) (lf 954846693550620696) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 9298113876334496874550) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728659) (lf 936852085981970444) (lf 1728659) (lf 1728659)) (lf 2072801)) (node (node (lf 1843393) (lf 1135020365459718222) (lf 1843393) (lf 1843393)) (node (lf 106115557187765) (lf 950352989393338382) (lf 106115557187765) (lf 106115557187765)) (node (lf 2056395) (lf 1071961174851436564) (lf 2056395) (lf 2056395)) (lf 3277113))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959791659) (lf 927840484519739420) (lf 3959791659) (lf 3959791659)) (node (lf 57729259986953) (lf 15973638332) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 7010555475006696325162) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918813498284261508) (lf 864790095440904244) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 401449) (lf 8264961094718503436332) (lf 401449) (lf 401449)) (node (lf 8707854109071898083468) (lf 6493920523659648335884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 64329148440629) (lf 130853830033458) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1677910023) (lf 810740301567524904) (lf 1677910023) (lf 1677910023)) (node (lf 105015642841255) (lf 9298059838636526469184) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 846773496498749454) (lf 680007) (lf 680007)) (lf 3211529)) (node (node (lf 88255274414891845003001860) (lf 6346436649659320827928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356244535) (lf 1062965520469164052) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 6494019616045590200356) (lf 15101305037) (lf 15101305037)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 7822239225953552613400) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028272) (lf 950367284655325222) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 7231925407792333471780) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 112159850332227) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 1008911876090232860) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769540) (lf 666607515399782408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 8707746001783609655338) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316511015049) (lf 927848738104918074) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031319405306755432466) (lf 8264961099116549947444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412365) (lf 6567806579146423091212) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056315) (lf 1062957276816310340) (lf 2056315) (lf 2056315))) (node (node (lf 84122774184073) (lf 1008905282241953844) (lf 84122774184073) (lf 84122774184073)) (node (lf 94298575369917379513745432) (lf 950340894362599432) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510288969) (lf 846770198366470164) (lf 6510288969) (lf 6510288969)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 9298113859841822457880) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 950357389721616432) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1062952877159186468) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 1008913529116033048) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511117) (lf 1135030259721961500) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 792708304966385672) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 882808892869345328) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3422724115) (lf 1135020368882270286) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579237) (lf 8264979114614571089974) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 801717703244398604) (lf 114912724066449) (lf 114912724066449)) (lf 16980598973)) (node (node (lf 1279072873654468620) (lf 918839886764146752) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 138001394393259) (lf 950350790235832332) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007699) (lf 855765297222058004) (lf 1007699) (lf 1007699)) (lf 3359023))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289447) (lf 864785690750451740) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 14161510456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1071953479477887014) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270128132100) (lf 116561319460892) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288653839) (lf 8265006128515753967656) (lf 3288653839) (lf 3288653839)) (node (lf 130306960662733) (lf 130854501285896) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315529777) (lf 855781789896474674) (lf 7315529777) (lf 7315529777))) (node (node (lf 117108257235091) (lf 94567664025628) (lf 117108257235091) (lf 117108257235091)) (node (lf 103366241173652) (lf 7600923351756606799930) (lf 103366241173652) (lf 103366241173652)) (node (lf 102762089264516544363790356) (lf 103363489202188) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3162371)) (node (node (lf 303139) (lf 756688302966538264) (lf 303139) (lf 303139)) (node (lf 139100906021045) (lf 950363984509779982) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 936830094138802196) (lf 1810525) (lf 1810525)) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 3473791) (lf 22541666164741) (lf 22541666164741)) (node (lf 102815948431499) (lf 837769590141796380) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259970569) (lf 116011228364862) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 801734195918815274) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891648401540) (lf 864791188308672547) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362477609) (lf 9297996777246626889772) (lf 4362477609) (lf 4362477609)) (node (lf 12322785372643846045710) (lf 8707529812508821061644) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13724936101522781667380) (lf 12617416760) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10268893319) (lf 918826692624613416) (lf 10268893319) (lf 10268893319)) (node (lf 135802505322663) (lf 9298077853035035983936) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419557378146326) (lf 1062952875682791438) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3178765)) (node (node (lf 125905692598437) (lf 7822176175558769311768) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 950356289404665892) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 7010528450110397169700) (lf 16980353229) (lf 16980353229)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 7527046284777389129752) (lf 125905692565637) (lf 125905692565637)) (node (lf 516151) (lf 950373881590972452) (lf 516151) (lf 516151)) (node (lf 193520556802128) (lf 6567833613938326896676) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 79791760605869319544422404) (lf 98966986424372) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 1135007169977434140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 130856045379664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 1044928579018096682) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 954863182198259747) (lf 9731956871) (lf 9731956871)) (node (lf 97318323159184) (lf 8265006130714777223212) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967751) (lf 738667308461096972) (lf 131405666967751) (lf 131405666967751)) (node (lf 974963) (lf 104461389774904) (lf 974963) (lf 974963))) (node (node (lf 1499287) (lf 819749699845537836) (lf 1499287) (lf 1499287)) (node (lf 1107989974220062870) (lf 9298113881832055013440) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728711) (lf 738671706507608084) (lf 1728711) (lf 1728711)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 9297996766251510611992) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575613) (lf 950356289807319082) (lf 12953575613) (lf 12953575613)) (node (lf 1990887) (lf 801730901410463780) (lf 1990887) (lf 1990887))) (node (node (lf 6198790635083801870468) (lf 138549405024380) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292621) (lf 1008916274136809500) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443753096) (lf 738665109437841416) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693645) (lf 801737494453698608) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731940489) (lf 918841539252813888) (lf 9731940489) (lf 9731940489)) (node (lf 133603213615283) (lf 7600923348458071916596) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395977) (lf 7674611223571009454092) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 130857454501992) (lf 1007675) (lf 1007675))) (node (node (lf 1946378259) (lf 918834389206007862) (lf 1946378259) (lf 1946378259)) (node (lf 34638576115755) (lf 116007603994632) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777877) (lf 846773496901402644) (lf 1777877) (lf 1777877)) (lf 3260709))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 837761893560287260) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 130856045117488) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 855774096939008036) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403045515) (lf 100066497314844) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884109) (lf 7822194198753371848744) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 7674647250169005228040) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 103365905121328) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12013756563) (lf 774702708455473176) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 7822284278442500816950) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322158224) (lf 855760899175546892) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 139104127525053)) (node (node (lf 1564815) (lf 918844284810657864) (lf 1564815) (lf 1564815)) (node (lf 138001260109995) (lf 116011094343692) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 81371645542420) (lf 1810643) (lf 1810643)) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 1008900880973791260) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512007) (lf 15973638200) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 1044926379994841126) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787531) (lf 819747502097350696) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228177935) (lf 7084360466799689891884) (lf 4228177935) (lf 4228177935)) (node (lf 130305886822541) (lf 8560226073697495678984) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317119488048) (lf 1062952878098710578) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 810731505810817156) (lf 109960827043868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 8265096210403906191418) (lf 31339772796967) (lf 31339772796967)) (node (lf 990910679573217428) (lf 1062926485658894348) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260675)) (node (node (lf 1368227) (lf 864774695634042904) (lf 1368227) (lf 1368227)) (node (lf 864795044787683500) (lf 950352989795991572) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6241820749) (lf 6494001601647080685604) (lf 6241820749) (lf 6241820749)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 7084360455804573614104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325111) (lf 116009483534372) (lf 12819325111) (lf 12819325111)) (node (lf 843877) (lf 7674638258362913259556) (lf 843877) (lf 843877))) (node (node (lf 110510650499207) (lf 102264245534755) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131661) (lf 954865381221548060) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 15973638260) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 882808892466692138) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706439) (lf 1135014320695902262) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 7674584201973245181964) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023655) (lf 114356994572344) (lf 2023655) (lf 2023655))) (node (node (lf 31337759285257) (lf 1008900884195442732) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 8265069196502723313736) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 738671710534139924) (lf 1630359) (lf 1630359)) (lf 3326229))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 7822284261949826400280) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559217) (lf 950363986388828202) (lf 12953559217) (lf 12953559217)) (node (lf 1925315) (lf 1044925280483213348) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399558) (lf 756688304778575896) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739125925) (lf 1008918473160097820) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 6494001586253917896712) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 103365904629808) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14026940557) (lf 1008911880586788928) (lf 14026940557) (lf 14026940557)) (node (lf 133602945163411) (lf 7822338320538517733428) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858317001) (lf 6567833600744187363340) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315707) (lf 1044939574940074046) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269899) (lf 864793392700719162) (lf 1269899) (lf 1269899)) (node (lf 11585104751532957843482) (lf 1044951121154342920) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777865) (lf 792714906062684180) (lf 1777865) (lf 1777865)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (node (lf 57728186064937) (lf 927833887449874460) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 950363986925699122) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1062939679798427684) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 102265520603164) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488486540) (lf 6863008542915004121128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 1044909887320424456) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935654) (lf 1071964475265417264) (lf 16040935654) (lf 16040935654))) (node (node (lf 29139004497941) (lf 864774701003046936) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 7822338321638029361206) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 76973599031308) (lf 1745107) (lf 1745107)) (lf 25636585534)) (node (node (lf 1843353) (lf 1008918476381487180) (lf 1843353) (lf 1843353)) (node (lf 9224227824150619963546) (lf 116007872921612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 1062952876085444628) (lf 1728715) (lf 1728715)) (lf 3522871))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881915957384) (lf 864790088797028380) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8486430125394151096454) (lf 116012436914256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 6567833617236861780010) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 878307491996762156) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477613) (lf 9297969755648862617644) (lf 4362477613) (lf 4362477613)) (node (lf 8707800064226900869260) (lf 846754804666581004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846315699) (lf 936846586813218866) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087049461892) (lf 123154966773788) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 7600959383852160712768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729159) (lf 1071947980309053454) (lf 729159) (lf 729159)) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 954846689523630104) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 116011094409236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6241755165) (lf 7674593222366639472676) (lf 6241755165) (lf 6241755165)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 3691323431) (lf 7084369463003828371480) (lf 3691323431) (lf 3691323431)) (node (lf 1441187619047669808) (lf 116009617260582) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942147) (lf 801730897383931940) (lf 942147) (lf 942147))) (node (node (lf 92918464454789) (lf 105564056191040) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964941) (lf 918839882200645660) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 7674476113383164837896) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 130854501564458) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015053) (lf 878307492936286266) (lf 97316511015053) (lf 97316511015053)) (node (lf 92484965266054652776169490) (lf 7084369478396991160372) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071971074416623758) (lf 747674507715854348) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023657) (lf 1062953978281427006) (lf 2023657) (lf 2023657))) (node (node (lf 10330573028832560988168) (lf 864790094165835828) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 9298167931624653324364) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288981) (lf 6494019607249497178132) (lf 6510288981) (lf 6510288981)) (lf 3375389))) (node (node (node (lf 4630585349) (lf 3195235) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 7822338305145354944536) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 1062965521945559082) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 882808892064038948) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 878307490654584856) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511141) (lf 1135020364117164060) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634004080183119200394) (lf 765686707202113544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900154029) (lf 130853695324208) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559497) (lf 1135019269370642508) (lf 114910844559497) (lf 114910844559497)) (node (lf 8929061900174174208146) (lf 9298167918430513791028) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858284177) (lf 7231916387398939181068) (lf 114912858284177) (lf 114912858284177)) (node (lf 1711436586065756252) (lf 1071986469256396904) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279038238836817932) (lf 1008908580776837178) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399648923) (lf 950337596096102412) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007709) (lf 8707664924895688933396) (lf 1007709) (lf 1007709)) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3178869) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 810742494416699420) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 1062965522482430002) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 846773498109362214) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 107215269134364) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259883) (lf 7084387486198430908456) (lf 4228259883) (lf 4228259883)) (node (lf 121510062301381) (lf 936852085713534984) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407344877774) (lf 1062946276868194352) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 83418980840614172431630340) (lf 1008889889079164952) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 9298167919530025418806) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1044938477039058956) (lf 1744981) (lf 1744981)) (lf 2072769)) (node (node (lf 12953264273) (lf 1008922874427998292) (lf 12953264273) (lf 12953264273)) (node (lf 106115557187757) (lf 950357387439915022) (lf 106115557187757) (lf 106115557187757)) (node (lf 1663131) (lf 1071964473386369044) (lf 1663131) (lf 1663131)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 3020251147) (lf 954862082686615580) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 14161510516) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 7231916403891613597738) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 927848737702264884) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 532529) (lf 9297978762848117375020) (lf 532529) (lf 532529)) (node (lf 1695823) (lf 6567707499954620760076) (lf 1695823) (lf 1695823)) (node (lf 68727329300533) (lf 104466221613112) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691192343) (lf 819747500822282280) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841239) (lf 7600977398250670227520) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 1071954577378918414) (lf 974919) (lf 974919)) (lf 3227913)) (node (node (lf 88255274414894044026257412) (lf 6641584554839210524696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 130856044888084) (lf 4362592315) (lf 4362592315)) (node (lf 16980386013) (lf 6567806592340562624548) (lf 16980386013) (lf 16980386013)) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 127004935774343) (lf 8264961083723387158552) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047669808) (lf 950373881725190182) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 7674647265562168016932) (lf 1990885) (lf 1990885))) (node (node (lf 92919001391241) (lf 112163273441356) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 1135012667535654940) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 846758102933078024) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 8707800044979138199594) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 954870335869190202) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619602099) (lf 7084387492795500675124) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465229) (lf 765688906225369100) (lf 5436465229) (lf 5436465229)) (node (lf 1024123) (lf 1044949475376562256) (lf 1024123) (lf 1024123))) (node (node (lf 10268876937) (lf 1135006071808557108) (lf 10268876937) (lf 10268876937)) (node (lf 11511056563710617616424) (lf 950350789967396872) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510288921) (lf 8707628896098669903892) (lf 6510288921) (lf 6510288921)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 9298167903037351002136) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 116010288349232) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 130854501515300) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 1135014318682636312) (lf 9597722763) (lf 9597722763)) (node (lf 130304812916909) (lf 6641602578033813061672) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 846773496096096264) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 936852088397889584) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10134659219) (lf 1008922877850550356) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 9297996782744185028662) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556881) (lf 846774595876175884) (lf 123709085556881) (lf 123709085556881)) (lf 139105067180221)) (node (node (lf 1279072873654419468) (lf 927847086018904128) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105015911276715) (lf 950352989259120652) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 882786895388934164) (lf 1007691) (lf 1007691)) (lf 3162419))) (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 900814488306286620) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 116011630624824) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 801731996895559718) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121271134789642) (lf 123156241842204) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 4228259855) (lf 9298023796645367906344) (lf 4228259855) (lf 4228259855)) (node (lf 121510062301325) (lf 7674701293364533772296) (lf 121510062301325) (lf 121510062301325)) (node (lf 7047094321) (lf 882803388063350834) (lf 7047094321) (lf 7047094321))) (node (node (lf 117110136283283) (lf 98965710602268) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517749035156) (lf 7822284280641524072506) (lf 99517749035156) (lf 99517749035156)) (node (lf 102762974726248130400632852) (lf 8707718963693170966540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3187075)) (node (node (lf 319523) (lf 774702701744455704) (lf 319523) (lf 319523)) (node (lf 139100906021037) (lf 130856044838926) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321749) (lf 1071984264595963924) (lf 6510321749) (lf 6510321749)) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 864791188308672540) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874249) (lf 950373883738456132) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241449) (lf 8707664936990316838954) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 864791188510081078) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 7379562415175108132908) (lf 106114751766697) (lf 106114751766697)) (node (lf 1504246261309063182) (lf 666609718449569804) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 13724904574675183108148) (lf 936853181466918968) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282175639) (lf 954855489643642920) (lf 12282175639) (lf 12282175639)) (node (lf 855784546461073558) (lf 7822347334334842257472) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777875) (lf 8560226076996030562318) (lf 1777875) (lf 1777875)) (lf 3195149)) (node (node (lf 99517145063557) (lf 6641602569237720039448) (lf 99517145063557) (lf 99517145063557)) (node (lf 532543) (lf 950357388916310052) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 7674611236765148987428) (lf 1843297) (lf 1843297)) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 125906229436549) (lf 7822194189957278826520) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691405495) (lf 1044951123033391140) (lf 106115691405495) (lf 106115691405495)) (node (lf 193520556769360) (lf 792723698129174564) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 9740205152083657170950) (lf 107214464483380) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1053944578863022218) (lf 864793387331960860) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595147973) (lf 130857454690408) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 1062942977796014122) (lf 7315742763) (lf 7315742763))) (node (node (lf 113809185431687) (lf 954863182198366262) (lf 113809185431687) (lf 113809185431687)) (node (lf 105564995944592) (lf 9298023798844391161900) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967695) (lf 846766899294666764) (lf 131405666967695) (lf 131405666967695)) (node (lf 974951) (lf 1062957271447273528) (lf 974951) (lf 974951))) (node (node (lf 12282159239) (lf 837764098355052588) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558581) (lf 9298167925027583557696) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023635) (lf 846766899831537684) (lf 2023635) (lf 2023635)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 7379562404179991855128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575601) (lf 950357389318963242) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 103365099323428) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 138551552508028) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577771) (lf 1135017065582231580) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 846766899026231304) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 846774598292095024) (lf 8389501005) (lf 8389501005))) (node (node (lf 97316510998665) (lf 927847087293972544) (lf 97316510998665) (lf 97316510998665)) (node (lf 133602810945683) (lf 7822284277342989189172) (lf 133602810945683) (lf 133602810945683)) (node (lf 5436448841) (lf 8707628891700623392780) (lf 5436448841) (lf 5436448841)) (node (lf 16980599027) (lf 130857722937452) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 954863186225037366) (lf 1946378251) (lf 1946378251)) (node (lf 11584834533905444192282) (lf 116011094310920) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14564368537) (lf 7010555462912068419604) (lf 14564368537) (lf 14564368537)) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 864783491727163420) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 116010288840752) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 8707800041680603316260) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 100060054863900) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 8264916056523206393896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 801715508247674888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 7674701315354766327856) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 810731505474502680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 8265006136212335362102) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 882782497342423052) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1139548160517701820)) (node (node (lf 104463940632718) (lf 1008916277358231624) (lf 104463940632718) (lf 104463940632718)) (node (lf 7010609527555859234970) (lf 950367282910494732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810635) (lf 855787293226024980) (lf 1810635) (lf 1810635)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 792726454291169416) (lf 1135001672419213340) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503843527) (lf 14160920632) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 1062940778772758566) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 864785690750451747) (lf 112711552835723) (lf 112711552835723)) (node (lf 1360113478563840014) (lf 7527082324569524437036) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 130306960629901) (lf 8707800026287440527368) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657384043480219696) (lf 103366039339058) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 954846693886673028) (lf 112159850332188) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65424767508531) (lf 9298113878533520130106) (lf 65424767508531) (lf 65424767508531)) (node (lf 972894631594852500) (lf 6567779558648170446862) (lf 972894631594852500) (lf 972894631594852500)) (lf 3285391)) (node (node (lf 1400995) (lf 900803493189877784) (lf 1400995) (lf 1400995)) (node (lf 9298023808194401697964) (lf 950356288330924052) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8389369941) (lf 6567788577942053109796) (lf 8389369941) (lf 8389369941)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 7822230218754297856024) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105565935583414) (lf 950352991003951142) (lf 105565935583414) (lf 105565935583414)) (node (lf 942183) (lf 8560081973902582349860) (lf 942183) (lf 942183))) (node (node (lf 92919001325703) (lf 102264245608506) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416811) (lf 1008908577555300380) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455598217) (lf 630578718380752904) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 936852087995236394) (lf 15906726059) (lf 15906726059))) (node (node (lf 927820697673220230) (lf 864793387331960867) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 32439284441139) (lf 8265096202707324796972) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071971074416656582) (lf 8707601870102859120652) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023607) (lf 1062977062656868408) (lf 2023607) (lf 2023607))) (node (node (lf 10330428896601853558792) (lf 1135001673762045996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558553) (lf 8265069198701746569292) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 6567788569145960087572) (lf 2023575) (lf 2023575)) (lf 3375385))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 8265006119719660945432) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581245) (lf 950367284923760682) (lf 1581245) (lf 1581245)) (node (lf 1925283) (lf 1062939679261130788) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399556) (lf 878301993096364056) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915460059277) (lf 1135019264605519900) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 747672308692598792) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 936845484885475376) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114910844559501) (lf 1008913531800387648) (lf 114910844559501) (lf 114910844559501)) (node (lf 6863008549520194945170) (lf 7822347327737772490804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573325) (lf 792710503989641228) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846250171) (lf 1062953973449588798) (lf 16846250171) (lf 16846250171))) (node (node (lf 1532059) (lf 900822189719748666) (lf 1532059) (lf 1532059)) (node (lf 105016045559987) (lf 1062965519663857672) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 801722101290909716) (lf 14564270233) (lf 14564270233)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 954855485616750620) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 950367285460631602) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 765703199876530214) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 102259078152220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 7084369471799921393704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1062924286098341896) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877774) (lf 1071971072335282224) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46731190542357) (lf 900803498022076440) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363446580124630417428) (lf 9298077847537477845046) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728707) (lf 855787292689154060) (lf 1728707) (lf 1728707)) (lf 25636552766)) (node (node (lf 1581201) (lf 1135019265948090444) (lf 1581201) (lf 1581201)) (node (lf 9224218816401005428890) (lf 950340894765252622) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 130854501384212) (lf 2056403) (lf 2056403)) (lf 3178809))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 1044931881915941000) (lf 900818886352863260) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1646665) (lf 127557510332520) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 792726996664057898) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 1008900885470511148) (lf 112711552835717) (lf 112711552835717)) (node (lf 401453) (lf 7084369473998944649260) (lf 401453) (lf 401453)) (node (lf 8707854109071898132620) (lf 6051198665889813790732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1126035163082014898) (lf 1044932977870307378) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 954862087250813060) (lf 138548129792028) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407757334) (lf 7822320312737077985344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974937) (lf 765690005736996878) (lf 974937) (lf 974937)) (lf 3547567)) (node (node (lf 88255274414894044227608610) (lf 1008889885857382424) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1135012671898681516) (lf 950367283447365652) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369885) (lf 8560036937906308562980) (lf 8389369885) (lf 8389369885)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 7379517368183718068248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047669808) (lf 116011094556710) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 846774597486788644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 107215269789760) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 927847081589604380) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668971721) (lf 8707493781512778776584) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846250155) (lf 103365502468138) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 900827140340645946) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031319406406334308386) (lf 7527091336166825705524) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071970524325265550) (lf 846767998806310924) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1908953) (lf 936856487249707076) (lf 1908953) (lf 1908953))) (node (node (lf 10330573028832560971784) (lf 927840488949137460) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 9298167936022699835476) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973385289) (lf 6567806583544469602324) (lf 5973385289) (lf 5973385289)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 7822347312344609701912) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 130856045068330) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 936852087592583204) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 927848735823216664) (lf 2885787659) (lf 2885787659)) (node (lf 97318390243469) (lf 1008922871206674460) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 846770197561163784) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 96764808331312) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14027202705) (lf 954876383787122766) (lf 14027202705) (lf 14027202705)) (node (lf 8929061901273685835922) (lf 7084387493895012302902) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573265) (lf 8707655913298387664908) (lf 123709085573265) (lf 123709085573265)) (lf 1711436586065690716)) (node (node (lf 10478164980977407000588) (lf 1135009370343440442) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001394393267) (lf 950340894631034892) (lf 138001394393267) (lf 138001394393267)) (node (lf 761883) (lf 801722105317441556) (lf 761883) (lf 761883)) (lf 3326251))) (node (node (node (lf 7231862348606289805445) (lf 3195253) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 819749693805658140) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 130856045133874) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062977070777794724) (lf 7674638259462424887334) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 9887652997285959254020) (lf 113262784528412) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288686607) (lf 7527136365566029725736) (lf 3288686607) (lf 3288686607)) (node (lf 130306155323589) (lf 1044938476770623496) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315726417) (lf 130853695815728) (lf 7315726417) (lf 7315726417))) (node (node (lf 83418980840616371454885892) (lf 1134990678645768216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996881045) (lf 7379562422871689527354) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327672045637) (lf 1062952875548573708) (lf 64327672045637) (lf 64327672045637)) (lf 1843393)) (node (node (lf 15100747921) (lf 1135023663994601556) (lf 15100747921) (lf 15100747921)) (node (lf 139101174472891) (lf 116008006647822) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056347) (lf 882786898610257940) (lf 2056347) (lf 2056347)) (lf 3391803))) (node (node (node (lf 40133852209159) (lf 3408255) (lf 40133852209159) (lf 40133852209159)) (node (lf 7181017131) (lf 1008905279020367900) (lf 7181017131) (lf 7181017131)) (node (lf 44535120437257) (lf 950373883335802942) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 8707655929791062081578) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891648401546) (lf 1008913530995081268) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288703017) (lf 7084387488397454164012) (lf 3288703017) (lf 3288703017)) (node (lf 44535523139599) (lf 666609714423037964) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727329169461) (lf 127555966140472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10268893331) (lf 837761899331797032) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322675) (lf 7822338327135587500096) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 801718806782558222) (lf 581655) (lf 581655)) (lf 3293449)) (node (node (lf 99517413531813) (lf 6715371531134182948888) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592315) (lf 116008409792532) (lf 4362592315) (lf 4362592315)) (node (lf 14832804045) (lf 765702100364902436) (lf 14832804045) (lf 14832804045)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 819747502366670982) (lf 7084387477402337886232) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 175926222979120) (lf 1062965521677123622) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876163) (lf 8560090981101837107236) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 113262785069134) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532859376786292772) (lf 918844280247222300) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8560226109437932765320) (lf 7674512142180183867400) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501035) (lf 8707908131370195288106) (lf 8389501035) (lf 8389501035))) (node (node (lf 11879456911) (lf 1008913531397734458) (lf 11879456911) (lf 11879456911)) (node (lf 100617462112403) (lf 8264979113515059462196) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412361) (lf 846770197829599244) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389615675) (lf 1062963873886077008) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280490633) (lf 837769595913191478) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511025036863824265240) (lf 950352988990685192) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973286937) (lf 765693308298412052) (lf 5973286937) (lf 5973286937)) (lf 3178789))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 774711497837576220) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734143692805) (lf 116011094638640) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852630117) (lf 103365099814948) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403029131) (lf 98966985670684) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 6715389554328785485864) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 7674638242969750470664) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1044938479454978096) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10403094675) (lf 1135030264486920288) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864371) (lf 7379562420672666271798) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085524113) (lf 8707664920497642422284) (lf 123709085524113) (lf 123709085524113)) (lf 16980484317)) (node (node (lf 1269911) (lf 954868683783176256) (lf 1269911) (lf 1269911)) (node (lf 105015911211163) (lf 950356287794053132) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 936830091722686484) (lf 614427) (lf 614427)) (lf 3195187))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 97318121808009) (lf 918828887084204060) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 116012436029496) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 801732000922091558) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 123158389325852) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228210727) (lf 7822320299542938452008) (lf 4228210727) (lf 4228210727)) (node (lf 130306155323533) (lf 7674728314962298044424) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317388120144) (lf 1044932977064607794) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 117108257235077) (lf 100065222246428) (lf 117108257235077) (lf 117108257235077)) (node (lf 103366241058964) (lf 8265006138411358617658) (lf 103366241058964) (lf 103366241058964)) (node (lf 119311307415701) (lf 8560226075896518934540) (lf 119311307415701) (lf 119311307415701)) (lf 3219847)) (node (node (lf 352291) (lf 810731499300290584) (lf 352291) (lf 352291)) (node (lf 106115557138605) (lf 116008007139342) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321741) (lf 1044916485195890708) (lf 6510321741) (lf 6510321741)) (lf 3440961))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 837764100167843978) (lf 918834384642424860) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754527527676485877828) (lf 1062965523690389572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 801734199945347114) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1216014781350232070) (lf 878307492667850806) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 97318390276241) (lf 7527136367765052981292) (lf 97318390276241) (lf 97318390276241)) (node (lf 1504246261309030414) (lf 6272631652368769122316) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 112434676543674628493180980) (lf 1044939574134423608) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237139) (lf 1008898685172187176) (lf 1237139) (lf 1237139)) (node (lf 1107989974220161190) (lf 8265069192104676802624) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777863) (lf 6272631656766815633428) (lf 1777863) (lf 1777863)) (lf 3244301)) (node (node (lf 125906229469349) (lf 6715389545532692463640) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341815) (lf 116009483042852) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401323098192) (lf 8707628904894762926116) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p30681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce679c8cc519960cfc675450d886e01b4286866508d93dd61038cbf03c60b746748c990d2a031c7d082829e730ce41038cbf03c63e5464f805102823ebc79c82110c3a342c7d482831eea031c66e82dd19313ed67c98cb89f5f3ebc7d08cb9040e13ce65f84f319a93ece35f8fb18d161a342ec4fa999723ea465f4faf9f4232e47ca8c9f02820ce41038cbf03c60cbc7d4cf7f05aa0dcc66e4fa7830e0e127d0c2a919a93e46010827b06692ba60268c950022081c65f81e30536335467383b315d113ce1d782d519b912963448ce6840f332c2798c9f1f2213cc64f8fa103c612941298f9f19be3eec1038cdd1f4e08340078223043e198c1b0837319ca331431d813b19d615643758faf0631081e2528fbb04a6081c7db8fb29f4f13cc64f8ceb1f4212941298f9f0c9e127c7d486350c323e9465c8fbb040e337c01f843303c60884111805900d6326405d8fb11f4e33741b98cc502761bac00686fd1f6a1d6a7d8c36109e6327c6758fa1094a094c7cf864f093e3ea431a8fbb040e3ecc66e83731f613e9612981e31f72083430c861b1f493eee12982071f42078c0ef81e1197233147dc820d0c32186c110831d05013ee600780110446188c1414fb784a6081c7d081e307463e9c65c828104fe186c008820c9f4f0e947d342079f423e7c66f81e30416081c1044fb590c621527d9cccb1f660d8c7d3cfa719893ece2798fa1094a094c7cf8cdf1f4e327c67585590c8a3ec666286eb062a3ebe3de875d10aa1bf27c3c68f05050c5609d83148f7f0b7c3df8cb88f831d9c3e047bf85ca3e1a252cceb19623e8466587bf198a12941b0836919ba33547c1c1e306a23e0a7d5c43500aa195422b4fa98aaa156466f8f89886a015432a845899c30ef43694ae98d1e0a12252ccb10f7e33142798c9f1f42078c252855915d112966588fa10f7e33140f184a515d3337c02a86551f4e08423afc5a50ac912962798c9f007e10ec2198fa904c233947d08639045207747d5875d0f56129402f8c9919c21f443af87eb10ae110c574870099c3332c1ce84111f112ba67d087bf198a13cc5d5873319c2339c3548cd506a22ba47d6c5a50acd338632986c10d1233827d5c4330c721fa442a84450e0212dc35387331f5d3ea62798c9f1f42332c7cf8cdf0866191401f85591f5233947d587010e663eb43d5875d0fd2111425b86a71f5f1b146734fad999608ec0ee84a500be326408f83048f1705543b5c76b0f153eae11d88570ebe1f441ce841106053ea67d087bf198a078c327820b1f4f0d4466a4fa390c61eba3dfc1dd09e6327c7d08ccb02761bac1b283190f7a1d7442a87bf1f3e337c32285590df91efe7d08ccb06ca077437584f3193e04ec18c87bf0ebe1eb43de875d0f9e08a41308ce5094a0e7402f84111f1f32647c4c11f060d13ce7d081e300a213cc6738653041a0844130833906aa33946628ceb0c723e2439986c10d1233a2279cfa309e53e2637581e11f52332a279c4f3192a01447d081e30412094c6588f8f19723e2409580f09f1302f47c44f8f9f42078c79c84f3192a3e36060828289e71a740288fa103c603442798cb91f4608441048f8f0c3a193c32a825319be13b466a84c11f1a332c6588cc506ca3e9c58b4fa98452094c1308cb119ca0d9437c88550eba1eac3de84a500120c627d3c70f0706160c38c4fa58446006414144f3852a13cc7d1c35719a913ce068869d00a23e8466581e30422082430e864f0caa094c66f8ceb098233542768ae7067e33140a08d0b066a1c3c1d787190b060e12276c4f30b8e13b27d0c2b519a9210e35780df10861e0641187808fdb1dfc3b1c85f0fd9081e0288c9f009a325401680110866078c30d86350ca6081c6738ceb0982156422287e90fda1d743b187af10820a0c65c81df0d0e02dc14a82790d5e0e8c39983ed19a93e7e0f180550caa08327cec559140d3e6e42f87a29f33190c01e81f49f2f1a6406682849f1f3e3c64f8f959f22332a7c9c3b319a93e461a58cea9f1f0144108861d199633ac19f8cd5198a3e361d9814106693e2e3bd87e901be054c2224f8985c2326241bc763106e185a7c3cc9919d2031c7c2c69505053e0e1d7832f0662004c30e82108d8b1b1430d86c899c710cc02084450882338c23a8559193d338e675847519c53e0606685d88fef21443fb4f7f996232fc1698cb899c333a423a8ce09efb15342d085909ef712ac2884f7981820a9407844918922121c2c84f778d2a1b3a7bac1e9077a0cd431582809ee71a5c1414f719ed61b2a7b7c72f0e5a18ca7b6cf47038e06b401544a58cb6085a24fc4a50afe127a7b5c6930d2217627b4c5af03413d667ac87589ecf209c7b2c86b100d3d8e0d680ce9ec3178c0db86011ebf1e5c7aec86b104d3d6e25484c49eb316442ec870d0e161ca43194f578af21d2a7aac461095614b42884f5388c214527a8c4610a6614427a7c72b0e8d32b66568cbb04763302369c695050d1b4636986230da13d360d483aa9e971a642ec4f4987920a141dd85d887930ee40658284878f0f242eb83c69e8f05fc0d581c69e8b1ac435b86329e871acc35c86329e8316542ee86029e7f16743034f3d8b3a17fa79dc0bf0186176279cc62f0c3601441084d0b82820cca654c1db03e1324e65480390066324a654cd0b005e32a279bc04b01e5) (ReplayFast.packedGroup 6 0x327a7e5c2bd03d2096c7f2439b99ba0e6c66581571956091c7e58ce487cf10b43a083e68737337415e815719560e6c65c8cd5200a0a4464a842b02560c2a802c2bd158210ac1fb8ac287370e6c66e47bf82ae32ac0ed835319d6327c323803d03e50e6e15e81e904fe0a043df80190c46088c65841ef99aa0af40f78ce7085a1d041f541efa006337415e81e902ae32ac0ed8643200a33947e5839b0fa6211c3d28f7503dd3f2e0ab8cab057a332c0f48229045a32c43318cdf19323f2c1718cb89f9709fc00c82229eeb055c8038caa873733748028ce50312400c66e82bd199607a47ba8cb907360d841b48fcb19610e6e1cd841120130c1c181811f04b632641708cb09eeb0af40f48f74a00b0af40f4815719564014803c293053a32e47ef8c94a00b332c0ab8cab048e190c0c4900303b607bc3d088650fa20e861d083f9073d400e665815719560d246754ffb83d20dcc7e5c66304b6088266fc66304b63ef215eccdf19620af467486670d99337e7fd8fcb19712ba63d088650fa10af615e8c950576335215ecae9057a339a574cffb197202dc0ab8cab007203443428623051207a40ed869d0c860b3c57483a3075e09e466e87b110be1e8c0f882e305be08a464c8fbd19612ba61448ffb1972055c068869d059e2ba46558643016e00e4342862b0c46332c0f481db066a0cdc19c836103ea1e7c3d0886310ca1ebc3e8827919be337417182df07ea32646588fbd04520e7266fc37319620b8466f4ae982ae32ac32180b700721a1466581db0026050464f834703ea1e7c3d1842b10c6217c3d7884104f20e8c57483e9063e3dfc6588fcb85be0b8466e8cdf838a3262574c1571956190c342862d0c362eac39986af096e13047e58cdf0bf22ba422b50018be215927ffc70f1ffb16b434087189ff70a8c66a4fcb896e13047e54ff9818e0a0a7fbc433098211127e6c04b01f23f341f74ff58bb23cec26880f899c7338c66f4ff38e820fba7f8c8230fe13fbe0ab8cab05223ed215ec2bd19a93fb630c86cc9fd703e47f4c4d309ce17627f3c46309453f963df8cb09fc705047f0c04b02c93f7e060827e9fbb1a1c3574fdb88de19ca7ecc46500553f5e219855908853dfe0f486230c56089c00d833699c332fc0f48cb105b63dfc16c8c9919d233740638ce09fab02cc06b485d8b4616423b6c071044918d63358590894b1db442e42078d121b020abc157040e32fc67486670c6a095c67286d9094a1b327e9c1b3036200aa7e8c06b044d055e0ab82071efd3f0e0a081648efb21943be4fa18c561b323adc75b0019055e6658207197e055c2098cdd19aa0ec47d081e31eeb0a0434a8ce882af3e840ab820703c63dd466e8fc319623f4400c80c1018e04e44c48ce90d2a199c1408407044d3f467e18cb10c6a095c6728fa1040e32fc0f186d91f0e339a7e7c1b107953f0e1038635042609b46748f8d8d2a3d2632e86cc998b07741b283168d93194c3604157840e32fc0f1828902ae186c3298ce705360a3c64a8f8d1971055e66a8289040e32fc37f8c9f02ae00b401b803f192a337c3648ce7051e331465c46c989ca1b22662c1e3175603047a480f882af0a2437f8c9f040e32fc0f1815719ce0a6c1478c95197201340608211198a03e279cc6970bb133161a88cc519d603040f18bab1e7215647e14f39896e339c31f80c11e72078c5d587670eba3f0e66f8f4989c613447a486970bb20ee413f415785121bfc64f8f3903c6055c64a804d04220d446758cc51f861b2425b84e519be19143b3875c8d9301345d580f90d923f363a2873d1e753f0e2aa855919be116e21a84e508b51d7621986450ab211120abc2890dfe327c0ab8cea8dff078c02883570421055e1448207197e0a3465c81e30d1e0f2479c8bab0292055c1088351198a1bfc66f8fc30eba1ef27e1c43508b61b1c7d58fb78bf22ba62d185648f7b138426785d88ebb1a3c0f183bb05011bfe09d86eb051210cc32285590ece111425b80d50d8e1ccc37f4157840e32fc1468cb905123ce40f1801100aa2ba41428cdf198a0e8c21986450ab20784375813b06361ef43ae87870fd2055c06a84448c6b3ce41038cbf03c63edc1448f9f19be10cc31a820d04160044016804d00a2325464f828d053632e46738cd515d21a3c1428cc507b633ac36386450ab23f3231acfb705123e7c66f84331e72081c65f86350ca6339c675829b051e325465c8cd5009a3f0c060835706a2327c66280f90ab200fc7e6c4b70ece11127dbcfb719a91e4e43187bc8edf1dbc3c9476b8ba613ba37fc6ff02ae1dac42d4fcb88b6337a7e4c43508b53f1e03885909f8b19743414fc18fde3efe42388589f6f33ac1038cbf03c62eac7e08357193e332c7db804d057e08347cf864f19be33942ac824d1f5a2b127dbcfc106a233141ab8c9f19d63ce40f18c95006e3efc7cf8cdf086619142ac8767088a12dc7db84c119ce194c347820d0d8e00441ed82848ecf1bac3f7876710b21bf27e0cf391f52337c7e0865319ce3f0c64a84ed09823efc5734fc383c6013415f82089f83078c1058fbf85523eda7dec06b04453eee6748c99018e1b4a7dbccb9040e32fc7bf82d71f6e01ac64c4fb7840e078c7bf82230cce33a2422c76d10893ebe43187aa9f53078c02a8655041d3e5631f84330076130422286f70d5d)) (q (ReplayFast.packedGroup 6 0x2c144b89073081a418483781d90212047c0908b010da20bcc2918ece909f21444275073960a0f6c572897115de0e248378a03029a41c60ba90268ac3112c2b04fb78a9a3eda180c30120e11f1e0d181b8860341cc180872b035e0f341e581e920c20ca43e38fb9830a1c3c1c247c7818e01ac7dc8fbd0c4e00aa180d07306022bcc1fd907c860325c483c8971060241dc1fd87c6a0ef27fc17883fd20ed0c060e4897106020bc41fe8eb8a0e70fc4206907320f941fe2cc9040a0fb25c457982f10e120e3483dd01b083941ce206897120e641e61c6839913fe07244c250298a9a17e48145077a0923d423e3c5e30f8d41ce2f183f112e20bc420e87db0fc621d44178873105a1d3c7efc56f0c051f1e38482f1042a10743ed87e310ea20bc3e3882d1fbe0dba838c72b12e206bc8389073079641bc5018391072e2bbc18e8ae4a0e725c42068aef20e6262283ac87d200a1812656ce5904a232b2839c3910392280a838cb05035e1cac83983cd20e2418406381850e1e23a414186231f7a0e12838c971160a2bbc8378a030e12101410a9070a0e725c41f8840d15de1c2410a907120de280a838c1750b3a0dbc3e388750f1e064c0a4814f0ebe2c0a837c1c9131141b6178841ea0d708541b750698bf61d1a833c14f037141962a69028a0c7058c0ae802aa0c3061482fc1af038d417639284030e95416e0d489f2a0b316342c58380a0af17e43a3505589561762829c82d105e1f8c673503f8d3a1d1a1bfc5e10e3a40fa1bec37d0b1e0dfa828c5c90b960f2a827cc9508351f263e4904d90d61f5a825c8750f8d204643a88110af541267c7841c8acb169c2b250478fce1f92822c87b10032144400504387f21062820c14f032540fe3a5903d9f02180a1f9c3f3083140ee43a8873157940d61878f4ca05305842b24ac9869606422ffc59b0a5617fa563c1091ea92b1633186829587014401549f3829a06e24b8c9f3039e25c255fc57703212af63849028947f193c10549f3947e2b0c55e8abf206a27cc1c7817515921d4c56390270292053c562875f8a9a1d7a81cd01910492b0643e874c957b2b0c51f8abd158240d44f990371ea240e45634f518bc63d4281bc72520612af681a89f30e1e2b0c0c2840d07020c7455e8395206e40e60e88970a06f27cc5618a3f203a2b1a81ac1c912e140ce416882f10a61b92800c5ab0a9a4002818c3f7205940be7a8902d904a40ae43a88730e9940a6202874a8f9721843e550278bc616747a890258326408e414902190c21e4280fc70d0e1618ca564cac90e3a33a280ec3fd1fdd33a61fd8ce91ee9325664a8872a0371f6c80cc87510e61d3a7f7c5e31fdd1b3e28386cea02f012c0b2802101f13eb62a68faca02b042428850138a9a17dc2b250118a9a1592807c4470ac1403629884ab09d5402e32586c0a013129c27850078a9a1582802c82f1059400e34481569ff705041974fef8b3a3e4e7c986029fdb06a40dc40af88ca1642056c0ad001e02ba7f2c38f08393f7e2b886029fa320ec3394fcd8e3e1cd27e5c31d07953eee1c5836c8f9b1f9c3e64fb59e823e4e20c8f8f905a20bc3f14f678bba3d9a7c0c8251eff21d44394f758e120fec3a54f6782a2332a7aec39507fa10627a8c59d0c0533ae3a58ce990e621d43ed841899cf0bd420d4ce388c2128a434c86b10d121b643688090ab933864138f40901b2034417886f0e69337664f8f40900f201c43588270c05202643088089997152c2ca855d1ece3d0265fc869197321ac43b4cb1901221843cc81b89957165439a8603193f3d744344c9990d61e5a64ac8750fb52eae38e873495c70d7438c80470c9e08323afc5f90ebd07c602081f090b317dc22385628fe312cc7a847bf81823e123d5c0830f56218c3b8476d8d2a1b32335c1e50cd61db231ac70d0c691ebe315862f028a0cd23d1c1e707923e0414143a1809603e20abc64b0d8503ee1628fcc816302c467080fb016207a40ab83a119ba0dcc7bf8ce90cce08847a4826e89e71a3c06082b305090e860588cbf07420b5465c43a181f602c465f81e905ba3eea07dc0fb1f690e6e1b0839c857b198c7e840fb89e602c6801815719560e6c64a803901f602c415e81db07420e8c1de8fef197207b405b879f0f46218c42f87af0efe09e4342868719ce33a43df84b701b51efe7f686c2874333540588421057a07a45d583eb0e761d0c1d08cb91f2e09fc1f3c0cb0bb10e860ab80b1057a0c0c80483a104d50e6e05881e9057a0e6c7ef8cb919aa10841f38cb105c2326408a830687cf02c41cd8cd508420e861b9840e873702c41d78cd481f702c46658157195608b41238cb11ff6339207bc0f7002203ea058c431016107be2d68590816302c465c8cdd057a0b8c7c740b19f26335466e839b1f9608a40f79003057a0f9c0588ae307ea10b457240b1885a332c6728ceb06a6327c8018157195618f43df87a5108e21643d1885f0efe1e8443287d1057a0e840ab8cab193e00f415e8307016204ac64a43a182ae32ac31e83eb0e661c040a783a0816302c465c80b701ad02c615e81e904fe02c406b43e7a00607bc1cd822902ae32ac66e8fcb19ca18f43df87a710461fc415e81e91eea339c7e18cb9052232543a083e70d8a0d4c25b84e519c53f0e34782808f7f055c65581db0f7e07cc016803d1f86) (ReplayFast.packedGroup 6 0x2bdc4269008a1a7053c2f485991e7a209c7b2855b087620ac4278c99104a1ffc2a5881121a6402658385fb2011435626585d8a1a7213457b90610e122bba868c5bf0371412e825886a9037129c255881b1602200427c504b80ea296c5018b03029e17a42cc854b06023cf441288271eca156c21d8ff715fa11c482580d102263d840d48af720c22bbc0ba87091021412e52d8a03029e16642f48f3d104e3d942ad830100ea10ec7fb8afd08f611c4276869d14b6280c2f48f3d1056213c41287ff204604e417586e6a04703f408484ff16013fde340849e9f872c0c1808a030876156c0a88ae51f8609bc340864d08a53f0e0ff81fd1f913e663b0877e9f231c3c38c4f8b80c2019c2884ccb8722408a655c0450092158a4f9c18710eb019c2c8486b83a22c12432c44f200d218e35386e690c305242b3485f830200aa180c30114b5215e2198f8a90a31a2436148478bc232aa3b3c33f0ecd20fe384904a9073177466548358bde27ca0f8c64903e120ce0f38fc2905f19047fb431580463e420f0c1e10629208e0ed8f988633078418c431783c20c5a18dc1e1063509e60ef8278888310cc22044438866110a222c433088907d60ed81f48abb152c2ae41f383b607ca0f6c1db03d9206641788188ecb20bc3b2479b905e1e6a3b0c85f0ec11dd642f8774903b219440e482190ca215a3f5c8650fd51e8643287a08ffb21443fe481390c2204a40ac86b10291fee43587fa8f7321ac3dc481790ea205a3eac8750fa91eee43a87ba8fb31f6441f47f38fb21fca3bbc8230eed1f4e42387d28f13211c3c4461790c6185a3adc8630eb51e1643187848c2f20cc30b481f9072185a40ec8350c2d170e41085c2903720742e14819903e170a40bc8190b85205640d85c28af7205c2bd4813902615ea3b2c8150af500363b2800c8ec31d8400650cf8cb6085e0ee8216a19b008419a500f8b4617dc80745618bf215827fdc1e91ff51d7601f875c857b079415e4ff983ce3fe27dec1e51f791efe0f387bea197199c7bb4f7383ce3dca369c1e70da508460f18210841f078c1074453886a114a22cc43508b11bbe2a886ee8793079c1e441478aa6051a105c1e3041508360f1820c8413078c104422583ca0892113c1e5044d09fe0f3827e84470794111422183ca088210fc1e5043d15a62a685688ac715342b145678a9a159a25ac4390969115621a845488af10d422b446d886e11b2143c1e7050d0a060f38280850b079c142428383ce0a0a19ac1e906690cde0f48336866707a4199432f83d20cba198c1e90661342e0f48d0aa0c3103483044f383ce13ca66fc1e519bd3e5e0f38f969f4b0a847d250c980920292231c4630b21426623085350945422e29190992115408e0ba859d032a408c79e50c7895613ba2b0c54d0ac1430e2308590a15710141bf507786960d34713507189161642820c70f063a10340c28380a063129c06884eea0531564623486d8dee21b2579c39120e121362f78fec86030c040e889888feb1b9442687f490db152c2f7886c86030c043ac4ae38c9e1a0a51fc17d034121b639a815310d91f962f4814f1fd91e5e0f18a3e882b0fd420d430192e20c0485587970fca10541cc875314111056855879712e20c0457187e50e4a0fdc3a984148f2340840ca441594120bec20a8ceb0fbe15e42b788610f224102571d0c30fcb1f9483b8a0091df052480847978b6240c4855830112e2430c863838d07261d4c0d4897111de2bcc57582fb0e4a0fdc387817d20522c3c2f4841b0fb61f7443a886b0faa1e5c1d58fed061a052457181a0a18f25c485590310602430c1fb872505f6431620b902ba0561f6a861c75315f1430664a8416a06342ac18089710fca43023f3c7db08351f9617d872507ee40c420d856f0fca1d2c3f3887ea18307244c350bf8e521c9c31950bd8a6213a285dc5cb2173175c3a350b790c21fd285ad023031d42ce2cf8194a16320c47f6879d8fce1e72857c59d206121ce43a88730e9540c62f187252062180a855d0ab214142b643a8873213542ae1808af720de280c854cf51214f2094852c87510e6428e392909ca1431d4c582509f90ea21cc84ec4030e99426e39284010e121d2a65cc709206a41743ebccb90fad40d639284012069402636f84f90d3a402280ac4610a6a405284cc1091601425e2d39028a12b03ac015455b8a96156a849c45f09052136430884ca08341040c98b0f212305243af508f904a1812846c1e306b1422e294852b0a462bfc57e8f55160141ae1ac906b06b542261a281b88ed3003441187689f0b079c7c250878c9618ca2b2c54d0bf21592842c1b3095e1762839c149037141ae028820c86031d4c18047ff90ea1ffa7e5c72b07b63f2a7c3c04301e1065e0f38f86831f065c2b8818ea0971014835482d9efe2122180c30107b625c4839882d15d6412c4fe907787324072825c3db0392260a416d07312e20e4c4169085141241dc825906103b2042408f82f107fa1b44764504b92e2282457983fb209541de1f8840d15e6412e3848175042a41dc1b7904b0fb5421641681c91319420e2e085b5037120b64169072a103064c81087de905b178c4b8839312e20bc420f87db0fc621d44178873105a180c2b7907d87fa1d3a807c54d201d21662a68858a0f320c4823841ea0ef0bc41fc8414a0e7))) (q (q (ReplayFast.packedGroup 6 0x42aa88fca6714c644444ee8f41104e3d9485c8a55104a3dfc058911f0e1e1c74205818507020c7484e8a58a23f3d044128f7f14ae2af638e8abca23b1a6406682829f9706bc7e5511b809a084233fc6790cfe18ca88cc6890c65445e40f8ff1088144563538a5ea22708340078222a2234444503859d161d44462cc85951411443e3f987a8a21b194422b510b88da1642884c6f702a63742409c709102621e2883c69d087613c2882d0050c05440e05e80f0a20311842874735904e32644348734811f023c0bd90e6a1ff1c2c37750fd809e115287dc5d509dd2bfe22f83008a4b17742ca8525087a2bfa87cc1070055201e403855ca1ef116432884eea1eb01ac11350f3a1421d1a837c72b07b61d1a058d06f016143c619586eea1df186430d86cca1db15fc2c681a0a1d71c2457b50e98cfa18ca873c5b10341439632a8fc8a1c7200441550e18a360c0286fc70b066143762308542a1b7174c3a350d7900221ec3a75045809e115a3b2c1750e121d9443e8748957f13e48228748890b12142418559157d434e2c78718a173179c0a886f70ab942862e984f0a133182c0ec508b81a213c2825c6810cfa115a81fc061014d02be00d816480d301a40575023a17e1762804c71d0e913f3602580f09f871c4419086ee9f4f16f43a44f99835e262618e906107960f1c3978ff8816302c44c44f61808a029a7acc02102c9296e0c08a5a9e7b031c7c24f0b88c21442583c4af09d52c1602484549607160c0e34b01895a176242fc18710bd02c60e880b08e7b1cf42ec40b1960a422c058480b814216b434090988ffb10f42ad84c30ffa202a57fc55b1eca209c3004819903221f257ec17f00552bde38e874a8e6b420c39a4aef80ea0642572c66f0e31296e18f8146940705fc0a348ef8cce089a476c3f1038d23ae3b4881e91d3193422b48e78bde3f32407c2191f4d1dbe06080f888e71a9c36f444b80aa1954108443f904a181a180c4a909f102c605888e9016204dc099812108e610fc52d8a030bfa178c2ce886b104e20a464c87fb216e4084180880f03210c062d2830102921dbc2fb8aff0ace10ec2258afd1f561214337826e90d7178c79e40b1816221aa240c31d06f902c652d843f11ce11cc501859d1e7a209441388290ffe326485b9021016206442bb9023101d02c65018a5b087e239c79e8829216e167423985a5060205240a6876f15ca171c2fb8567087611fc57e8fab09020d7422e845f01622c0408c851088ff0284477447388e611fc474c60b160911fe52d843f08e604dc03a847f1406178c79e882715fe1fec2fe85a50602112c7b0867d10c61d7c2fc85ba90c717f43ac4811a00e40440b18456889723a447685350d022c0413784a90b4a1c642c5870d09421d6421d844b0ebe17e426190bf0dfe40fa407c301140615dc0ba8aef20c22bdc4268b070bf23ffc4078afc88ff296c21f8473026e280c2ce85e31e7a20a485b85fd00ea16942a6830111d223b42fb853b0a622bf4580845f2026401c21d84d7089e132423f866f0e3209bc2c7858b0dfe3d6485c8758901f169438790070fef1c6421d866f08fd11ce50181d1160a167423945bb898a401a239c43f0fee280c47580750b4a0c04239818b02ea2bbc3878dbf101e2c0c2fc90070e321934262c05308ad11ce52d843f0fee280c4738f3d1056213c57f807506022c0c57e84c505d616ec23986e48b773cf4415884f105242dc41285a50b7619bc23f843b200e17e44318b068b773dfc38c8703102216ec3a444c5860210fc03a8a5b11ce280c79e88270ff62c0c57e87f715fe3c2c22e847108be2c0408485110272129c06884c49e170c0421f8a5b11ce280c79e8b0315fa20a485b85fd0b4a3d84337847f08763c2a7b0c5a504de3eac785d0070bf21d62581c5a511df1a0486b84a291d7280c0a4818d0ebe203e5838aff0d8a1a9c78547f794b610fc47380750602280c3fb8afd0b3e203a473c5ef0bc64284583480f90d601d4407481b9f32036a407c301087e280c79e8829216e20942fb85a5200e10ec3fb8afd103611fc3378f7f101d206e22e845f160204247bd480f8b4a1c64381870f15de2016202874e8fef111c7fb476f8b4a23ba21fca5b14062c0c2cc85e90ede04cc09b843f1f86434a21fc76f0242201452d8a031606053c2f48599060208a447588e70a7a14ec2988b0515fa2c0479e845f104a209c41487ff19323d94810855b0322063c21f817502e205cc577906115ee06a482d84ff1ec20e74059875b0f9d1dbe4028a5b14062c0c0a785e90b320c0440d8aff2096028457e843d0ab6202c40787f70ede2afc240481b90d6201452d8a031606053c2f485990a963cf4412882710521ffc64c8f652042156c0c8843b0aee05d4577902320c22bdc0d4884d1ec22c1c06885fb09d61c9440d480594b6280c581814f0bd2166403a900915fe412c09b8fc30c022c1429f853715fa2c0421e845f0952156c40287ff09f13f0e57f8a031606053c2f485990602209c7b2855b1f8610f457e90d98b5a1a0425090d78b161c62825ca5b1406053c2f485990602412c2ad8f65104e434e300886aa09710ec21e8ff715f9402652d8a031606053c2f4859920960484096853d0a7614c45828afd16023cf422f8825104e20ac3ff8c991eca213c2ad843b08f6434c0ba8aef20c2) (ReplayFast.packedGroup 6 0x1bdc40652618b4217c480352578a76495a0cdc19b0b212486392871d124136366c18dc50676363292fc6cd0a2d497612f820ca37346e474743bf877e176292dd2591d0e0a64737525985160a4c7595257886a10dc04f85af093949566978d4b051e3472929c26120d549461309230a49f16c42a784370e1e05f42c8524d81aa06d2153c2a70d85492e0fb82fd04dd49261ec81f706b1491e08184b30a210ea62f88562874f0ea42e083a6a48b003c0b250e98cee43a2348c65d0d2218ca921cf511f033e0484d445b809e194422d524189ae3eaa889c66304a6193c889523f83d2079c1e75135818244d291ec69b0c6548ee3118282a4730bb44b85237802a03e28d6c04d235948d630d820ca467030413f52318c9e48be026820ca0f341e47a0522d8e821d62915c663044148a6375831aa44f1a3c1d88280a44b193c1319223808e0832909c25d242548863d3877700fd487e04187770f4d487631186c2a4370994185521989521c748ee5217824a068290ac37306b9484e331806504494846035821ea41f0194111520d80ca482e3318222a413016c03f5207a3b21d3212cc25900ca48163338222a407017410b456d8d6a18ca27dc6050c0e16cc2b684faa247165489152018cce3ef2796c3471c7d390672083491e59036601d84410fda03628ffc033195147f634782a71ff11b3e34486670d9d47ee01c8ca8a3f300c423b875d23ef020c8fac7f30ef10db61c5836ca3e7148c27e4b898a522e225c5c51d0a422e2a5c4c5230a562e228f8c6890d7d47be031819b237547b62d291eb8bf2401a8f4c44f09d1479e0858f62a04717ec81151e5892a19340248458a39716c40b090132396159a8f1c59b0a3e1802062c13f018a00aa8f0c59b0c0d477e513900f1451477629191d90e9215bc2ba860123b7438c27c51d990f621f4400900509f215b430051d78bc63e4a8eac59b0a5645028e9cd311c120a7476051d185020a1c06082d0a39f19f438c51cd8dd633128e5c70f02fa1c640d091c98092193424a8456a38f1a3c32982ad0d853986155804d01f1085610a84051cc12bce0a78af2a38b213c4155187a30e20aa8e1c5f90bf63f228e0c015004603c28dfc01301e546f671c8d55052e3afa8ddc045015546e671b82911aa546de1af8141066d46a68db91a91a3e0a4c68351a9852a46a28dbcd571c760a4474951b5852a3c7a8d9c0110042059a8d8c00f0036059a8d7cf151d160a546a751ad8ca608328d5ce371aa60a5c75e51a9853a37e28d3c04d041136461a28d90a34b3cec7e651a39c0639341478e12a3431a54140519fa25a416a8cec25f0411466e8cd919d05260a4469f519d9c420a54681519b9cfa37d414e8d1a9b6f36dc8cd8ea9051638828cdc28f05263812771c02102d936de73e8e6d053237d26d7cf3b22ee03c26c1cdaf1b6e38941a58d829b6f0d241a38db69b5f3b8c6d7834d1c2946668cc8d03051634b28ccc291051a38128cbcd1b1cda0a5c6fa50f58ca6082a2dbc04b02d906f633390f4836b06d42db81bca32b14a44a851938bbe18028c8c5df0a5218028c7c10d021600aa8c6c0c101e5462e0288568a313014402a8562a30f213c37148f183d2079c1e388f0a30b16f427c5181a00e46048085183a022401c0a0918180a605928bfc5c90b960f328bec54510b2150a8bdcf4722f2071c7b685d508d214428bcc58d03061444259802a90b3168c42c51778096013c2b14095812a022c015513f809a44fa8bac0bd021d45ce30e8330a2e3148c8a0516f8ba613a28b6c5830b1a12828b5c469020e14428b4c70906fd201e2ee8806a21f443c2204a038356280a8b3c777107945960d585d8a2c7141c2a15161808603ca8afc51b22bb12a427e515b8e560f2a57ec18315f92bfe2938afea2b3117c27c51578d4e1c7c39b51558c561b0a25ac4b50bb12036406855ca2a734e41488e78a2a33e6c3bf514ba296454c8a88e70a2a70a2c14b8d1ea2a30a44698514b9c12452c6fc514f85160a64749514d85263b028a5c28d1a0d452614582971a55451e2da8602a28b1c248a1c74f1f02180224bc49709121642330c6610cbe16428a0c8730c0144fe32982c3042144f60ba8192a27710f42ad4f7387963dcc1e3513980220a0a89ac2b3032d1f3613e86328f931f3443f47c5a1363dfc3e2436d82ea0c3c2008709206a1f241b6512b835217bc0dd511f829a409a888c403075533860a6912a90e721cc412416f993233820b4c16f002605a284fc14f204d42763318226a0770044053498b93163e663ab80b08ffb165c3fe4af9809a03c2575c0c700552826049802a931702c43aa898a9403102c1e98f98931702c450081cf13152806888911f01622bac5048a0b1e8220947bf912113fe1c3c205818507022be4500871f21392be618e913713f92bae888911f016240ec89a8b1108161c3c0c28381029e2bac57c884d0e3e427c3ca4aeb863a2bac89bc71d10d944d605881cf131e02c47a88827029e3d9464c884d2172261c387840b030a0e0418e8982a077447c058903b2267073c4c651319efe1d2281dc0b1039e17a40a78f51104e32640dc89850b823d4481d88248d931a3c364512f826e13aa896cf5f1ea144ae1c58192a2530304141512788721762892d0051e81448e2ee8600a23f02c43ab80b10eaa447c53251218e12)) (q (ReplayFast.packedGroup 6 0x3ebc3c992030c1e0c629bbc63b08f6021c8fad1f508814dd67af884ca6e7011c9b8c64f041d1d162a9854d02d91cf63a2873ca3a7016c683c02f010515de008810e8ae3474c68344838ae215dc24150658b4e41929b7c69705094db67738e3f06763bea27ec7ff1efe13f29b5c795109a052480052b39efe1ffc9598748a6d31a3c34583cca6cf3e1400c8222a6cb0d4415483b326c20cd401092769c5b381c71682371bd136166c283451c65474e9b291d3052e355a9b2c29d053234c2683ce3b1a0e474a885c63522150dbe384836ea6c71a5c14044ff827e059227ec4ff09fa15d47d35361802600441d982a9050a18ac19a48578c82130442b535f805e18dc260935d88f611029adc37303794d6615690f8a0eb41d4402535782a633e29aac68f1ff14d4e0be930f8e1e49b2379c6450de6445a8aec5e10c0944ee2f0930e90cb169443241b18a3a45720a3c1b1028d1afe26786be8b2f165c89d40cd8d320332242c59f090936be2a68dae90af00ec42b517982fe45e29a8c4ad0d354d3e34084a0a69b15d43a4534b8cce1db2812d0250c0d451e29186049eaf451c7ab53498e3a4d1e1c38ce89a0f0a6c6835345a1d209ba9a1c05104214d0634786c0a67f4a943a3533d875e0e12960d2c1042147ce2df91f2a6771cb439790e91ede1c3438c5339887210d427853378e3a1cda564cac903294cd62a9855106652b1632782571589215642a86f8a6671d3c2ba9184a6631c743a6532f872220fa93fc4ab24fd4cae7aa8b249587203c561932a96db14ac5b6532d8b5a1c62995d0e905fe09ba994c5a52025332e03e8ccaa64f167495e52b38a364aca956c69d25593e3e7c78606941314d450440f5809a03d2992c523165d4c8e25780cea24f153c89353218bc21cda98fc52b13714c7627884ed0956151298dcf291d2e0a3c76241478652051a98cc9c3212e26fa98bc531262b12ac28953138d7a1d1a86dd0db09dd4c462a98551066d4c3e38f930d8d521cda2b1c4510ac520ee3f5883aa61712b41415309a1c6181a5b6c52316d94c1e2338590a1af435c1805305900a2c52981c80514f94a062ef9280a6031af4058455d829e1572968c6bd01da0f8c96852ff87c64a8a97ecf3b01f14bee80885690b463eaa5b5c52b0a522daa97cc6511f914bde67592f58fba1062979c14125e301440b652ef887a24ca976c5fb20dd41a634e9068a5d7086403952e985f2106a8c4d04723114b9e540843d14fd4b962958606a5c705247f652e188be478441287ff21c1441688287e2a5bf17ec07686bd255d4b767e18f450e8d4b6e7c78f4080af16bc0af80568fbb1f7464c9082a5b307a40f383c6a5af052442652d58ca2401a969c04b02cd4b460fb82ff05a13dee2988f7aa59f188c36052cd8d1e0f22965c62f0d814aae34e9255052a0a6c73745e78bce4aaa964c06100554b1e01981f2a58b04d418450f7a1ee13aa87ec4d921f9215630b8854a58717b406a81baa46b013406082ab246a0a0a3c5c13b0f154b062278568a55f12ac29884ee8f171e2c3e1518985f2107a655d17701e5113695784c280af113465591772312015a95fc44f24c14af62f08602a3b7117c28f91daa57714142c852b98e26118a07ac2ab01e94ade3288452a56b0be493952b19f564ac422b52b38aea0c027ecc4371fb14ac632882c8898f1aac26352af88764982956c43b09854aae0a8880ca52707dc17f9292820f041c01552a98d721d1a234c5351ea5041e42f82190116041c23480728ae715cc180525f84ce0af41374eff8c4e10dc316843924bd39067208efea1cb015487252a788aa114c7d580490c9a09ba952c05121f14a8e0fb835ea36f46dc1ac52a18c9609ba94fc14106694a76310862f0d854a6e10f822100de18d294ccf7f100903360668286a2ab18748aa52979f2e176294ac68f05094a4e045821904cd4a460f181e7058d4a3e2c08583070523a624688e88d7f194434686bea51b1a3c35f528b8b02160c1c0528988ca024c250528780c20292942c373066d20761be838503020cd21bbc269103a09ba1bac37706ea1642941c6510ad14a06254851b23b21d3a87cc653042103d606080f48207040c87c527f88d2145a93ec57f00e5491e230885ca473086401550dd8942437424f4a0988c2491a40ec065044d0eb613983ac882f0bd41fa84170dca213c3f046a582920d7a2d4c2fb247114ce2d4853308c2126c251804914111a8635286a1103949ee3058f1ea4f307dc1335277850a186c1085275886e153c2c852738d561b8a938c0e301d200aa8d1d1a324e20a641458ea2a4e33b541498e789d3734e42ac8cf29ceb39d414d828d1d3539d676582951ce9051e0bb8146a4df05ec039526d83d207941c1526b8b0e154419a838293a33aec76285591b492366294851d13a1232646c88db0055022646488c50055021e04380010111455e29a8f0aa277179489d4ce18bd6455a423c17519c11bde37b8846854f1a3c1534b8b8a462e2a8e6c33f2399201638488049e5b0d2c796514d85164532934c71d1ee9479e25991e69cc30304730519d808e467285cc0c704fd3f2e2068fca83e3166485c41db83b607c2417c03b105d0ea62d083a88ac3168c2b05185a30a1d3242ec54d10b9456628f9158a4cf06bc39585fb0bb1499639291dca4c716742cc893c901b) (ReplayFast.packedGroup 6 0x1cd293bc2a906a20ecc93b542380a208322bbc16d001e15da697cd2f1a0a0a2c68e5421a00a457257bd2bd0ade2bda846c59d22d141ae846906aa2e745cc107509d84ce4274137541f8bf64152a0dc38f2085459629185bca0730bd481a4f578b3a10643ed87df0fc63dfc81090051eae064a7ddc4010e123eec84d4b118e1210149404afb9efe41f257ac22d1d61299e3a9898e8a0b14143684a0b8e4a40d24c7d16514ce2bec50581cf131d2bb6008821094172c4457a904115da506c50580b1072a40e2533ca67283642a45054fbb8f923eea588d41b1416263c53381d1039e2c44058941d9ea24e7e1c7939ea2cb45945884fbb82ea0c3c7dd4f819f023d02845c69d2115506e0e4898ea83305842b348e980a623a28ebc161265140e68b28b110b3a299c8eb8afb20822bb488f83fd0af240e2a0bd02d1e8145960e8898ea21703f48305035a09e1d3240cc81920b93f1e2f490669e973f1c8854eaf8aa64592734c70f0b211f5e3848725206a1f5c3a84e639e960f4272bc25d241938367348de9068639726f6cded1d5e398c1158e2a9bdb395c70682331bd9395e116823f1cad4cbe0ba932ea82b32ec657822b1949494e92983589e6f02f479b535d806a4d72a09ce650486394aa08c53b09dd42ce03e90b29ae739546b982e11ce1503e2ce8846a81b0cfc9c3540b89b223a27fac04f1fe950263269044a80f1dc403f40bb83be02ec02d875a9faf169c803403f807e3f5a89ec13b2279462e02e865b047a085a3c6c5f723151296252878ca80b00640785229827648a2a01c7f30ef20212a00c5550df920be2ac8767105d4976023925ca7ff012488653fd805e12f49ae53fb8cb6480a8b3c67322ce02129fcc4c10ab228d29fbc2890d894fd614480f6a7e70edc1a886ed06694fc67cf8566a7df058480051d787ee475a9f6c06b021d462e02a918aa7d707640bc905ea7d32bf42c8539d8e4a1d322ded39d224514062de8500982330f461d836518214f9e36c8c86a7cb1c9c7e14fa79f4e45629f1c14f0ab540761ca901ca25b44b47f653e18b5a127281cd0391ea1157620183ac81e717a42ae40a78086029c00c80f2836f17a40a781b6a7bf1a049e7502ba0561062858c14f0bc616748588600a7bb418c80853db8bf217627efc4110eb12ba63ca8c991efe209c7ef874a873f2ba41cf53d9813206829ebc877209a0eb29eac6610d05206e176881aa75f0ff494052dba5b64eba9e9c5ad2185481e2ef851b240d4f462fd86bd21e54f3e2d684a2a79b141c36853cb86aa3fea1bec1e903ca0df29aec63b26b9324e01a8c92a7930fd497450b5a16a180a9e3cf970d1e0f9c14253c586763bc29e1c551066916a62d480b105ee25e29e0c0c9021d4efe315833681bf1fb406f40d988f603629dec17b10e937ce14a8df2a59f186496752c78c8e4b1a2bdc79d0af5197e32f866109224eee2d2845883df1a0c38781eea29f194426b8541221a114c0299000a29b3c8479286d71e4d41de83b914f229a39c283bce091c760a3c6fc4efb81ee17ec79d4ed99df636e270bced9067e0d2470b4ed99c4e0d0c76c4efba0ee3bea9a6c2610f2d47ee2fd86bd20dd42ae19290fe907700c431c847b0ab2110c41d867297570ad48ce49d787660cd24eac643053a47ea4dfc7ff1efe4d3418049b38e1e0e024ccc17d070125ae2f7930c92a726cc4b5899920824efc4ea89a7277a254c2ce9397137e1c243aa90ab13ad25f6294860492d74e5c4df896b0396254a4b5c97d134e0e2c0ba93bf13aa447c4b5497da72e26fc2179397137e26cc9dd89d70e3a25ac9df89d50bc6167495e882710d21cdc5d5814d0e1e101c0c28385067206240b48db908620e5c1a48da512fa361c36c82571b954efe9cb8757137d32fe65f8ce0936726cc9df93bd12a54efe9cb89bf0eae2754851887d200a3d444b553bda72e072c4df43ad83520eb29ddd3970eaa26fa7a6c71f1e99481e2549206a7730e1c20c53b79ea24ed694c8824a767441420d53b187fa40be38e85e1205d4ebe1fb84188a0315d428053ad82924eae186835ca7531c749cd53a7960218ca98ac52f26294e96166835705954e5e17a83fd272d4bde38483fb25ed4e8e851887f208e10529d0c07104450fce2f0859d220a0fca20ac2f508294e7e418904720854e7627e8824a7370e3c6745399872a16747c78418a72f106c3ed87e31efe40143a7874d0ade16d438e860313ae1d4c4ea53958b1215f40d040e781ce03bc01551178866445a941d2830ad2404427285a320894e4e3318fbca47b153c2a885cd0b9e48f29c8c64d08b14e3e25d847708813f0614486c28e033f04380538d8d0e09e2335c6630449129625286fc844b19ac112806f0b214e2e14988229dcf006400880a89b6336c46c38e3f068a385a6d8cee71b620d0c6e84ee7869a0d0477340a5803200440525389827605529c3c6eb06314e16323834d007a07ca9bcc63d03e544f61b29378960f08b40f943f3871e0fca42cc38f227919a62d78fd90056024424e4481863a12041c086691f79015e04f85af0bee111c42c853b00ae12740ad8fd901ca2c1a9c1c2bf24613f761498fdca1bb4e0c86e8546a70716b42d58546a703006c010810ea1af147486b537f8bba177c2f18aaaa6fb078c0f28266a4df4a6c937537b9f52083c32784a0a6f3)))) (q (q (q (ReplayFast.packedGroup 6 0x18c62f187348ad30d542b4451f829e201a1bfc5f9116d007e1bf801f0a3e22822bac18903b1147e0e688d70b5634cc28f801f11164e5c440888300530fec384838f02ea00a228fc01f0a3e1d5c44b451f86fe228400fc37f003e07440e7892e803f0dfc0e881c91176237c00f890b0e120fec1c7817500524ea447a4029a0fe40643c7401f83a20dfc46f81c91176007c48f851f096e10d400b862d0052189c69990410b4a16b447b81650daa24c40a686311ba9147e21c854f03a2072448f89331176240c3a588df24ce498c49e893f029e1c7440693a911ee4104485437f913e0dfc28f8813003e15d447f851b0bbe12a48ec83010e9e0fec47c8d330b5a4b8448b48ff913e007c28d891512521d54490457586fe147c409889f0a36177c18093af250210142ba80fd10e713f48474575a0c2073c47f43018a36177c2b785750c02438c180481390e6007c48c889f039e24941fe881320ea1814480882520c203f427e48138bfa176c2da85e1116e204a494c5df095247644df8749104a15bc300451f86fe147a491c1cb0eb122c62d684a0913b0fe47f2451f913e227428f88a70bbe486228fc89f113a10d48f689530a3e1d5444b451f8a36448c41287ff21c215d49d7437f9162147c21c854f24ce229c1bf88810b3a4af441288271efe3d94491888703e2240c4a94923a0822af4445437f914e10d40e5924f112e222c38483fb26920dfc44385951c66254a48ec7091f4d22f61fd874e9163147c00f88908a3f22f400f851f1162227c00b862d0052189c2918923122e14ec468890302ce24740a786cb1bb1248e00f88bd11a2227c00f88bd0a3e22c42f1914712062094413891d0ffe32640a790d122b1147e45e85fd003e227c92b891708be166c28f874b03aa245430088250ffe3dfc92788f912370fec8c2490d826e04ac27549098ce2424a481c43511c716942fb900691b717dc2b448d58a4613f245ec1cf0bfa10e42a792670eb122e6202908c915f15646e6486b8bc6419a409c93f240e24d23ebc72507ee40d23a8c3f71ead18c6977893c8b27148c97044f79b42365c1698d8e87e736346c1833f0686361200fc01f0b260fcc44f872509ee24bc45a859d0c6223fc38484010e9645c2318c92f030a34cca1b85ad1246147c46a90b1125513de0e7801f0c4e18b436a840309ee220400b8029030a102ca1b888312a6059c0a78dd289ef164c450801f1102222c384905d10fa4014441889f0a4621aa00fc5930746227c21a862d0c6200a40128627003e16c40e4881306c20cdc3a5817924ea1c0c450888303521c9420087510fae21dc4438e3312a6152c2ca8815044e043c36a88af09ee4502457cd751af20d946b648ab9a42382c6fd828d1a11218670b936c902716c41f981cb1a6623fa3a5c74b11be17bc2f488f48e971784481459387e61d5c0e8889687e7164c1f9874b11760744440474b8b2607340e488a08e3f0fdc9ce459387e610d440985e10e3e0fdc455874b115e426c8b488770b26165464c88b910c23fb23a5cd330b2640dc95e471f8e3e16c40bc9275117a1d2c41248bd8b6205e493a871f1e8222f43ca874b9efe1d2a45ed24f0b6222f42f084351fda05242b388c18392254a45ec435002e00a4012801f11b6022471993491181204e1f98813117a493c486909b10fa401447189038bc6177448d48e3a28e227a409c3f3086a47b440988b90e4a0fdc439902d224521ce291889e9027227c2d8817924ea1c0c927843523da204c484872507ee21cc7a04813886a47b400b8029004a007c7c088c90bc6426c43e9005228d1f960ba881321350fce1f987e511c6246c1fb939d10fa1d4c48147e587e61f943928939215e23d621a89288fcb1c943f243f3926e1c7c49c83f3030a50dc9d8893c87e7005c0148025003e0fcc21a85ef275223d448481491f5924e62d588d71a664e6c48449378e3e005c0148025003e24dc49c85ab1a664e6c044493987ee1c7c4818ac0926f1c7c3f2c7e50f2a3dfc1fb874c8e971c0c1fb874a925324fc8f6893c923710d400b8029004a007c46491ed11c5240e802879b0fca3d0446f48f5802e00a4012801f121644b404443f391be0fcc04448d7886a498244fc8d7113e50c245bc72b224d227e46b942d116e227c49485ab275239ca2f3c5990bcd235ea1688b7113e24a449c859d11ae24ec95e8825104e3dfc64c9269120650d447a9419126e4104a19891aa833227c49488d7127650b445b89390b3a4af44128f7f24d2506448154378b4a1c3c93a543591ae24ec44f8929285a22dc49c859d257a20947bf92691206209c7b281f1126e50662d28d329ebb0e5496d48d7a85a22dc44f89291272167446b8f51104e20a44188c992042411ca0c891b0e56449c2fc8937029e21644818fcb1eba23d2a0cd42d116e10d43f29418a8671f9446b54318ea624eaa16d42d039a24e2a16d24f120650b449b942fa76a3d02a16c89f125210d48f6893b269238cc47a5419a3da24da893c1af224d38ce2d394189b1b360c6c6833d068238ca9b9c26326e5227e0e7889ea15b42b43ca4e73920634ce387818524e934866908297052239ca690cd3305163482682cd051a3a0a4c6a5542b825a03daa14c05106ae0822a13c349258d509631c847b007d1be637587c11f7e48a437c83a30e660faa39acf51029a) (ReplayFast.packedGroup 6 0x62c1b3857a857b474c043808317a606340048be506a630e4613938706c20af21cfc663184a2ef414b81eb0a9a09748f28971185e0b2c325868308de126446f84bd18610da636e8c30845f01242a684590ca2108202fc05f17ca0e7c1b48c25047e01040008c0f045e2e7c042854d04ba2b2c0a78a40873f08bc5cf805f17ca00f40208001181e15341b48c25047e02148f29213185e0d84324839f03e5183e305854688431b6461a4369845e2e7c0008c0f0633096461b422f80be2f940208001181e07942a8854f0a9a16242be8075048a06340d089f5141e30e49c285590f4e30bc3bb80850cc6096c3268c25025e18cc1178bbd052e021c4fe846f0d6a4a9a117cc2503d630d414c82cb13f904be2a6804f272211bc04340858b0e15f438c405f808215342a98005177a00e40b68169008a014c0c48b9f185e091432481f30f4e1ddc4ea8bd300be30bc3248041177a00e412281f30f4e3fc40008c0f03d617342e28c3509e20a74260935f15ce30cc66f82ca80bf01042a681690312154c0b68045173e09140298c2f0c9200145de803903e610bc3d387770f023fcc4ea8bd30a9a0a2403f8087000e11dc06d8c31087a183a020c3491871001602587448003084c000800506720cec18c87fd18560ebc613400586d200040028365184e15441b08553066e0ebc6154005845e2ef40028085185e01043d387770f3e3ebc000822d03d630ac02f8647173e01740e28bd305b6309421082bb060e04bc04184771861191e3d48c2505b6191a3d4c4210576049c90d405f8426161c2c48c330cb6433c901805f173e2f4c6c2811124da2394134842105760c1a117c005010a30bc3d3822f1fe217945f28c390a9a1d742ac84bd12a604cc61845e58a9a154c0228d78845f00140428c2f00821e9c3bb879f0f26000411682130a9a161c2c48b9f00ba08bc03f8be5031230ac211816906a630e41c18c27239a0e8c20740b99862153406b80e1016602e426085e517a6183e09089528c1b17342a685c50c1d02163d38777010a2ef43d4854d0c1a1f645cf848f08b2186430d86cd186d1f6601c822d0a9a154c02e822f00fe2f940c481668f530004116804900a62e7c5f2818d13aa191e0e28bd28c1b02145de8039045a18340248053173e2f9402e822e8c1b1ea43ec87a70eee17342a685c50c1a30cc32d867308de183e87b84548c1b15348f29391173e11bc1e9c05d010502163d487d90f4e1ddc116854d009e183461883d3186647949c88b9f08de00cc02e808511ea06246ba8be48c1b013c2a6940b09b230cc22a865b1fb50f4e2a6845b0dae30d2002c3690009000600083698c8e30e2000c0010f5a1e842c3858904260e1418c8005960e00b4019803d173e360c5f240018b0e16241098385063230b41b4822d0a9a00143c9879f0002433c10b8c330c1a2c1c0208033185e47945cf4001845a1534000805d160e4de45cf864918664794617431986720cec99a8c26800b30b400282d91b1a3092002cc2b185a0da4116860d0c1e0f4c6138319198a001458387a507ea1f4c1ce43d38cb630cc3068c2d186e161c2c48213070a08b42a8855303d20cdc199835307a60f6c1ec8be5187224dc9c28c350f4e3fc46c782d905ca30945e98307023608bc5cf4d8f8a9a017c02e8bd3173e47946c28c2f177a13043ae4d8d985610ac61683690b0e16241098385045a15442a98217240600245cf81311b1a309c19b833307b20c1a6c6cc2d06d2503461c4d858086153c2a980bd2591360e2a685531af306740b34d758a9a154c9694d6d97da06345d34d35973a06345f14d3197ce06345d04d2f8afa1762117c22f00660d1c0c69221160d349e7608d31052a39c2690d2ab24aa0a347434d09a5563aca67fccff052e0a6c1468dfe99ff33fc687828b1a4d33fe147829919fd33f614b829b181133de144830699eb0d249e24c7d898231f2666c4bf18fd330665983af07e5142e2c2850b0bb132ee2e6850e99673b647968d87069237421e0d31d0a8d0efe1e083be995f1d1c3ac4cad8282059a650ce9b1a69324e6978c931c0e0a346fb4c93852e0a44737444388f6110a57ac0bd022e141c9f64ac1806a4dda46fc04111bd275601792088a3f165428f49a78b324f8a49fc641271d24f63218fdc8ffb154c3fe48ff8c9223fa364c2ad0d9124ee1229426926724cc93b4939868a48a249bc689201524d603a8c9281e71664079403f8c8a00fa499c35126c11c46396871092633bfc00f492f856e4942495c2b1259924a616191ac90cb17dc43249259f7a188c7fc49218bf64b7248cc5f921b5245e2fb92c08ffb162493545e58bca1ff2485c59b25c91c4638890f092030d5c028816491ff010422248f98c46089a47bc043220523d60c6808491bf192488781da917722ec8a889d4917700e425f80da8ac708d41199414848f17dc2b1423b8476091c656824d049632ca123c23b195e394c1278e64847708ec1238235046e3332123c23b197608f4758423b846608ec11c8cc08463091c1188e2d046608ec70742479176504c11f82471cb122ee6f48de5049a37ba118c22b04622bd245bceed1bb60cf478648a199a2328419e8cc6913f1b6c6d5488b99ee33f419f8cf490db190c8ff48138f0a1dea406c3fd2661201e85789a70e97072450d47358b164f3a36ac59510d9)) (q (ReplayFast.packedGroup 6 0x16240d0854d0b0a281c1cf8ba500fa2c244a9857b826e12721cfc57d0b1206842a6839f140d15262be85890342153461e8be71a623e7224cc2c1057230fa1abc043057a12641ab8ba1056a2e9a1abc2bd0086126406885c508761734278854d0b1215f41ab81a10a9215ec61e8c431a624fe22bdc0d10b8a10ec2e684f10a9a0ad463893f9031a316a1abc35706aa31c4322803b000202dc260868718961bac2bd877f01b515ee219864f0002077c3b18837088219642abc46f0d0515265f382b517d9126632785890afa08344b880510342002c1b38beb17ce108611c911317c50d9e06885c508761734278854d0ab2281c585818d0982318a005c0d10b8a10ec2e684f10a9a2ebc0058b9a80870af421d80d10c9e00042e6854d0b8a0bac146836709e2108424c8baf0982010c1068b0b00a215645cd4043975e130406885c50876173427882cd274a0d441ef8b9b00862e8a24cc0d10b8a10ec2e684f100020a34175854d0b1215f424c82cd274a0d441ef81a10a92092c2ab8bf30ab206344fd455789820bd456b454981a2171421d85cd09e2318c5f58c490982010e2ac8042893303442e2843b0b9a13c42a6820d12e201441258beb0016318a210c00104ae108423cc2d31829108600082bd04ae07dc210828d0a9a16242be8479029215640c681a1140d11e6000864f04ae07dc1698be30dfe305a210c2d317390d9e000828d057a078c2a685890afa001c1b3825703ee319421081490ab2068450382d31a691086639835717e90d9e15e81e3000e00041b3828d18e60d5c1608beb1736092c4b84367851a15342c4857d029215640d083670582281c4b88c65073f0e644c54367829215f42c481a10a9a316c5d38d6d049627ea15ec367057a078c1b4c00718e50d9e15e922504c603441668131063310c418442bd84c6489421d80d10b9a15342e282b506ae0d4416083df09e20af418c8c4918aa2fa46098c3b098215641198ae08633161c2c482bd070603442e2843b0b9a13c413183190ab22fac5f38bf309822f8c119836515a10c6606885c50876173427882630a9a0c645708b7700860bc45f3431984c615342c385890982310c63182bd0706307c119836515a50af6131920c808719142a68ae10eba2ddc3b382f1187900062a6800117f230ac0218085244a4dcc8f282bf05820d5c1a88c2f177a30d461c8c2917ca309c322882e808730a4021808484bb161c38c4043973e00045fc8c2b06322f940c6857d0b1206840218c250496078c2e685510a9e15342e2864f04ba2ef415e82570cc627ec3198c390ab230bc8728f891f3e123435a84ee863315342a9805106ae05b215ecc0f00ba00bc0218c25049630ac0c6807f0ee20af418c8c27067a44f218cc5510aa6161c2c48335267a0cca15ec043184a092c615800117f20ce41a8913d184d09760008bf90c9e2e7c0218c25049630ac02682bf2706084437f825706720d445f28c0f184e00c40c6913d045f0174a0341f384660d9456741558a9a16142be84a10946136487240b98a9a154c978404380022fe4021800117f2161c2be8c39017205540c5c2610e3105560008bf900a2161c2be820d025f193c38c40b9985202e45cf8be5006200045fc854d0b1215f40c681a1025e08a41298261181e30cc02e865b0c7220ec6178f8908de459a097c0b9173e06340008bf90a9a3e7c617855913f608e41288c0f222630ca05cc00117f2010c0008bf90b0e15f4912871880870ad4615404180924be201ec13502520b2a000c0011851001e32e8006801715642608b0a801304ac0ec4001800230aa003c5510a9e192c88c4001800e000415d812b08560c1a000c08500122e7c1228bbd000e01040008c0f0a9a198c12d8cdf17a6002c4ea8189031a2f948d8822280171dcc3d092c7187100260008c0f0632001e612823f00820004607854d000e002403285e5008604945f2803d00160a2414c80f7186a12dc26f845b186230bc32481f30f4e3fc4220846f08ea02a412e8c32801704940008c0f0086019411f854d0172002c619825d23ca25c40548c2f058a126446f8c35097630c2005c00b06d102e60008c0f00ca010c092846f01520974619822f185e11d4618800b80161082004c007184a08fc02081eb0a9a2e7c05c8009186609bc097846f08f611f461790fd186104be0198041047e07b43d387770002303c02f8c3724022f4a05cc0330a9a0a2414c8c3508b6002c6178c310c9211dc0f987a71fe21ddc220805f096e2f4c08980f680132e7c019823f0082000460781e50a9e154c0f687a70eee002402f8bd300d602f4015804b17ca02d60c6808680bf016c0414009973e00cc020823f03da1e9c3bb8001181e1534237800917ca35d40258189272230bc23b8c31186e2bd49048bd280132e7c0198041047e07b43d3877700be16242be8149031a06840978009185d002e16284df2855002623b8c31025a25141ef9098800f309411f805f00820004607854d177a00e414b81ed0f3e1e9c3c987810eee02141cf8b9f057a11bc0048c2f0c9a4e442298053096e2f9406d818d000e01fa004c039008207b43d387770f021e947df87890f3e1e4c02f86490016063403f80070012036c21e8154801711dc2a48be501720d4c61c8c270dd61bf423884790aae10f406d8007001602d403f93870372) (ReplayFast.packedGroup 6 0x40a5835100862f7416e8c7886a30ac4913431b898231aa15ec48f160908de14b823580f2010c60541e198420b6c5ee41df853631c203cc079010902d65f98c8b0ab231fa03cc00b0086003400080d1067217342a885890b8a15f403c827909e2052c1549365244a06840f0829b12e2095c5fa85870b120e0c0ef8ba9189e317405a8c1a83bf15342608b0b140a15640ef818d176507862be85890342034413c854d17e62ebc63f8c551916318c01b8559031a4e244fd878704ae44f460f40b5831a0d944ff4079801a000436480430e8231ca005c00b0456010c605800b046e08d4119800d00022e9462d82a9244a3182005c00b00863082005c2290086003400083390a9a02d401b800b03c24e4c331807919fa302c11f82411762479463188230f4e2f7464087810166130406d407983ce15442a7807883c3002c0f0823f048631820f0cc07049a2ffa005c1e1037a003400081e1046208a415e8ba7175e2ecc154829b1f3e002c5d442bd801a00040f08231016a08a42c4857d0496316c1548f9f18ce06846318c5d05360d9a13cc5cd0a9a17148728f89091a13ba118c1e70aa2153c34786530c65078633181e10496093c63041e18cc607845d6824d17490786114800d00021864023820d0552052e0218c72816b010c5fa40798d1e421a021c00d00021a547a48084807f09a41188970801b00fc006804300f202d416982d705aa052c9e68bd082971b3c18d8bda816b003403c8351051a09c417580d103c101e616a800d00860b4c16b8c69182e4d6c5ec403f801a0ce401f8351029607d404280b500f2317c36d8c62816b302436d8c0480f30a3403c823f0f4e1e043bb80b50db60b4c60e82d5063631da05ac28d016e15345f98c8301b602ec29391e5016a2eba0fac039006e2f820a5c00d03d2010c2c3857d000e1c6201fc03f18da1b6c63840bb897a333201fcc6d001a010c0f480070dba31ba006c043001a2fa46258037051a02dc138803f17fa07d43d3878101ae0a3401b8271016e00fc5fe81f50f4e1e042a685850afa02ec0a58c5101b612dc25f8c5525f24adc00a8049000e128a0fac33900f231220a5c0bb04e202dc146803f01a20ce40a581f50d1219448f883e30d8507d613882eb03c30b2c21782bc82972ff401b828d016e12dc26b8c5527161e9c3c080da817709c405b828d007e2ff401b8339189e19240fa879f0f4e3fc43bb8c59086600dc2a685590eba12f44a98c51026604845d18bd5048202ec0a589d4807f161c2be8c4918b20784627803f0e31078601b854d21ca3e2425b846f01b61dfc3ba81e11746092c05a41e18a9a47942478c530dba31420efcc670ab23172021c1df191a003462b81e504e215442a7854d04f207841a88c6f0cc6095c3278043247a18cc63590e50d6a3e7a0f0c00d04f20ce40f0431b8aa2154c1d7928483c3079414680b70aa2153c6328c0b190e01e4331879f1f46078434286870c66192c64442798b0e15f457241e184f20e8c16a85510aa6315c9428c7883bf0b4c610400d801a07ac9d5400da7560c6c0068356837b0954907400d83c607841d283a3061a02dc13881df01a217442e6854f0aa60b5c0de836106b60e7c0678bcf17ba2f7c01b813b0cce50343e0800d03fa48e2006cbcf0b1215f4111920f00b206845cc800d04960634456439f861a161c2c48381073e108c21081f705823ef4644866327cd10860f1828d04e202c4178897107d607fc10d874124790e7e2c3857d2402095c38c41bd88420e7c63981bd17b110865ed81bd18f10e7e211840e86af07841d282d305ae108218dc47917fe07942a8854f05ae31945eb8667240207fc12b863318c21a2436c8c62862f0b4c60b41e183c22fac0f0830d051a02dc01b813b062e0e7c63243179272319a0f0c30d051a02dc0ef833906ae0c5c01b813b073e24e418d81e10c2a18441b0836504f21ec43b0805911de308a1cfc1df0f861f043d9827905ae1a1430982d305aa1da402c839f084330640e28bd0873f15442a781e50cce088c31981ff06b90c5e19c828d016e0d5c1cf879f00f215442a78be103c60c5c3e087b3271a09e45f9868505a6194c5f186670c650c5e5fb86eb0672473418b8be306c206f416b8bce873f3e8c3c9827905ae1844169831706360d8409d8bcf037a2f8a1abc28d016e0ce45fa8c7302760d5c60580790f3e3e8c3c982790c220c6a1abc28d016e323449c87c10f664e3464482d5058231e421182bd85ea02c203cc039047e07b201fc64f057a010c01f826104ae07dc03c86ff187d01e661e854d0b0e16242be81a1187e2f9c69883510ab230441c18a1a807f010c15e8645000202dc19c864f03c6077c1ab8289052a08340288079073e1974003868318e22fcc2378351085a00fc62a86f90fdd01e62be85890342191401d8433067215345d08c3d187e2f9c0c683510ab227ec61d813b0ece4e2401f878700f21d6a1cfc57d0b12193c144820d00a20684322803b0876034419c85cd0a9a17141cf855908420d4462d8d6d13da03544a9912f146910862be85890c9e083402881a10b0e444c1c18421182a34d460993890dd61292210cc65084208e45d844218a9a27ec569818d06ca2e8a1cfc64f041a01445fa435780860af421d864f06ae1264106897100a215241cf8559173610845f5439f8afa))) (q (q (ReplayFast.packedGroup 6 0x2cb4820840d16312cb67a88827193220943ff8b85164e2df48f9883496330ff458c902f16652bee2fe90611f9610340ec80fd021205a47a8882515f60ff458c8b2f264a13f258cc14d072a36ea57dc8d516f9241e0b88a21185e241a578c71d07fa40d43a682f110fa27ec8028fff23c628ca483ca2d117317f4830840d03b2047c08483fd0da20bd4764417191ce05c44838c2f11722d4c9d88b44917322e455c8c2315312aae0729094917322e4a0e8b8494c713641684907943628ec6178a2d07f20bd420d89530fc640148ae890b120b148c5198ac7146d206e986929910cd05c6473875502e2206c4828a991502241c17d82f9149e298c9688952920f0fec1c7859d1855241640d93b716723d44418904707b62d1445d8af107fa4ba240dca1b144228b438483fb20364ba48fd8a0682e31d54555817114ea2a64540838b02e70fec2ce841918524e6a0b8c75515562bec7a88831208e209c64c85e30b3a241c5a2890516320e540a6911f083e42d40da81b902e205cc01781a710352bee7a88831208e20a4810940f28362c9a555ca1b145a283c51ac70907f64ee457d87da91cf309451a8b7711ce2e445558b2d215e2d8a51acb4d039628d25a6caab185a2d34205818511ce2e445968b630352167439289b3061a1d545c992bd104a1f548884b2d955630bc5bb8c27165a30c41ca8c249863239c5c883fd1fde3092617c1cf12a5309e82088e717222d345558c2716ee072c51a8c2d91ce4edc5c84c2b957e1074614c5b52209239e473875716ed309e1fd89f9184b230451a4c238b3a4e7c95e43a784e60e9a473c9bf0ea62e4a09dc1a91e9a17bc473884d2256422409d4abf9eea0e3c86049bf8e3a24261fe903886f748cc2b8437986f20dec7a547f9a14a219a2dccabf0b721d92226c71d0bd61a9c25489bf0ff211321b3c59f00fa2422036c06d0b0a176428593c0846f0d9c11b89e4984333e46e682951b35307e14a8cce983b364472e4c1ba6fe180a4fcc38f1fdd27de4fc8395070e27da4fccacf071627e25fcd16b09562fe260ccda31d6e0d147524c159e223bbc19e8dde8f131e247438d05052238ba5d9cbb30b6d304e762828b1d2d30462a6917725f92f965f28e3697fb0d3475549fd99de27f46c04be197c22ff41a28c0c981f340c702829b1c41302e8cc9196980f324c3b0833b067e2b9a602cd65068a34fa5fcc00f003203e25fbc72b079d2fa61468e9097cb3a3c1458ebc8a1f10dc21c850f003d2f7e7568d4305363be25eec3231f9d2f6e395936297af03041424bd5a27208325e9d01725052f460119236979f3b146ad828d1d2d2ef66938bbd179e0a346ab4bcf9d262ef614d828f1a3d2ece010801301f12b4e5698d8095c30b6c72848f58a9a4f6a0cfcae111e9066e0cf8745033523d647a8e069763012c02683f2975f169c5d44bada4862c6210ac39104291ea667f87a89753112c8f54ba1853639b25cfcb9f1b323a241a28e7a973f2e7c6cf833d1cfd2e7e1a5833f1b2d2e7619f8b0a9733365414d8cf0961739e4695829b1d452c26584828d052a36a2584ccf3051e33ea576c28104fe186c5764b079a42342257acee91e020cfc79747a98f522bd414e8df295eb34041498d1895c3496c5704ae79a260a347014ae5802605147f54ae19bee0a3c7174ad391de0a3c6c54ad18042004c0784acd80223b8a565c0c10741290619f8bfc940b0674022816493ff0a6c61e49fd851a35fa4fac34d1b460a2c6cc497b8c3618744b8d0cd05091bfe32786fe9273095c3cb49379dc20d0c78948f9852636a247ad2591cdd23be6ce8d95053235fa28bd0590a2d239601091be91bf18947d048bb8e5622b62fd9312906f14a44bd482f80a24a7c30e820e905b100c2028acc90470c9437747fd8a761af427647ef8d7a17ec98e47d9997e426a2bbd3810aed1f4e25590bc88e714a423947c3814243623e0c5a51f211ece41686de8f5333fc7088e77052234da3d2c169195a0d623c9c283223a0a040d985d887930ec41e492968f170a7445d47899a0a0a5414e8df68f0f3cec1d0477f8d6e13c23b0c7610efe3aac19d8e128eff0d2419f8e048ecf34b419f8d388ec33adc70383431d491d6e320803b08811bf632982b924ba135c15c8f891f3e0984251463d8c7a092465446f98a5227ba367c2911801191e30c921c8c2b17ec2774613822a45d2193c3270ddd18462fb90548a9f16942c845498bee431a252c64f04c21a0a24cc5fb09d511e674e8d610522391a160c65305821bfa212d18102d1108e2e985c923d11086659929f10c1104e2d09180815f003c057439f81da13ba1cdc21b07090d9e0a9814d14590d760088f5886af078c32a8f89257218ca1a8c52b19950ac632f8682846f054454c42358c9a401a113c5e3233d07d600980a8827704ec01b878b270d07b60a889ee83c31994236414b87ea296205dcea7074a39c203cc5532785010e7a58384801b02ec63e8c8280170034000800b02960ec40f690b900f2010c0f0827f0502485400c88f883db052c1f1800b084a0ac402187590c16322436d8c848017010c63c835100860ce4005807903ea08dc11a81ed0f4a1f4c006800118ca104c1ab80c705b20a1c610862300d60e6c113435785ba2f721a8c14b00f2003400083b306b90ac60a5800d00021a3c1588ff9001a) (ReplayFast.packedGroup 6 0x2cce11c913c966317c42d082d1059203046554b2f9fb2128a0c7c075031d2c3e015810b1ed9043e1ae8a3b248a043a580c44b24c1056e0b18246828f056c0a34afb8e264c1a55fc3e31e86415a483c10908d1104e7b78e630c6504f62f890010826460c09e83828fbb02847fb469b9e0a38a41a18eda8b77124415844b9820611a20ddc69b26a2171c2dd9010805306ec3a9802887f70fec55f4029837612e401481bb120e12e43ee4af1a30626ca574c70907f60e3c83d4a3ba7023d1a25cc4b920011f760e689bf14761f744fd8b528fbb28ec82087dd16651d2e2d293dc837706ec0148fdf0e96254a036c1af00d928e63d78f6a80db1c3c0364a378c6a153443285f714673dbc9d34a218e1a407c7b78b009437146c654915e942341543978f6f203e4c1a0ddc1d10375204640882351f21241e4df93a316cd06ee01481bb1fbe1d2e25c875e80871c3c2d2854d1ffe010a1bfc37f07b61d2a40ccb9110491e8e2d2854d0e5617e42ec9183140e0f4473183dd0f451f760a6839507fa4bd44fc474b835e15343958cbf0bf247b43de8f4e897305243ee41bb920e1d2c0e48a2118da28e40d4872507ee12dc2f68ae9037640dc60d86050ad615bc25c8818920f2ce44834a0b872a27e667584190af215bc84049078e964e8c5b2474b920e239c57d89f914161d2c0e49061021228dc180c301275d282e0e48a3893f3241c47385ed13f2167461349f993f206240b48afb16a2282c59849f993f20ce45088c251f96072450d859d120e239c2f68c269423072448388e70bda27ec51c8a0f8a5241d24fdc38f07f61c2480d904293f3241c47385ed13f627e45078a110e9607248308a3902122bc451b4a0f941e2e5c80e8b32941f1c745079061021228cc7a8882507fa4acc7f78395165d28ce6658b30941f4ec45a849f993f627e450893490392283a4fdd04113f607245a98b512762286a4fdc9f913f628460e48a3a93f70fec48388e70bda2e4c9348a1122d221f42cd90050c0a146c0e48a3713f6202c51949f987f64ea44fc8b96920f12dc0b8890716622c3c5a881c9147205a4505c3fd029a282a587c4b7120e2c3c0e48c6c961f12dc0b88b31029a315a483c4b702e233345cb8339184a47ec4838b0e999b12dc0b8871d17262cc40e48a3919970ff41ca902a972707248208b93147133162a692d51f6532fe39581af07b648fc2fc81af0a9a1d7c8f680530b4a321c837910d1f624b5480f8633196319d438c4ca9a1c6181263cc511003d30b63538c2c98ef3ec43604c6d82e228e2632c0ed020212bc13d8f6298a317a46324c3b8876129c2744b2d87620ecc1c04b1f94260e1258dc0d51399284638e8c788a030e6483642e987fa140483e402980521d4c174406d80da4182505c411081a41840ec811f05ea369a174cb2d0bd20ba417a83fd18760ff417a8a0b0fba054c58f47e7933626a465c89b485d32cb450885e905ea0ff461d83fd05ea05e458d870f081a41841c280fd04260ba43dd87e6963731dc1fe82f51636413c40245018a021d32596cb2d0b2a17a461349998e1e266220ac70f02fa1052596ca1100520ff417a8a0b165a07244da4b2d9f960bd41fe841b0fb63dfc0e48805135128765098382942328742f48c6d18a231dc5084a1d943a31b46548b2d1e8132a69d18a22991b03b49e84a1d80523f2c57d85e918da314450e4c898a5249ca643c72b2155320e2fd900c99031a749764173871e05ca014c0291fbe26fc0e693a318da2892014cfdf039a00a263fc8772011284e2c88635274100a601489bf18da41045098c7782a61f72014c9bf18ee00a263ed01f0e3100a64ab8029135531e61c68ce898ef07447ef4c6d829e1f7617a83fd12121f7420d4c659962165a62fc21b04d12bee4028afb10fd315e1c392f698a31654613c2f507fa4eca35dcc99209a309a2b6c6bb0ad930ee2ca93b28a5f17cc29790c689bb3d1c19944cd899a13742ec4c3987ba0c0a61bc109262d30d60848f7a986719c43724c31872a107a1b3c52106cd30b629486e298571a9c3704c279e9a4eb44264c2596a23f2c5984573895214742f681a921461c942b94c23820a01ca0ddc1a903752eb634e903097274ea45a84b919efe2032036c06d0b212df6258869a96ef1c74460c70911821cda5b1d18d05912d36355898e8ae721dc43d8815100215ca57bc21b0ed92af67bf8abc940f174c2ea83ca920b429c8c844c781aa131a3eac1a9258515763ea855c903717bc38e881a9183219c7bf900887bf10a41ef4171918205c2403c0b10faf1c9420193d7214510562d887190342395c1c2413b882a32648268869080604ea20ac82710ee100c57b43ad85f21f5a0b8c171075a42a49d18a2c875b0eb40b890a92146100c43b8185081641344d9830d1e9a1d5451d43ad91ce05c41d688072486178c51684150fc6254c802890b120a18121efc4311d710eb61d690a914350eb65a6924307fe428c3928877193241341d68a0707be1d5451d8f4d061a4b5c1ad4807900e2d125a6cb4d044e2eb25a6ca1b1972283a57dd04705ea0fe420d4171918205c245dc3dd1175241e1fc92e9192a201245cd42110dd05c60b88907151a30bc45c8a98920f241c6178afb16ba2ce67a88b2d9062411c58cc3fd19cd2bee617890702e217f457d90612082076407e810902d2)) (q (ReplayFast.packedGroup 6 0x1a5e3538b788b871aa43538b0c8847187431586c087571a5c398430795a623bc14588f885b3152c4d38c3b0b85091e2a585ef0f2a1e643ce8817101221c425389a7220e1cda079d09b08021aea069c0d3027a00a416c40d381e6248c3d1813d146e034c123818902d217e414483070e720eac5e9804b09ca134c27f8d2f23d50eae06980f3051228dc49187a3027a091c18392a503120d7446b4307827a248c0c481690bf20d743d180f30512266c80b804b09fe0c1c99f9343025a108a183c28920ee4c2c1d588f4848f06240b485f90a9a0d7414491ed0896014c27f812b048e1ce43288306848f0a247a7874726de46a2069c0f312461e8c0a68247005203cc49187a3027a053451b87530ebe0a243aa8b8301a632cc225934d233a43d46e48dcb193a11ec86c8b7081a70534095828926ae2c0461080d301aa112c9a6919d1f4a37246e58c9d1b2611ec9ae805d047a47da51bc923027a06243a9875503b1266e1448bbd0ae24cfc1d5c72b26dd0c1e3de83aa827b03cc49187a3060e04f44cd8029039e2ca2123c2ef1b4904f609e81cf027a248c07987a3060e091c6178c6d13b1091e09e8923029a03cc3d183070312091c144835d1f9a10c451b88650d8a2c6c5ef85711ab6014419f8165028234f251bc289268615c49a0914a848f0a242188da5048e03dc58d8cf8848f169414488db0896361c123829709ca33e246bc19722950c1e3ab81d1005226543ab81d116561d5c18381d1005228dc46b89c2860f1d5c18381d1165700a44e18c6d12a50c1e3ab83069603361c6e6829d19f10c1e1838b2b1952074451b4307829a06240e883068fcf1b447934307835e0a2458085a10be2153451b886518ee091c1ae8fcd060d091e6c38dcd048e0a6414e82931b4a33e47bc8d9a8f4700a43d187e705b31d5416c47e781e60a2421783ee8bcf1c742f347a3885e248c0c480f30fce31440a6828907ca0fbc830840d035e076408f81090f4605a436882ef1b551f9e079892318a200a45a3814d07160624014828907de1d0c3a083e5035e1cac65f816917d637042ec86ab16f212ac3f34cbf85120fbc1f281af0e56169447a911d05120f941f7872b0e8217e42a682891752401c7fa878898a30a243a983ee96a7343c1a18d3e946f0a240148a3695ef05042db4a3781ee15d43628d570d871aa43558b7a860f0c1c2b84575805203544dd44879c7a35641488e9487573ec43614181a30646040c089b2821f054c2cb40f3821e1d54087802901e60b663a98b2881e700a4058810f12461d4c2ba8029090e28dc1cb8adb05fe00a41c58b4717060e5c56d818902d2053416c8b5f03521c94201874d10ee41347b283ab067e03ca16cc3dd081a0b6251bc029090e2e0c0c48169029a36e45f583dd16be3eec5a381850e1e1f9c96f8b79146e4f4c5b84a37835231423f3c6d11b85121e2fc854d03121f9c0c285a50ebe47b438791830b221c641c18381090e08d41bc92df09891f9e2fc802903122d1c65c8b5f0e5606bc1ee85a5230622ec7a783cf238e21822bac923021e1d4c2ba410f827a1d5c08787e691833dbc5a947e7839e266a286c149029e4ca4617410f827a1d5c08781cf13b1043e491813d0eae043a16ccdc71b4a373c16a82d91b362bdc6c9410fa2661c742f38c2f0b4a05340c4810f0a1a0614205870f0702073c4da884d0f3a21c48c18ce10bee2732286c1cf0fcd043e2d2854d03120f5420481af25b223040c2870f1a66418438883850702073c218859f065227342869247021e1b448be88d91e41230620483d5039e26a41c584051de916e62fb91828a1b284c035859125b206bc7a5850d021600ac0fc8dcf140a012c59c936905a1167e2a68a36827b248c09e8758876f14841db413d805204f40e88994876f167c38485b8827b00a409e83b70e3a179c0e88952827b04f401483b783a2270a09ec0291182061438788d7027a074492389bb089a26f209ec70f0e3a16ac09e81d1030a1c3c7be85ef0be216ac01489bb137226f435385270e6e21bc3cd905b106a26b40d19061081a331428589b3076e49ea46bd00f0052074444a88650e1e061446b85f10a9a16ac09e89bd197e26b4665d0a526d532fe2d581af142104f60c2854d031213d47a5813c91831c742f78029195207444d089bb0d4e2302226c51d089932a601481d11342403c65489b88b73117c2dc4ca98e121c742cf8ca89957211c59b4ca9908e44c43c74c6d8b3244da491c9230eaa248c3a98c6d005207244e04c6d80521d5451745098a1216425b0ccb913412cae0148b61165632e45a4492398da248c0148c95945e073c4aa4c6d8eae073401481d112990e6e389839a98af15842d192b9157d2d960fb83e316c9309e00f8109126130960ac831f14051aee35d8876983706b40e34b9781ee17dc6d74b93a21a0b425c8d0131f5525ae38e896a942f285c21e8a1896cf10ec4d34b658f4a4bfa58cd07d192a2c6255fd0bf157d2d4e3e683cc96a310bc1ef477f8bf61dfa3fec0ed0ff92cce0899102888718ec221478b81661e2a091c12322c52b2e19e8b3291ef0abc565482f86aa20ba31ec0330c791d6e260875a90471cb44114111822223da4d3c5e9134d24fe01a893e953330bc54c4ac3812a2b0a379c4330de5197e30c865e96734df49a24481880e120207dc00501f5) (q (ReplayFast.packedGroup 6 0xa454143eb85120faa60dd0b9183609fa2aecf510aba209264fc595029e2e1264bd0a71e812eb62178b80970b4dd495e4b8181e61d62435ca2910d6289a59ecf51193e25aa37cc6f913d12bce6d48ecb0ab23b5255ac1e715d63db2548ccdd22752836302852923bd121603e852b0ce212124f9c54d0b4a284a435c601129a148c5638a2a8f232cdc56a8af316b90d4659b8ad506a22d5a39bd0b70e6d05c63c881708fef34bc38c4791835221aa39bc5a50fee238a26ed06109b90e461c889a08bdf16ac4ef838713c117a60a4875f046d16ae1c7839514d115ae38e872515210f662aa8029029e283216cc19d20210b1655a80291701091e3a6874f0e3a1c943848b3c81e707443a980f3005225bc4df80f283df1b943378f9081ef14f427640f383a22eb40e882d90bfa1e8c0e880f30eae0f643998b8481e7074464b80f30eae1cdc3ab87330b560fac0e680f70be6091c0568539030a3e4424a86750cf6122c16285cd03dd091e3ab88670eae1ccc1f585f30b561c740e680f70c16091c7ff8d6d12a61c3c0c2926d1a6615344f9874a81e7325c3ab8d8d01ee073407980ad0e661d5c38e83eb00ea17cc29c900f10ce1ccc2f48247168a05d484d85ef10f215ac3c840f38eae1ccc1f580f310cd332e2cc814f032103ce0fb875701e6268264bc1cd03a21d5c4a6486f9b463adc1a68e06858b13a416284ea90cf26b401489608ff326e401489648f372aac27640f783a203dc3ce82d98eae258a07bc7570ff21e742fe875301a607344e1894d05b226ec35385eb10ce21bc7bf879b01ee0f6485189ac81ef02c407b86c50aea325c0c681b485b31e743ab85fd01a61d4c5c283d9135a17cc4e1871d039a253430582d8970b332c4e14ad9a79e162c7fe45e98bd22e145a2839101e607dc56c45e98e4a06a42f48247029e360c5a44d93943e426c50a47f58fae287a1b3c6710fea0d9a694c7d7136d34466888d288ff31fe43ce875703a2258a3fcc7f90bfa1e8a6c1d0ad03711fe60e887f90f3a2eb63ab88158ea6270a3fcc75703a21fe46c145ef8e3a17bc0d4909b10ee3264434881522562eb499b4d9183ee1aee20186bb21451fe66c887330f3a1fe4665c0b107d6410440d89a08ff3182c6c887f90f3a1c741ec85f3135a0b661238ccb12a5091e0d485ef029e213416c82c5048d36460e8879d12c50b6616c90668ff31fe40e88d8f8eae360e3ce81cd12991fe60e887570f3a360c6c783d90ff236326c7c73301621b1407b86a90aea352a6c6c9bb135a1f644d047f9a0821cde39b8b59214621dc7bf8c9926d621340a788e68e6f1c742f786a70e6e1fe44d64d838eae2a542f588671efe4c0c8208d7fa1462a1a6b1c353070132d622493e085e300a41784809901225723cec9bf0f39323e569841a901307c44a945eb8d4e17aa3cec753005207444b74799a7462a4216cc7990f3a202416c4c1f991e307c65a4d119a220a4c1488d629a533a84694829d1c01344672582951a2135c623e921f0c79333629489ba971333345c44d2b9e8634aa63ccd71052235a246ecc791921110e01a8442887310e446e4d799d1a366c2ac8e969ae7050c1974b899e3a335423d8f168ddf42fc3778f4293372e244cd4c79996e0a446534439805224b221bc437087231e2698c68f1a6220ca6b6c019207535ae0148b7e8cbf004c197460d892a0124341860d23de197a6adcc01187e0a5c5e24d318e561e4a610cc21187d33e667c8d510ab2356a367c0010d9e2f12695d1c11e8a03da693c2570c9e33ae675922a849f093c75f8ead04a232f2121c2431c1232f41248ebe99d7198c905807119d5199e33393669a43003ca024d1f85120a0a68cc12522c1343e06082ab15f1342674791b51aa521d6031887481c303846b94d07851203c2682c05d1a0d199688e86d10eda3cf43324d018416082430d913899ff16942d68f888ed717243b54cfb8b924282506c237141933be2e590fa99d701bc0f74ce98a8a49fc2a34ce18c9e3f1266bccb719b20a546484cd39ada316a349c65d0da21b3487786931e163f12332c6650a21333e1708e92969b003c5a6461380d6184a666cccd1e3211f46694ccd88ea11dc66b4cbf9af633b414e8d688443087c11080192475153e2a6854e99533c7c71b829d1aa5036605980d8993b1a547bb8a09050d314600c8011015530ee7d585491f110bc6178895885030a241404ae195fa071a070c0e11ae20b4c6b540e185ae2b8206ec04d00aa13c2001c0dd00060382610c00b178902a605480ad0b624ef25f6cc7518d615645f6424f849e335c1258ef6849f093c1268cc897a70a6479142438486329c1278e388487090c1208cd6972b11bc22b42a58d2a0a948944b8f85561efa08ec06102392e36161812901ed2e2e2468faa969b18641114b2b8ca60ae492e40df8076037c22047ed80760a6c260875b0fda038208ec11d01512c6e2948b1a81b318dc26080d8963714ac4e24b0d8ca24112571c66315c52c0617a82f315b50c2e144830a87eb0fd454383ff14f923be1fe88ee87eb0fd41fc8a7a95a70bd44b14a3793de3eec53b499b97162e342938b8e9027204c07f49238a4e273247cc7af0bb123be2018a868d2f1a5c5c345eb8bd64cda46bc8d714ce1aac55748d78d524452438c0cd1e71170e2e18b4d1729205e55d86a71559) (ReplayFast.packedGroup 6 0xd4403d87051ea220ac42788271eca20947bf8029016217f41778805168a053c4d3843b0e462cfc3e181d88e4714ac29286e319022d02382c5e300521e4450a417186a200a403d80b10e0a05c40148f51104a3dfc6d141718e0a01ec0f78185130e3ffc0b886859ffe1c3c93685f923da50dc3e08685089e19dc85f872e82e33d44415884f104e3d9464c802902e22d5c5ae82ef0a56053c4d3927313461b8c0da843b16b217242e9908a8e0b01ec3fa435192ea3d444128f7f06a2261c7e5807b0052275c4ba8f51104a3dfc402802900f602c417b89751ea220a481090b7104e3d944128f7f06a2261c1bf872b1f961ccc0f783390bfa23ec47e8b450a3e269c2428645167e07644fa83f10e9e1d3438287070e4621524fac303035e206c1e689f5223a40524fac6d116863b2472d82e511a9275e4028ace92eb261c1a88fcb00f6178c0148a1506fe1e465168595100a1014384887d22864014295886a86a325d44c3807b13ae00a40588f51104e32642f1802902e21e446d3835093af00a43fa80b0934749cc371906916b125d603d80290162268c3fa8303130e07bc0b88ad505e63b0c0e290ef234203841b989748feb00a43fa49a383de01ec18189a3030a261c01480b103de3d444149021216e00a43878171070a2b544f982ef16ba30fc7628485142616b46cf49a3805202c450f82ef134526260d781ef1311268e1398e7123423b0a4c3c07b10c50b662d382d8930b07bc8db4437886e45e24bbc43722f525d60f7906a81f707bc07d45ef805217ba2d5c0290b551e8e0f787a2928b00bc7ea494389be2e320c3c18725d524ee0f792a292432fe469043e385d60f8a448d097175d223e0f79056911b07bc4eb435b83de0d6a1afc1ef06bd0fb60f783ec87df07bc1f743e583de0f921f4c1ef07d122262728b0c905f1c9c87f400583de0012408c1ef1755203e3878ac280db061403648078b0e28821abc43506ad06ee30d81ba8fa3008457247cf83de494a397c1ef12410d660f78358833701140cd46fd8e5e398a36fc34913e91a9603c8a388d47177c50d46858b4a204230bc6fd21c9158e8a48ae687c7084c2b143ad904643a438c439d8a9a4f9462b407b8eaa01ea1bcc5231e5501ee1bc81cf0d4a3d444149021104a3dfc2ce807b075a0e7417990a3224240244cf89750af207dc4d7850d15dd0e767a8882b109e20947bf82eb005207bc19c83610816061482089b30e1e0c841c287d105e625dc448888f111a40240fb8fff101e15e438287070a1a0d7c4038f61204e09bc59c839d0cde1a143e786df0d46185a1d6c1cf0d4a16741d683e3140244844c246a5875a01ec0e789450bc620bc82082f3128636444a5450d83de1a92240c40307bd0f860c2848120c101ee03d837986f2073c1f04379a082073c4ab8f51104a3dfc85189b680f7073c1d683791276261c7a888251efe167438e91210e9215e438287071ea220ac4278c2d105240844138f650b3a261444489a50a1a06448138075135e25d403d807d04a2268c370900f0d461a7c6179117134d26be20481f705fa427492f83da930f3d444128f7f0b3a428c890899e92770eb40e783790bc620be38e8949080a448483a870923aa16548ca894f201e30ba40dd211043e0f6e0c1905e86f307bc205818520821c3c1c283db1ea220ac42783e30fa20de40fb880f1ffe0d7c7b0924b0cde1b94403c52b135d0de620581850e1e0e144f98c2f081606143878385136641041b0802908620de23e8c59d0e1e07bc64f8b85185e05243e089f304ae0d7a1f1cf51104a3dfc851898687b741044a5840316a10eb60e783ad07b60f864ab8f51104a3dfc40289aa87b72cf440d8948875b0a2450081cf075a2cf469443ad8fae252a1bcc9f303de0ce461f8ead142616b438b80ad1d8a093c65e839d0fa21e8449d8e09105e3e244e841ef975a0de407981ef07c22a6c1f18a6507b60eb4547437981e62eb41f081ef07b600a45af83e3100d0d4e2ca859d13d907be1a98bad212e07bc1ed8d6300520bd41bc841a9ac70ff40f74353975a07bc17a802907b60ff420d837906a600a49d1860193c605cc53d4353975a0f840798185286e07645d685f90a9a1c3c8f685a506a61f04248881086f31f6c3f18f7f200a3d043004353975a17ec387926d0a9a1d7c2d2900f06a605746b187410706365c1bc4601a1462a320f7cbad03de180484b8d8d153118060f78bad07c236bc54a83db0bbe27942ce85290c0220947bf8d7e9b5f2eb41ed83e103de2a1c6d78a99201e2a4c853890a9b5f2eb40f78d8d87c20f6c64b8a8682e33d447af817083df2eb40f783db07c236346d4c1c910cd36366c681ef175a425c64b89529b1b07240f747d59b1a14ac5ab41718352178c3ea81b9212205c20f7cbad07c207bc2aec0f303b107be2f181ef0b36180c415884f104e32644128f7f175a0f841f180b107b6157450f82ef0a56368c939870f0dca2d6433787c10e322d742bf8fc7186a16fc2e091dd16b5369e3af900f029249345ac41ef975a0f841f180b107b6367c2d68bad07c20f8c05883db0aba287c7a882ef104a20ac7bf884f1b1a07bc6d14d8d8a4614a45ad8ac716b115766c687250ab9368e3eb8805166d367e3eb8b5690d746444354d97895614c4957916b155536363eb89e49b0740f484d4cdd968e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c01481a902de254c0a9899481530b9c054827684c7098c3ca40a981521052231c1e903c60d6220ac0770322425c01489531e822094131cf7f04c50dd638a9070815302a403b81a9032217f48e5827706ea05240b7437d96c60b420b7c5e3037205bc4a943758b623e4433d9353249e19d485f93e503de28fc1af835b082a122c91283751e86171465740a98322178c014931f0c0a20947bf80a904c7426c4d040a980ee16c40c885e300524c7c30288271f2232640d480a920e628fc131835e815301dc0148191263e06a42f185fd20e616c47c88c2526a61c3c9278a3f06be1054773804719c2071401580a919d23212173c1c900ed09de0c88862836b03342ec41a58e1a118a0c8c1cb00ef01dc0b885fd03b104ee7a3833480ef1d5403b407b8b4a10241ea92d91a66064203bc07706fa05c409d8f51105240842ce807b133a211c4d59061104a03f446a89d3021604340c288a7114a10240d7882b109e26cc387871106520e1401581a50b4a0644923859f131e2c6c4e781a785de49ca0d2c02d04263d4441490210b3a267442389ab01fa0534451882b109e209c7b28c99104a3dfc3dd8c2f02d2147c4d381a51ffe272429281a3131e0f540fc8cb2834b260490083971b85068e17781b521060b9c3a4829504ee1c1c371852b0de506461ea85a50a9a10240d781850e1e0e1438889f30c6a16e203bc37d027606446368c2f00f605c4204863103463d444138c99029a06d443485e3266e20d40d281a70b7e20a4810859d108e1bc437a871d105240844138869104a3dfc2ce85eb0d3e477480489a51132226c4e587030af21c1c0c292471592207c4e2802f00ee1da20c8c07b02e204ec2ce91211322418407e8185110a221c20481af1ea2209c43488251efe25ac46a89832012265c1ea87030af2043408589b3070a1c44194802b032215342d289f315f616e68e788c083230f5444288871ea220a4810859d185e05a40a7909f032201d42dc82fd073607e44ba88c08b7325cc900920b04a23772234c5a50e310df609d8f51105240844138869104a3dfc2ce817100f60df41138847136e267c63685eb0816061461789b1136616942dc437da146264a1a8c54d0c2104ee3aa813b02e2255a0d1c5a50bee068c0139180834716942a681af0bee2194481918102fe284451d413b834604ec38e86d5185e05c44a487090e3a178c2028b7723aa1a9c4a7900f12a104ee0d1870f027610240c2838506fa1c440d7817112ae220438e86d5185e16942cf8951232a0b7645c85ea83e327cc1c2413b827605c44a5413b8eaa07c40d1855502e2255c65c813a83e3068c617859503e244dc3aa8a2483e3068c0a985e302de3fb20d1c17100f6251a0b8c1a302e23d444149021104a3dfc2ce81cf00f600a48548351260a053442381f116921cac01481af1ea220ac42788271eca1fec2f182dd168604242e0868516821c8c05883dd08d22d142fc88f523da3d3c25392ac88d300a44d3859708762cfc29a8469101611842d6869309351a162fd8c350b0a41522e0c52b0a522cfc7aa8b4085bb3d44415884f104a3dfc3ff852311aa4ccc07e82dd07e21b9482f866f0b06434a0f8cf51105240842ce8847029a209c4348f651932178c014883503e21c742f585bf168a06d499b8b4123ba034434e85f7255e2d0a1a8cf51105240842ce802919560d420d1c07b039e05c443181851ea220940d19061081a03f4090811f0212235401486d1164a05342e08dd902d216942fc8af08b8300a42948b6d16ea403c0b4889f1b5637841779300834701ec0e781711ea220947bf80290b8200a411387d5029a06147a88827193220947bf87ff0bc61a145ad81090372420c0d188ed0e991a160c285e310e603f499983f10f8e071a2e0d0a3163905c601481cf0bc605c43828a15100a21f480285ff144e403c5078a2882e300a40e785e30b82287c83080fd021205c451545c1830a00a42f190a30e1e21f4802886b0bfe16545138a2d201e491c514857314550d467a888251efe20148518b12836f4ed42ff41718a4621ca03dc351130e1a1403d81711f963d444128f7f100a00a44d0417186a205c44c386851ea220947bf807b117620141bf8fcb1ea220ac42788271eca32644128029168a2d040a789a70a52149421d8b3f0f862b3c17986e30d3a130483781b70b8e170480a92b316851a1603d8029129a01ec014817106a21a142f188b3116a208c5149041141e2852411c5a50a9a06bc632932910ca17dc0ad882320c6201c23593e88d0b0d44820807b0e090e7608c81d886a301ec1a8839d215226222ddcfab17250e761a8807b0bc600a41ce886b0bfe16545068a2c873b20947bf8d9286a3261c0b8807b03de00a40c2870f24da16ec1ce8a1f16ba3d4428f814f104e20a44158f65216e408442789a708760d4456a92ff1ffe2d940258b5727a214945ac4351922a0bcc2428b570b5a3e44337867b0cea1b9485f872f06a116ee387854d0ebe47b43e0868502c619342dd439d830a1c3c93690a9030a05c403d85e3005222d4851887d200a21ac2ff8595144e0e74516498980524edc59b49758c362ce2435c5ff10d521566138896904715342fb8865100e208c51947f5881a26223c8c7270e52261487481ff18f91c8e1778c8916810d462948b5882e305c44c3837f2082) (ReplayFast.packedGroup 6 0x1aec17a84fa82971bc4058814b0d3d1bc60e7895a8dab07244ad469f92b6073c34f8a6503a2256a34fc69f0d77256c29185290a56298452f8ac714b91a7e4ad86bb0d3e167430388251efe1d343a7871d0e4a1c244c78a591f96295a35dc0b114aa256c9cc869f83922772342cf99137e299a32fc71d0ded10fe2ce84fd087d13ee20f87db0fc61ffc80284fa88e711cc2ad46578d5618d202bc0570c6a14746b58ab28c6b2de40148aac80af148c02b85290c6300a455446278bf208d422786568acb17e4954439b925a086e03688d282bf23cc01488be813b079c3e6403f807e1c4c2d38cb0807f086c0af809d061200fa10dc431007d057e84b862502fa0e6c389821b0706103494f875e813b00fc0af82ff04360274448867704d5057e0ea8565007e18640af86270c6218d40768137123118d60af861908ae47b2318c5f90d7a115c7eb4627860600fa2b2d097007e169c2a6842f0aca30e40be8625253e1c4c50e461181ca12bc30a440b855e44a201fc17d0b4e153431a803f0e2605f41c28625212e0e0c1d7929f0ac900fe38986250c4605f42d390970a9a102c4488635070a0e0c95c8661007e18441de89708c2317e48a5907711123f5a205c7130c4a05f42d390970bf215342058f4f0aca4a7c31a83828c1f3b4476786d71da5156e79886db1e6911ce36e8f3288171af4389815f0b4e17e420582b31fae32c4958440b8d7a1c4c2d385f90aca3f5c658847286f704dc307415f82be1d7a0f8c21b251d010e0e7875500da25bc0e781f1008601ec20881cb131507c6021806d185e07c40e58043185e01b403d8a010ab507c65488960836f0dec83b41918896401a0b7c59d0b36279a021c1cb0816064402185a50e1e01ec0f8871902de19bc2fb81b714bd167e2d281af0b3d07c60c2840b00861ccc0f8840b0e1e06141c281cb0b4a01ec38c816f1272096c2e485f7039e2e5c362842f0ae1010e2d2870f0a9a1f04231840b030a34cc4d983850b220c7c03881f11a4e010c1af8163161d17f62fb8fd680f7073c03d450f85e630ca25cc4470a761f7200fc4b9003e14d428745eb9636248c4e345e38b9e198485f407b8eaa01ea2e0c96700da27322dfd0a314d50f6e7d48fd687ab257c03689a8831f05240c742fd8a1a149203dc75700f625bc0c889d8848f21c4143409b9b0e38d42ac8e3e80f71d5c03d809b05fa091a04dc09b208216fa04dc24700f6026c17ec06d0b7e07dc35d89b48137091c2df81f707aa0bf40e58409135e4b642e0835f01363d8481f83da8b8316b434083770c46189c38683ac8b7f16fc069807a8b7f01b403d45bd950628dc54743e186be05041ac407b80f625b44b090a310fa40140e59327128101ee1f09041039601ec617896d0ab73d044138f6510122502240d0a722450f864b6895f080a072c8468940848f1d5c10ac215048e06444bf424792b208562178757042a156c0c882f30b7a06441f080d2834b16b40d242158ab608540c881cb05e6120451e8b550a364cbc3e48246890306442df82dd09022cea10ac55b0322072c204881b0b8228f410a8b548b83072c2ad819112aa0b744d445bf8322072c2408a228b7b12044da455b8eae156c0e5840b030a25bc4b689410b3a4af4412882703e23dfc7b28809214641044b0455b8396156c4af45b9a042332a1bac37527a915de32f91728acf01b4069455b92de0b744a0451b96d20ffc5aa448b8a22144c233876c88e7014c2dd441589ae298a173c61d06650b7699784050f9243aa13bc52312d1098e36b86db1d7d07c638781f083730d7c0dc835a83eb0d545c8856683730d549f841b78a5211cc8e2915c834714a416e418185363af20b7c5a50301054e00d81f4821740cc30140a983de2f7204dc047008a0d7a03bccad06bd01b604d8077021616bc05481910bc600a413b8153096e17e4395854d039201b466690751341054e014900f039226ea086c6270c5a1b34287410b813609dc2fc80a90e5601dc2d3854d032200a40e489b900da05ba04dc19100ee00a404d81c91129026e0dc8277032201dc2f18029015206bc39581b7039221544a989950b2a054c04d810b13421c242028ccd2285042e2d8817920c21c3c2068385021a3ff49058718813711842fd852d1eaa4154086810b0aa600ac04d8cb482a7054c03b81c9032200a43fc8525034605be0b789a083471cac0d780770392064401489bb0bf641542a9858702a6165444981790bc64184206838501fa463c1098f41107200b4412882710561eec7bf8c991eca213c45d855b034602c20dbc277015206e41738029032226f44a981b71376146c58885bd221626820dbc029032226f44a9899502a601dc2f185fb04c6268438481b684c71cac2d8906100da15dc3688bf4815301dc05481911b5106e613b87330152064403b8029039226b498c9041285e26820dbc5950bfa459429180fd22860fc49f5416f8bc606da0a3d24f0b6205e4830870f081a051c086810b070a00ac4f9815f27b105860b08e3323ae3eac1af40578a52148c493805716e902a617381a90322178c01480a904ee10540b7875f0292098c0dc416f8352178c014816f12a616540a98d831629105613b80770b6206a40bc870f091610540a4816f0a3f15348f684910e31122e0c885e300524c7c302882719324b8c20ac19104ee)) (q (ReplayFast.packedGroup 6 0x3fd2225c28908951f3e14487ce93174f44058498985124d324c3c2892235260e9d280b093030a249b149758512447248bc289122d25ce1448f72901f203c0584971a52602c24adc28921f1256614492a490670a244194957851245524a8c2892539253e93c80b0910f221c058494ba49202c24a4c2892449251e144923092730a248d0493185123cf2493c2891f09248e1449102923f0a248ce4919851243d248ac2892171240e144901691f30a247fc43a185120e823dfc2890f7d23ce1448f9e862b0c5405848f185123e5a428c28910a123b61448f8290ab215405846b58d6a02c2359c6b301610b0e16180b085730ae405841f983f202c2100c201016108461448210856b0ad405842bf857e02c21eec3dd01610aae15580b0855f0abc05842b7856e02c215dc2bb016103be07780b0855b0ab405842a9855202c2150c2a1016109f613e80b085470a8c05841f783ee02c2105c28904150836144820c84130a24104430385120c0a182c289060909fe144827e8d8f0a2436340f9851203e2142c28905090b4616880b085970b2c05846b98d7202c20fdc1fb0161081610280b08407080c05842c7858e02c2360c2890d810fb614483ec87df0a241f743e585120f9217fc2ff0161038e07180b081d303a4058427b84f602c2456c8ad01611af635e80b091c32d9c7fb40ed81da02c246ccfcd000a2b342fb8f3a81e33484078888101820f32469c88511a3226438c48cd800230fc1458c00919317d43a348af93a235e414788af1e352316547830f150507b60f68a7691832f3c4e88cf9051a366c2ac8e8c8e931d246fa8e03067e37da45fc97f00da256245dc9d119f20a6c6e68f1b0ab23ca2204cd01081118b678f8e3705323af214bc2970c59178e05791ba802f005c2f1459f802e167a04ec0170139039e00b80e69173005c8c748b5802e2ad23c8c0170f210eb600b83ac9167005c6cb46ef802e1bba454c0171a55229e00b93e8914b005c57048a3802e28ca209c0170825227e00b8abe8adb005c2b6474b802e1d2a403c017100d227600b8a109137005c5554899802e407a04ac0170129040e00b8102912f005c57e4669802e19a2407c017101d224e00b933a8e5f005c3974107802e041a299c0170a65221e00b927090bf005c42f4691802e1a42442c01721d1220e00b9022818b005c0624881802e3f4a33fc0170cfd21ce00b90be90e3005c831486b802e3db2431c0171e89215600b8f428c67005c319402b802e00aa423c06d14e120e68d1819f067e36da41ac2ef1d81188631092ca904704bca11481f9c722f4c75f479b802e1e6a0dbc07b036e02c240dc16502d2014c8f5481781e648b2404c74117591fd619c80d28d2f3e14167438993ee0e241c983971429170e2e1881700f600a434b47d596da2dc42908b7e8f9b1f34523838914f91f361c9838714851f263e38bff18ce0d0c62447c78f8e290460647c786760d2462c47bb8b621c623cac7951a9a0d0c69d479586760d246a0476f8b0e3fa23b6cc4120522f9a3b4c07911f11d263a48e89067639fa3a4c349068639ea36fc2b71f3d057e649815f0dbe0d2c4fe4723960e1c4c14782950ecd086e3918b0b043615645cc4723851e0a5465047139742346a382c705160d1bde37b87131dc20d1478947138dee0d2c19e8ef08e0b1c1419f8ed51aca0a3475147059d5234fc1468e7c8def378c6da833f1b811bd603d82ef01611bce35586a9169d1bc61a591a28dab0d241a68dc08d8b096c675469f97f633f45dc4297852e0a7476a83431d5118b63168b5306860a64696462d9aca0a6469c458b9c3a392419f8e2a8b0301ec3aa86c48ac7301c605442791b2109c29189cc884f23644e542738b02162c25084d70945086e73a8d2282bf158c8a98e1281131c3c207401584e6005410d8088804f16741ca8f92804700a4466401584e60224431802903ce07a400a8427119a06bc39583d1081a28d4462401584e6057c31680290112009c00a8023003a0594454875f1eba2322316c02926a6052c462408984e60224469862d0ea604f2044c62d04e6057c0148027002a008c0f281e9003a1a7c04481850d771c3c1c1469f80524d243a988e08c5b09cc21c462983ce078c948914b01610b2616490770161109e0af8273885e09cc0f181e910c109ce03d80b1084e23c431781e70c521b3413984031d31109e03d80b10c5e079c0f186210eaa1b0421390768c3f22ec05843fb913a30a41fd41bb9ed606ea27dc5c922dd10d600b81e715d5102687a8209009a0b32200d29f0dda1d1a1d3c7550ea60a0e594802914ed043684d8877209a100403d80b1061e0e9a012c43120ed005e6138017110600a444b40178eaa187c03d862d0d821d5c27d861f00f618b40128283002e03c434f925d041a098410881ef021a24c4058843521ba4ce420486bb080607148d746bb91a201b448f4409881245fa27dc62d00f60094141861f0eaa1b0403d8017004a03c434f842b09f51a7e03d80b1002e187c16687a903de0842342c3091d8113ee316802505060b3a166cbbd059a02c21fcce051c260d146c042b385661dba167c2cf235202c20a5c725268d02c60a580290162073c342814b00da26320a5c6f101621a7c0a583f914ad052e37880b10daa27744ad81d114ca052c83087f501fa042452a8a61072a) (ReplayFast.packedGroup 6 0x23ba10ec095003201540268c8323da061c10e82f51906078410f432793d630c4539421f8bf61b8c34e90f2843b078442487ff1efe087454d8ab3154a1c7c22f84fd12362a3c07e906119b90876429900510921ffc8918ab1154617fc2d9915883e307845598aa506ce29420f0c1a51566148455241a58a56148c5504187812a006402a91ed009a320c02380130022003c2fd81e30a7607440e487fd14761e6c44d849f0d3a194c253866f0cea1a049f08863041611746438fc3034a07c41fa82f9030d0696014806d0c1e2d7c5178cdd0a9616643f2418783e2106c3f0884f0dc104762918ab08033025400c853b0b5a04740c3847f11e5061e29d81a5030e1f0c329820c834b112c3ee8208823b14ec2fd81e30d7a1ff407689ab073e184432a876b0b9a12b444b8899034a124445686cb056a11ca04ac1d10eb100660f085fb23da074400c86bd01da26ac0c384f109da33ec25385d5095a12bc3a38519056a0f742b381f1012a19bc0e488ef023a2a3c4f78a77072a105a08ed05302e102562b381e30a3202541078619043a03f4082811d044608ec5268a5122ca293a10ec567114a0fc40e48ce70fb61f8c7bf900502e21c7c54741f18c1e2a1c54d8a970bba49920b8c16f0c0d02560f1889703f607240b481710c66048404a8133140600ac235821d00e505c64178121012b07242b38519114a0fc40998095148217bc2de841902de3e3a04ac37304d900660f081d123da17ec0f180190fa6061c10886190c36193c36580950e7605c425780e509e105c604a81c9030e17ec0f884f109da17342ea812102e1086e5858ed5052a34e20b8c5190ace22941f883c902d20f9409b906102e20be410d8a75156e4e644f6421b84362bca0b8c60f153616540b841f1825604b423940958bf602520c3c5fb03de02563a384fb025a33ea00cc1e103a247b40f18653102e1ac439c895b041a226402c80190baa134c25784cb112e07c40158095020a061c09c821f04a649f41d641f183c6256c329820d0d62226402c8019095e12ac26584d30baa072439984b7064e218c44288d103e20c8c4ba8bf683e319642ea895b0ca608340f188f1088a32b40f882ef043e1b4408f855b00521f54767455b843e0fd40e2811f147105c60b885dd228a29f2222c33914b6156c0988bcf1182111417c860f953201b45c144459d76191438084450eba00ec679455b8452087c08f86d105de2f3c7688dab198620ec766421f881e229200cc5fb003217640fac1ad035600aa02cc57d0aa2234a00cc1c906721ac42fd8733020a46c4045835b030e00642ec8d2f075a4c4200cc08b00b2006c00c8229035e0a1419b86e911be0bbc48684b703ea137c7678ed71b56330c8fc8ecc83eb2f3c46086fb10b63fc41778dab0eba3b320c3c72f08d6061a0f0c1e31f1215340e885f70eb233fc99481e10032008425780e5020206b499192670392176438d87390c2222cc28c855b0542206c36881f7144e314410f840f03ea183c580817102de181c1fa902c8c1f330c7648e5b047220b20fac6d11d6a103c580817107ea3c0a0f0cf8903a233fc3ac865503c6225c0f08a570c1e112c479837f144e07d43c8882f111e218c3588a5988d62952307ccff0bee1af4076860f0ed6223c7d44a5799fe17dc32a81e309ae156c3078fa903de223c38580170e31183e00d81f7039246022adc54d0992499c26b8cff03c6112c479888f144e1e420f0c1e3112e3e240e88759265217dc2a686550e9600ac225820f0356050435e82ff135620bc3118a55110a078452b84c908e7183c23986d90ab5295e0e887590c3e03b435e88f50e760a1c16646238c4612b44414a559132153a520ca7d13ca29b47dd8a86947f0b5c7494a3d805201b45c34a399d72353c1468e8a91373abc0f1802b113628e251dc5d30b92013451cc05509d528de96a86c68e1b08e472a470b8e161c3443988550e8d28ce2d887bb1f22437a0dcc5a503720d6c1af868103e91e3e55e878e944f21942d2854d030a1f0400b86610e5d23660148ad285130a2446c40f1851203c2512c28917ad102614484088d2f0a2434b4a2385122f6a103c289040d1886144862094430a248d348238512208a2b2c289183502c62b280b0873f0e7c058409d813a02c20c8c2890321039e07380b086fb0df405841b9851206e220ac415016101ee03d80b08b7716ec0584a1d85124b3a50dc2891f0d199614486648ccf0a2433346ef8dde02c2508c2891a41283e1448d30941b0a249114a01851248ba110c289044127f6144900288470a2421149f785124d0a448c289112127d61448fcc91af0a2446b49f3851230424eec289172d27665b280b0927724ec058489f913e02c24ebcb31016115b62b680b093a7323405849cf851231da0cbc289032d27361448bd493970a2497e49c985122eca4e3c28917a12486144892092f70a244bd46478512191a4e2c2891df51e1e1448786936f0a248d246ff85121bfa4d8c28915f126be1448aec8f270a243c94111851204424d5d2df01611ff63fe80b08fdf1fbc05849a985122ea24d2c28915a11f4614487d087930a241e449a385124f1a4cfc289201526761449232932f0a24599403d807a02c2492c289124916a614485a893270a2494a4991851250a23cbc2890f2d263e144935482af0a240ab498d8512))) (q (q (ReplayFast.packedGroup 6 0x2184217803d07de466c3a1803d10c20f941f7872b0f8e0aba02fc03900c2162c651803d1c4a0fcc3e3886106721d8404482a51762017c6db88f701ae0fbc1f285fb0e560abe1d88171877205c206bc42f10c1017e02f80d71205017e12584b709ca386c322803508ee11043f9877900be265c6b342a58ac6303c091c98f0271022601e83f30672022407dc9f527ea2b341ae80c1201e17f44448db6811300f401c88611012303a030c039067221841f9803d011216f407d812300c21bec710842d0aea1aac4b3406180c21d84607868f0b023f0495085a8824703ec01e812319ee0a8e216886082470ce443087c707e600f404480390ac6303c49584cb0e7a2eb207dc33910c20fcc01e8089007204dc607842f007a21843a083ee811304b404440d783aa03ea044c9f527ea2b341ae84d90bf9018637d919a807b00f42de803910c20abc3a482bb0ec20b5c16a8d67038a386201ec0391c4600e406b8e1f00c21d2405b8861101203441658e2101e60fcc36b858b007a12dc26081231c36359c04487b10eea0dec237848f194609448e9408980a6048c6b3807b271a0b8c1d18e1921de3f240448468807b21840798039101201843a480d71c3e388436b858b007a02dc3438e250c7e01ec15182a4807b0344165802f0076328c70d803d04b2123c6f385450a0e0b846b342a5816e036a06bc8611012034403082cb0e9200e471080d705d2388c15280b70776386c01d80da877719342468fc504ca328c01780da85d300e443088091c42035c0308749016e034416583f3054a036c017803b1946386c13282b38c9a1832152c03910c2202471080d700c21d2405b86871c4a18fc03d82a38ef61e0c7d18845271a0acc357422d9ed618ca06bc3f3096e130425f8e1b11d2162a030c86105461d8401c88091c421b647118f8d1c3d00e6430834906760a944048cf500c200e473f82a30ec21b647798f8d09f900e62de8861101233d403d833b069203cc1f98271059600e4663822d0236035a116cd7705d204d4776878b045a3bcc12c8e5e85d301ec2d940d786760d24184826509fa3bcc36b93cd1dd900e605b880919ea0914436879f1f464e343d387770f0200e419d834901e6035c06d84b7097e3bb477981231aee2754113c2270f450ace1d182e880c32184152833b06920fcc15d82af0ec21d2403082b305ae044c6bb42b39e6e0b5c6bb406190c20a944048cf5055e1d2415d8761047e2ec41f9864300f60cec1a487c70672005425b82b307d21ccc2fd893d10823e6c16b81db23fe35dc7758cc700c21344062873b0bb10ace32c8860854b0cec1a487c710c21c045d882a50ec20a641458ef11cfe0acc49584f307763fa2152c34906761c0437d8cf5052639fc1528ef28e3f17e44e4470186760d242de829d0df63bc22dec7950b791bee40488608dd30f745c046c782620494165465981e618c603d861187ba1d62262c5a71fae131480845e1830a35ca2decd03067e344a2d9c19d03b1156e03d83e889fb0cec1a48eee87f30fe427e8da1068636b227ec34117f913ee6528c9b069a334227cc52716e112be03c87c8895b136c86a44a783de0ed40a2832e868f0d1c6c48e49069638aa1a3c3471bb60d246df4347868e0d34786436d81e633741cf81a3094e00a41b68a2e894f07bc07985bc88bf14a4291863108bd11fe3ea802903c1117e294852316e9102e4c3861b0815105e7428f0f052a35221e4d33d07050d46023812f04210ba639983e885073ec432886c6834b00a453d41a383de03cc0d1842f0505068e036842f034607bc53641a3805207bc0d28a7905d20d44537900f034629c21a8c1ef0052069453c85e1103217fa0d2c1ef00520f242ee8a750bb616cc2ef8847034a29ac20883e5201e29bc1a88a73135625721a8c71f10f620048ac41a5a01e29bc2cd91ed0ebe014c43285a50a9a00540d7872b24ce201c1a884af114e29cc0d2845d261213e21e4c1ef08220f240d783dd0e560ba42a685f90b4a1d7c8f689a911ea1d044c682f9082e072467b89750f51105e0f7802905d216944ef8425230616740b9817f276629a41f889b2879307bc01493a314d50ba6174806d03de29d47a088251efe16fa174c2e900da0f2422f84170b2a07bc534912114f1117e03681ef14d205cc4ef8445839225721e4c06d03de29d2174c06d03de29d403681ef1e8220943ff8f7f079201ec536895d20c203f408482e914e50f2603681ef0792010c536441783de1d5453643c9a0c203f403681ef0792257442381090d4629ca1e4c70f030a01b45969061081a07bc4ae811f022600641fe88aa875b29ac0148b1c873f2d7c0148a8e864f194c360421f9e2a3a2c1478eb8843b225c611802a83e30bd454b41878bde2794536838b14f905c637e8792812b194c1034019839e02543a98187012a006402a91ed009a320c2fd81c9043a07bc3a0856709da13c428c84a7043e0bd40b88ab3154a27bc53b81f108be0e540fc84f92312200a0b8c56702e220c4823832723b6279c6188a6e843f183c54d8a971526476c891421d803207240c3809500aa0134641821d005201b43ea8a2f16e22dfc10f8adb06ce0bdc4e9421f805207f43fa8b28843b025400c818700aa47b40268c8303c208743078a9b152e2a4c891916508be209407e87ff1efe24748c28a7d20c2) (ReplayFast.packedGroup 6 0x15f4097800b022e161425081ef01ea13ac00080510122154c0ff928904aa10d441681df063608c20efc1df187d045e00580510b0e193c7fe820c81eb002c028812f03de02440f185850afa0d441b4850701ea03041528117025201cc250849d84ae251a1b4c0910b0a15f449784a1093604a49fa4351825e07bc0f183690b0a15f4250894309350c6e428866c8017002c09781ef17da0c6c09682a583c6154c2c2857d093a126c4a482a4863715344a942d78cda48f2152c08d110d002e09782d7054a1534617857d0b0a002c24e84a104c214b2005c12f00162cac16bc1ef18410876638854d05ae2fb4473400b825e02440f7821d03ee01ec2a682a511ce0b5c5e5800b001a4b1462142d786362f12152c12f03de2fb210ec5cf0b8a1d1c10e8bed0a9a239c55c86ad18e108762a68bed11ce03545e2412f8b0e15f410e8351025d08de152883b0cf22edc1a58bcc825f15f410e80470b0e08dc051812f041d08de03d85850afa08749b9849b0266426210ec0b90b123da410e854d17da334c40c421d8afa1614250864f093a02e427482d701e61e5c03d880905520874107800f034603cc2be8585093a128423785d10b0e16247b481d90242071c42382370712482c1c142378a9a2fac5e18c63187a317411b80290fd9211e1d78078843b01ec0f185d10b9a154c2c2858903f2095c7b481d9043a048406747978d021e5a41dc2a517e60d2c64546798d3a0a6c1528be70696311a29ccbf319160d1462a44e98b0a15f427484a1093a2624130807b0a5b04dc18444e984be247c2c2857d26e6126c09a830580f60c2216bc5850afa0b5c49782b7123e128216bc04d0b0a15f416b84a10d024dea16bc5850afa4dcc24d812901224fd415f80f50002078c6c28c3f057e05ae16b8bd88123078c2a685530b0a15f4274853b0a720244182852d009a44fc51089870c9e1284944891f014600ac0b580c1000219e461781d88cf302d4147876c8a5b0c1404885cd0b0a17142be84f112b62464023934e860b0244274852d0a7617342c285870b8a15f40f7883b09e2194c18284a1165628342758255000208c4368866c860b07bc33c8261060919e632984eb000208c43478679139920ee0f7809109d214ec26f883b128e09846878506907713a426f804d03de024429d81e30aa616142be84a11082141c060883b0055210612f830490774a2491a483789d60002416cbbf17760b6c5da44eb978a0a3461f40918b9a171404884f103c615442b6807b09d214e429d85850afa13ac2d98675094113ae274853b00f614e42e685c5012213c415c88090d7a15344168c3f15a600a40368b87165244245c1409189d214e429d81e30aa6162407384eb01223da415f82b70a9a154c2db882d83ee01ec61f82f100c113ae03d84e90a7214ec0ec44e98b9a16142e2857d09d213ac24e849b12920b0a40ccc2f145a00a44f6480380860cca400c83300f51f968d981968fc33b0c36e8f208fbb00f470a47db918230ba3eaccf70d520bbc399875901e63b023e9c9cf040e31123e8c7cf1f62273c7e087391fd11f3e39f84e727ed026e30692830c1a01ec617845b13a235e4145809a8f8f0ce44308fe319651ea67aa87a91ea5119e288851308ce1b323d4d0ef10a11e7e77c82951a851e6e23d935d006a500a3cac553027e1ef23c8c83712fd09de13b896c8f171d5436440738b1216142a980728f07094477c477b98f233b23aed3f51a0e139c05f8f3b0e931ce44e743e78ca6014410643bf92ea0efc4ba898107ce09fa39ec37914d91cbe6178b2685cf0824105801305cd1c7e4fb861d1a1516fe0cb801126b111160698a7688230e64859437980520de4534844513be16fc53b859d08224e7c30344118a5214ac2918a71082225722dfc02903a22572222c029088910465378ac714e50de6014895d00520de40e881c914ee277c2ce80290b7e21f4802890b23223d045378a71201e29d21bcc029082241840e88109024229dc53986d107fa0de2380c5df12f91046208840d27460eb21cec39d20c11bee55b875f15751bbe23188928c47186c311405988c60162376c46311a1108619c84208d5f4744164444183de110232cc67718bd189e35b862687571bb41d5464582263cda035c1e500d5190e07988c88c7f1ea4165460da2960b1a231c463002916f607989d686cf14841b345a98d721bba2c5c5530fa115d623187ce8ae34d244b7456387ee1c941ca815113f10b462b882d08a8b28444354507800230fc1478c7088831104478413d867204f227ecaa700522dca039c0730055134679d89b087570f141d54469980231c414c8c3e88830c74503442d96c2258a1f5ccd9197a0a6465343bb818e25cc48a43b98d7a13b2174c06d148d01ae05e806b00550b8e44083ce855f25d42ec42a5978627fc63142a3835e0f92144c70f0f7503ee38f878681af0a249fa4089968e01b453e4061938201b44b1405f8ace061a01ec3f3067200f402f80610112049407d408981ae0ce4030805f007a00e443083f30f8e158c60780890762263c7a38a04811324ac1f588f10e790186430842b00be04c402f886107e603cc2d9405f80be0a8c044803900c2162c01e83f310c20ce41f783e50e560a942fd86fb0512466c4ba84ee854b218407993f50b7a15d44b6852912cd022637d805f0256)) (q (ReplayFast.packedGroup 6 0x1a24164403f807e037c3ab8954807f25340148940801b033c006803f0086157201fc00d019e00fc06fc06d128100fe01f810d034605d41c581a301be0f5c067911f12de179c4a9807b0e3a167495e8827105221a4810932103261ab40a4932912cd043607983d4807f033c036895f019e01b44b180cf00da00340b98940801b033c036800d0396258a006c0df019e07bc00a81a3005205e4006896f007e25a4086895f20c21c3c07e87110792197c4a9859f0d46259a086c029034600342b8403f8052068c08680df019e00a40d1800d12de07bc00a81470cbe254a006c0cf01be00a40f7801507ba04bc01f896907fa0bb420d87e3028e003201fc0cf01be04bc83080fd07ba1cac0d784f505f2459446a852312a62124371854d007e22442d385f911ea277434e8f7112ea3442097c1a30052043651a895e81bf04bc06f81a301e60f54086814b085904be067806d12c1037e06f886701be03cc03080df07d21c9401483f7025e254c3af814902aa02144a0415581be061438783e9025e254c2a7845d23da17e42d28029019e147c7c890a312ca193443c859b0a561cdc262412f87ee1c94a0b80ce81bf010c067c0f30f4625b2042ca0b034500368928952801315340048c2f02aa17142a6800b1f12002404285cd09e2239c1bd800d178e2f2c25d8bc8810b021415c80cf022e3182067cb2b174a15340058f8918ba002423d8b6f00522a8a042c085165600242a6800b1f12037c0678251025e06345f7847b08862b7c5b787e904a60e3c7d793fb1a6904be59593950012153440c40cf819e2cac5d3411784c20c0a06fc0cf18de0ae42a6800b1f1217342e28261125e1294185912f0c8d021615c85870afa062c1f34009810a0024067c1ef0572161c2be89890e3102d60958cf6810b04bc004808505720f9c129826104520b04595854d00163e246ba812b27ea062425b8c6b174e31bc60b805d0f35021600481e305720f9c1298b2b00a2021406780b501ab047c0de40b58ba2173405a40cf84a6098415c85850b0e08c449c866c810b161c15c895906aa0f9c129826105820144329800b0ba2173c2e6854d0b0a17141e782310cda214487b8065886204dc67b40098a9a154c0328085001102d60678072801304bc05a80650a9a002c7c485510aa60ad4004888d00020a545e38bb70ab22f3205ac0650a9a002c7c480b50a9a154c042c05106aa05b2032c06518c6315404281a3067e322a042cc7100cb019400580850cc61292032c54d0aa6019402880d503de05b206ac0d502aa045c150854d00163e2400085cd0b8a13c406f8ba718d6002c23d8c6f18e60984670411781aa161c2c483830b9a17142a6800b1f1205542788c171896316c1b28bc518d631d45d384c1067e2d2c58b847b022e31ba06ac0650b0e17342e2854d00163e240aa84f10afa097c411881104be03542a6800b1f1201ec150800101be10f42c38589070605aa06ac54d00163e24635406582aa0354408806482d7316c6258c1702d60d9412a416b94962a541c68a7e81ab17342e2854d00163e240aa84f101aa0ad45e281550b9a17142a6800b1f1213c406a82b519a6171403d93950b9a15340058f8909e231ac26089e9005228a206ad3950b0e16241c1854d00163e2406a81ef034626240b58c5d17862e945f58c61098211ec0a88a3082d705ac1c5821d03be2f0210ec33d06ca2f8a0efc54d00163e246278ba318a6130423d8a3082d715340058f8902d6077c0a8833d142e313a0efc54d00163e245f78bf11736130423d8b4a82d715340058f89178e2edc0a88a1681ab4e542c385890706305c6258c5b06ca334c2a6800b1f12278450c8a1701aa2f1a0aac92f010900260798811272a10ac004412f8a9a002c7c48bec80d730bc5ae40658b8a15340058f890b9a13c410e400b8016161c2be8065092a1c62032c1df001601942a690e503c623cc2a8856d09ae16142be867509450196005854d00ca077c479812f0556000487281e309b205ac7d481ef00aa195461f83170aa601ac33186932479019600581df11e604bc155854d21ca078c2a980e70caa05546c280651eaa1b4412e412f8016161c2be812e82d7002c479807b0a9a43942e685850b8a15f430b86df02d509762c2858705ad08ce0f7844b0569077e2c38ffc837b10c467b416ba8220c22097c2790e31002e09781ef03be002c61f40f596f602460148aae801704bc0f78c5b00160934125823318de305c33181bd174d002e152825d025e03d40fb807b0122002c3538ad6801711bc048812f03de002c07a825d005231ac0b587ed178905ae155864502d60002152c12f03de002c07a81f7054a316c03d82ad15ba00a452942ad849617945d342a58b9e04bc0f780f50b8a1d1c0f1855110aa19d4042425d825e03d40f782a5000209741618c70854b04bc07a81ef055a31c212ec1e3025e002c07a81df0b0e15f438c82711306001c0f78c7283bf04bc07a820303ee01ec005835503de024423781e3056e0a8415c800103be097406f8c7084bb16142be8663247a09642bd830881bf01ec2c38589070631ac62d8c4b178a305c32080b709820d9406f825580522d020efc5850afa126c2508135025e03d40fb830481eb03d42be812f00160d5412e81178c9e15d207ac0f5001604bc0f7811707ce077c5e241178b0e) (ReplayFast.packedGroup 6 0xd2c19e8cc71dd6092c0c68fa900fe095c02e8e5e83bb068c15f80c7006e202437b82a9173e02dc0ee8f0901b612dc25f8b8b116d077615a81ef03460d147528edd1f52095c1698c1c83b710bc05581a303de26241f783e50dfe08444c387410022003c49986f7018e0a6c0cdc1df1831003e0d18b07001e077209dc6f1060d031e063888a815710bc0cd80ab0c9a192c327861d0e2e19f433d813b03e618740d181ef01e61d648f6816903b6054e0e48ad30ec104ee07981f30eb21cec0c28fad03460fcc0f780f30416087409d8a4f032629240d081c90a56054c1788347066a22343b68547076a133431f413b8346087409d8a48843b0e4c17d886e827703cc0ec81a307e607bc0c989db0a564e641a383f1024204ea105c1a301e62a6c5238a93153217742ff8829216e408410589e5090a3d9a105c1c912c507ce0f7856683b74a7c57b83b30c7d04ee830813a833710bc0d1864f03de18741058d0b01561d84326864b0c3203cc38b87150cfa19ec0f9819b043a24dc11181db02d2052c0e482f083b70a640ed87a71fe215548f688ff0d4e0bd456e42238f921d84115866b1c19066e0d1876103e61f240f78e2f044a383411183e323de21d42f1819b08da1b6c71892bb1bd9088e0d187dd01e6064c36d822300520bc452181c906d64e644ed422381e6052a0f9c7c9041200f43e68225067600a40f98df0843b3c241a18edc8417187432781ef03460fcc1988333041602ac32583b30c7e050c38b867d242e068c1f983b3175a1d541ee8389033d082e055864f0c96068c1f983b30c7e03cc4d2863081b31e8c54d40ab815610c433e81c9061102ae218864d0c9e18740f780d90156082c0b4821d0445082e0d181ef19820cc41f940ab841603641f881ef0862193c30e861b0c32068c079840d0e1e06141f2814d1e92159c11187430e761c5c33e867b02d20c241f9833500f2006c00981450b221764055846d0a0613ec61b83470df208c403e8aa515263ed4551423181e629440a58fb5149d082e06c81ef0862193c30e861b0c32068c079867d0712103438781850e2e19ec105814d06123d242b381690e861cec1f9833500f2006c0a285910bb211b42818c37068e1be41ca8397148d03660f784310c3a068c118867d07120364387818519be0e047a3905f066908c60f784310c96193c30e861b034608c41f783e505461cec11983f307a20d7468f423387ca07bc07983b309ba1e2408a81d8846307bc21880f3044605a4308864f0c3a068c0f783f306620cd4387881d19be3d1a111c64d044647b40a6422388621ba210ed1ed07dd082e218864d01e647b43ac420986920cfc3ee41df83be0d2c19e8eaa83bf36b419f8da083bb086c1a58b091b2906a658387050ece0a3c5ce8712818f031c6a0833d1a99031e1a583451a75003e0d1800f018e2c241478c05075e0b546ae40c7801e068c5858cf106962c1a007c1a3051a0a6c007408188f2031c14e8080828f11ec0a3400f86723a8c0d48d9d13ee187437f8e9f001e0cfc73e8d0b02821bfc144890083530d2c74340c79a1a35841498d24817b031c05e863e83272b6c0148a5081f71cac0d181ef18c638bc3a18f130daa0d0c77083b302820ed43c4898d01f616dc2fe8fe082e30ec41d9817083171a2c398417385f201120b5cf4f0801058e0f181e70591057626f93f682b72a5428e8a96829f1b0c01488d6825f0b1429084fc81a71ecc3a74045808a07340304045808a26b40c58060808b05ac4b180d312a601b409e8995208201144d040d381a62684030814f27de04bc01f414f8ace258a069c96300da034c0a790411359053e030816b02e6363a097c0610b42058c0ad92bf0be2153444a816b13861c740b989ad035e182c800900f02ba26e41db89bd113a22e421b404586c201840e68555032604bc4bc803f12c6053c2cc854b00da270c09e89950e3a05d40d48c991eca21a442689a712d626b421d81f712960d7c656804521b226e4402876510f211c42dc41a98e1231fa0c9c96300c2073401f8953138605d43c7907e82c701844dd8163137a113440a416380c20734030803f0ea6270c03085f10e6616844dd89630fb226b40d78cc500da04f44ca86a7112a201416e87d510f625e40fb884f0b7a0bac80086e318560f840b185270cde22e43fc87f10a65062e01f875302e7428c43b8c991efe258c0d489c326d63f1c4a9416b8ea601820aad3e510a905361f6855a82970ba456d40d99f720e22040cdfd052a343201ac789082e2c1c0078035183e20446a182951d0100d6007816b160e1e2401a847b0296055414a875b1c9e1fcc74082530ef207bc0d189910416366430c8fbd1ade016c06c814d0101055668a82531a8607bc1058b4d0411052e007816b006a10cc31b878903ba196c02e815523160d840b98d1d0d0e0b7c13a8d431a8a068c476814b1a7505ce007816b00ba08f423d803523ee1d6a0b5cb070f1205ac14a8e8304663a020b5cb070f12351c68e82330f3d05563d687eb0d564d72007cb070f12352c77c8811183e003c789414b86220c4c475400f9df208cc783863b034607bc0a58991041608246e086f70c32003ca1282e70fd20d847d7918b0446399a0a5c47b0452094c73381478cb619cc23d883d0eee3412097c391007d043665e870d1d59037e35780cf8d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d04004805f00021cec00740058e861d043aa800900be000439d8005001f013479d89cb003226c2002c00f07c90006000800503d602dc0f780b90aa20f940d1804d132e02641478539075e137204cc1ef0172068c5f38c47069630f2002c001034618fc8d18005060e0d34604828f17f5017e00487550e82068c0f7805f07ca0ecc04c800501720a5c34f40998eaa1cec3a1817107c9017e0f7805f135e017c0f580090e82026405b873b0e8605c204cc1ef0816017e00487550e821cec3a181a307ca0ecc1fc809905322f840b840358a5213e2004c7550e821cec3a1802d03de0f940a18009006a04ec08f81c920c2017a004c2a307ca068c0f780f302564fd40ec830b01ae002466093eb022209ac9ca90550c25002600484d082871d5415183e50e761d0c0a1800902e1050e1d883b3034607bc3e483f30dfa23e40e3858302fd04ee3aa8cf6820f0ff42018b5e81f71c8c01a81a9067e0a6c10d40b7834607bc34f80b9046d02ae1da83e4813302640558ef10682378a055c34d068636d204cce4d1b160d14710408f83de2bdc7eb8fe280bb01743d5918a80f3073c4b0403d93ca01b4517403b809a193c108402d8e2e00b421781a303de00f401d8bad0e821d0c03c83dd076605e40c2856702fe061c2ae80b7010304ec0cf4079828607bc07d8d7302fa206a01dc42f01e61d6401e803b0e2a1c5c016842f0e821d0c39d807903de02040a0807f103502061ee815b0b221a0433b81ef002a020404781a1039211b404c80ab028a031e0d6802a8157068c07985d9283e140c2f5834681031d7c1ee815b0d0202040da81ef0f5e06b414340818aba0bfc0f7856702b600540d180f3059603a407686c7022604b413383471e961be44bb83f106e60db4520937f004d01e60d180f307ca0ecc1d7905f00f202040d081d90226047c0af408183460994088815e80f30f941da83b303de0504083881b0c7e072467b403d80761a0433b87150e2e00b421780ab03de00540d183f30f9201e45c087410e861cec4178885007a0f9415181ef002a03cc2ec88a30d3212c44cd85410f0e020201ec1ef1702068c1ee8567029a0fd401e840f0d3500f60d18209007a0cec20780c6829b07bc00a882f110a068c3e483f30d020e0c12d8f4b02a612c440d813f0bb1031e1c083f51c8901e60d1802d07e61c5c21781ef01e605fc3a1875880771c5c0f780c7029a1d0c01d817f018e00ec05587170e2a05340f7807f00f1056e0d181ef095d01e640d81690026154c8f6851f056100ee055842f005a1c5c38a80c7029a1d0c39d803b07ca068c0f780f30ebe0fcc03c80fb0ace0dd433081a10d064f4c2488497068e09dc3fe845f0df22adc0a88dc3072a056a07dc1a307e607bc2f0403b834607bc32e8fc501f60fcc03c81990376178401d41bb83460fcc0f786a4833307bc0d183f300f21ebc36585e127a503ee7e2865d03de03ec09f84250376070c4cc8199027e17440a683e5034607bc079851f0922125c9e985b7077207242b3842707ea1f3477e41bb8ba207bc25387af02fa4f4c36540fb83de06ec0a080fb084906ee0f7801503461f2487f822c81f701e494f8ffb0c5605f401d40c7885e03cc3ac83dd0e761d0c40b87150e2e00b405581ef002a068c151856703761f3407d80c707e61f2487f817f0cc2164434184131146118424b83b10f0e195c22f808082ff05fc0bc8424837741840c2840d27260e12083c1ef000a2bdc4c691ec818f0ecc0cf878902560c2a05bc12b0f1100b621781ef01e64dcc0ed802d016e4dc402880c70e2e06840be81ba818f041c0f780b7005a076c21780f3018e06ee3088576818f1c5438b802d03de02dc9b8801327e600447d481db056a0afc4049373085e02ac07981850eb21d0c1ee8079066a1644330862b0d06122409c81c1018d041e079842f03b1031e27693e108c212d205bc02d03b60ad415f8809055210bc07981f90d0202dc38b87150eb21d0c39d83dd03de01e412b9373030a16441c28107018e43b2083c1ef26e6005407991831f1206ec282820b065a0f0400c854123ce041a0ddc0f303b2071409c40c7828201fc48040b783de00b499a84a703b607e415a82bf26e610bc00a80f30e2e1c5433b87590e861cec1ee93cb1ae60cbc873801b004202dc23688a6816f03cc2ec85910a16140c09c81d880771b2c28485d8805b10bc5c081ef005a01449b881db10120aa400a87430e761c5c87f8681110a00ec03fc1c9001900ee3a284ff037605a2016c1db056a068c0ee814d0e6601fc014875f005a0bd40ef402d83460afc06388090dee0aa45cf80b70d0e00ec016821d0d023e2201dc03b044500b60d188090dee0aa45cf8687057e031c05b81ef1f524dc4016821d044719042608842843b3c246de83451db9082e0f7801501e61a04442935116fa150203fc42f03de159c0ed81dd029a01fc079875f0c1e325c54d41dd83b60e8c03fc2bf10120aa40f793730346031c37b8b9f016e1a1c9c687b10f6a1edc7d187630eea1e04422807f03ba326c6e2802f1f2a036c6de84b7097e2e2c6df41dd8346202437b82a9173e1a1c15f80c7016e0ad40f7937303ba0cfc7ca8db31f52095c27b41dd914200bc06d84b7097e130445b8b8b1bad01fe0d182a9173e0afc06380b710121bdc15a81ef26e6215c01b81dd03be) (ReplayFast.packedGroup 6 0x66e00081991cd64d2c16441998002063c6bd82db1d81063e09080011e3e044c08f82cd00723c9c7c68f22830f00a454f417f9f56439439a885c82fb0004237847b08ae3c6a0b8c00100f610c441a416f800246aa002c001000a10a48284165800223344db415f8002030405f88cd1fd1056e0008c7282a709fc1408021277d05362188302828f1ef497c414582ca17f40b641438032076208ec6250c3a21cc456411786420d62019c0331ae1044608b82b881e71a3c4cf8f9081b31a3c36040d781ae036429f8537229d036606b80f30c1a17c42d092d501b2047c9fb8207262a03cc07d40d98be2168496a80f32002498402980d90c1a047c07d87a908ae133c358846681f71b4424340d989ca27ca06bc5a101e62774066ccf70c1902f69e985cd22ad02e6191802a816f0efc03d40ab940e23c204cc61b140100c677c8dcd1dca39ac66c8acb006208ba049c2631e3a1b6475e408f9aaa2fa475f40859ab20a3474a4081809a194c3ae40618e7e283a02fc061028a009c02f804d03d202fc015807b0b0200645084061804e01ec2c0805f09ce194c218875505de1f4a02fc755000b01ec013806111e6017c1aa8581000a4ca47ff8f88800b0004013805f086201ec03088f300aa160426b84e106aa07a419384230d921a2c41b8005028a0cdc0d9888100aa33fc9948f8901261a04597406180be009c1aa858100c20004218807b185e01fe36488c080c317dc2b4405f8b02009c03d895b0f1a2564225843100021f6c01fc5bf00f500e636b86dd1d81009e0138581086201ec000803f0a9a17dc21481cf007218342729283009626dc80389230bae2c0a01cc429004e160401f85f700f600e403090070b06017a030c07b007216042fb854d099e17641e2880080bf263c0e3403f83961d5c013843100f600043aa8423007e017c30681cf0f8e2694969835f1006111202fc75500f6009c50e85810d1e00e41d5899f00be134c3b787f680bf1604218807b0002356c8de90551ee212b43f0403f804e1604273843100f6000430681cb08521f9403d80270eaa1a3c360842306be25ec4c784dc8073175c2e885cb0786268a016c34d1b49009e00084310592009c1e183c505a2030403d8469005a012c4fa83a103aa1e942fb82ae805b0004659835f0ace073c4ae4027886200040db400f86ba17f45664001885e0002006c63b028d00262ce9024800b1ef4141400181e61d64079875500020014004800d03920182006c3dd03de159c54380f315360bac01e859d001a291c18490a310fa40148c88a9513562a5c291836722462a4c8078a98801b0bfc0304009801a0724000800907ba1d54399800e80131d54000800500120bac83c802903460e541c9855d05fe276a004c0290eaa00b40d181ef0012061c1ca81850e1e3e444f6857f0a9d00260148001000a0aec17587550e821d0c01680f3083e00243f1859d06a605bc802900f0e0227a2004c02905d6107c3ef87e32042401430186070bbe146400488e7218e0472004c5190a56009c2a4800913d1009e22f900f03c100262a48a9f0b46338c0c79010800b07cc000800505520f743aa87410e761d0c01681a303de009c1fa80391c82002419787610db22bd201cc75500020f74207802780020f740028027019a0aa439d87430386056c2ec40278e861cec3a0875500020f7400282a903e6061401381ad11de1b4c72180010e861cec1ee800503de068c3aa81f311de0aa43a08185004e17540d682870ed200e434d4027834607bc0e380bd11de033414385d90ed2313463d8343180500262a981ab03690016004875501e601840e480090eaa03cc06c80090eaa03cc01e8001000a00243aa83dd03e62a1c2ce802701da241454a402780121d54079806080130024006400f8052068c079839f13de1c941fb8563010a052437d4009800a01fc00083dd0eaa03b401481a307fa0024007874d273a16d401389e2801f00a40d1887d10fe4014823870108320e544f4400981e64e8c1cf400580020f743aa8741005a0b2c0f58005007e0024007828901e60e7c01481a3118a33741c3805e801f00a400080f307ba1d541cf872507ee02144f74009807e00143a08001059601fc3aa800107ba00b407981d903de07ac00487c102d2068c0478081001e0ff47da408f80520e547c888190b5a00644f3852513d102063a892db1031002601481ef0bde0fd400480810e4a02144f0408183460c3c02fc7c5069d00fe03f80050e820004165803f00020f743aa81ef148203cc54d802d0f82183c7c885ad19fe2a4c2928a9500321fba01fc00107ba1d54079803f00da0e7a01fc1a3044e1d54079803c800b1d0400082cb0eaa068c00285e900020f740d181ef01e600a402f81ed02a2278c01f80190df2120202fc0290292017c3af89ec80bf00041ee8149001e00a439981a301e61d7c37d83f7004e003400c937e801f00a43af8a8c801300a40798601151d0016002800107ba00b40d181ef029228cc0cd86d9182a0d141a58ede800b05243a081a30dee1d040d180051daa0d2c75940058eaa068c00282f50bd1001600083dd005a07bc519400180be00243aa87410e761d0c00080050c7e068c040883901562634047400580be00243a0802d034607bc002800f013207bc22591ed02d1026644892f301f61c12007c7430eaa)) (q (ReplayFast.packedGroup 6 0x1aa4006407981322892012c429004a01ec04d8078810300046aa829b1d7d0096000807901020094218816308520b34026807b132e073c0c2854480f31d5401280db000201ec2188025017610a410f875500f201b4063851a80f3000403d8431004a02ec214821f07fe01e205dc07b133a000405d8755085210c4012807b17be05c404a80cd06c6036e0638a8500da2d52066c0011a7a0a6c75340c780f61aa40b840bb82a601ea04dc1850ac90256000807b02e20f7c14d8d4e810300042188025036d01be3548b348097000443040258eaa0094000804b00f602540e78c730101012e03d865301b2025402f804b000201b4218807b085228e40e780851d4e39c41d289b480970004218805f0ca601ec06c84291472025403c808501750096000805f0862160403d80250c1a073c27389a503960d647f0809a804b000402f84310eaa160403d868f09e6264c01285f709b613840b7899f237a00046178359159a1b744e84025800201ec4c980cb086213cc6ad88f10bb2108c0c5401d803a00b4012805f06b100960008025003b00b41f08001003a012c03780c7190603ea063c001003a012c066406f80020074025860d19ee00b41af8053003a012c06d806f0e721ef426b84cf08c603fc8b580c681ff000400e80fb0097118c000801d005a01bc07f84df0ea61ce41af804b028227d4015812b124211fc5f241418d6e1ac40af80e5138a016418540ff8d621adc44c84e523da137c39c85fb265a19d41af886325a6012c2a88f3b0cd103865b8806d152502d6014806d16fd021e000877a80df000416482cf016a007201cc5ad0cea3f9a016c753000200b400e80390c1a01bc09b91b880df000401c82cf0e721ac400e80db005a01bc00a85191966021c255916b1906507c02980c508cd021e000801d01f600e6000806f00721cac39384208073000401c87550bf632ba01cc001005a03ac037801d0d6e1ce42728039119a1f440438145196500e6095802d80de1d5400e85fb01c21ce401c80ff02e60004704802d182503fe00081650c19038600082c900731d5401c40db80021b3a037c06f0eaa0de44ca406f80021d4c3aa801d00de183416484df17ca0de4594852b0a462c8459281131ea901be09580010eaa007408f813700de46e2012c0250039021e000858b027e36c2037c3a706f214ac291932b164100e667b801d800201bc00086bd059e03b400e803900f624ec04381cd00b9021e0008cb280e32b540148a44807301ec3a981d8803b000435e82cf00720074000801501ce03bc04388ac803b000435e82cf01da0b2403d88ad0c3e1ca4393801d08c6261414488850611007600086bd115a1c9c3948039059e03bc0b38071089e007423180e6803b00740c18a59113d021e394816d1fc2169c313817b14b221ca037c6bd059e01ec037407181de238c0b3406f81da0c2416440398ea600e202ec73d06f201b45944039800204fc35e82cf01da05045fb807b105e07640ac856708421cf2019d1e52652472200dc00101c10036001800d02e20114014875312de0ff4998887f208e323a001c1710002006c7608003001a05ca00dc01b0007000c006803302f21704022802912da177c2948001001a00a44b68c711e3e18142a38543104a16bc7bf90c30e061c3c45e895e806700340ec40038002017401c800d03b20114014800304521a14000824d1df1000e000800d031211bc25b88bf0146336456080871e361dcc3d0877d0c7a000c71d8d5709b20adc019405d800200e40068f2300ba1a0445f405d80720034114900f12a6011417886e10052214c892896c8073003401c87f9008a00a44b6852b230e242a01cc00d11b20112019c0391e3d00c60148aa4803733dc006c0010332006c09b914d000206ec66c81990062006c791800d1c76063c6bd805b026e3c7c019819f0cca0b3a018c00100363c8c0068e3b033209240d5402f88ee12f48fa91d2803700040cf800d059e3e34793400d800231c400d864f1a4e0034735401b800200dc368805d033e355c0dd8cd9005e063c6bd805b0062373402881a303c60664791806f001a39ac12992050036036c78d8071010611bc0be8c3b09aa22ca038c0b300e1036e02d80b308f6474c038c7710f0a03fa037c001031e35ec0dd8cd90346067c6ab81990caa3c6c23d91d30ee61fac9fe81a080bb000427a87e6806f0004793400d833206d4000819f1aae06ec66c802f031e35ec02d80311b9a01440d18199041a08441308f2906720d5477c8f231dca003432d863906ca1bac78d821700ba1eb4237882128023e22018c001033200c412981a9006e04d412c914c806f00040cc803104a606a4791819f1aae00dc0d1818f1af602cc66c8431026e0c0c78f847d1e4e474c902877300de01c43be87eb01b64ff425b817f1e3500c60008e6b033200c40dac2ff036900c60008e6b037633640c78149034635ec77c818d00620b841728e931e4e3c541de8938837704c40cc41b5800205c40cc818f1af60c0c1508cce834700040cc81a3035704c466c41a3800206640d18e931f4a39ac11c8ef8834700040d18f23031e35ec11481a905c239aa0d4c0010c9e31c467541a380021e0a0d0c1371e3d067e095819980020664793419b928e0aaa0ccc001033606647358ec1033e4d2c166419f8002063c6bd8b8f147d) (ReplayFast.packedGroup 6 0xa960008b22854700045a0429b80022de214bc001152d09de0008b2484af0004515423b80022dfa117c001170508860008a288437000450a421580022a1a108c00112250826000890e8403000459b41ff80022d620fec001143d0766000891083a7000454d41cf80022a520dcc00113c906ce0008a9c833b0004594419980021d620c9c15903460a2c063418d827e4b4a0c5c7bf033d061e0a587bc82ff16b49dd417183ca4a6c42f8a12829715340058f88828300041cd41178546127c01840f380022a2c0148b5a81e306bc206831d02fd03860fb826e816b000405a8a9681b7080410e40a5883a30a48624043822e18ca018c043014a00c405bc3fd1632242417a856f0b6a4eca052c753008600a405240ab83ee25c432c83e1110e215410e40a5937e2a9a021c0010ff207440214031800200c45b8409b80020762038c071007e00040558029014a064c402887d200a3d044858701016d01c600080ab00e20004055802901b602940c9906103b203f408f8109022629343518a4b0286082c10e898f0d7a026a06dc0010156036c038d3a300e1036e055870f0b6206141fe840d03162c7a05bca4b1492403c52740ab8002052c052c001014a00a40e88978814b1d4c0008a47013726fc529407b82da056423b81e080bf000451e8a9c80870004070403f8002290c0148ace806f066404a8159031a0ea41178818804f000454a806d0c69009604d800c800b00045b585290a56061a001c47f0003073c3ab8431007e1d5401b80250002000c21480270281000e03d8a1d0d1e44d44cf8237000a02dc013800306ed00fe0008431033e0874060807b006e00945088a1b213a101c0d78027043500de3aa821480074a2c0794001886200dc03d80010c9e083401f87570155000606d803701e2000c03d88f30f1610a43ab8043004a000410484f08007029407880db006e01ec001823b0cce05c4492858101b600dc01f807b08521d5c02184410a2e017a0b8c03700f6036c0528003044208ea001c581014a03c401b807b11e61d5c86e8791000502960788037007e078c02384290eae010c012835b033a06bc94380a5114903c606d80372469036e03d803708521d5c0788a01086200fc012814106aa24a406d829711e608442b48c2f0ab21bd48778ecc81e300940218140807f01ec3ab8a21007d02ae026805100860d6a01bc429006e1d5c012406f8da211ca01bc07b006e01bc026899703fe078c05580f08177221444c87ba8157417c2c186ee80df00dc026843100f6112c89f8d0f13624fd414b800f122e095c617403780f6074c0128043035e050413b81d3004a01bc396803f03fe078c82f85830b1e00dc3488718806f074c01b80250086050401f81ff00f61d5406c4037886200da037c431008600940a0807b02fe06cc4938197006f00dc055807a80bf150c05d4043807e0d5403d843100be089c02181ff00de06e42d286ed0d2a05c4055c1d50536070a037c03f06aa10c402f8025044e0f0c02181fd03fe078c03d8c2f04c6439422c8ffd0d02201c44c84d50d2a11ca021c07b11e63eb41318c2e807f10c4037803f0085000600080aa823b000408e42a380022e22049c00101250216000808481f7000407d429780024c6a14ac00119ad0a4e000883685130004243408f8002023a0b1c00102c5037e00080de85070004684410d800204320b5c00102d5033e00080ce8503000465f427f8002237213cc00107d509de00083ba84eb0004171426b80022332132c0010c59098e00088ba84bb00048ad425b80021c2a12cc001081103c600080f084af000445742558002262a129c001115909460008696849f000440f424d800232a2124c0010c5102c600080b0848700041be423d8002105211cc0010b7508de0008d5a8467000412742318002090a117c00113a108b600090ba845700045ef422780020b32112c00117c9088e000914c843f00047a7421d80020b4210dc00112e5085e00091b8842300048bf420b80021832104c00120a107e60008d1683e700046f541ef800235520f6c00118dd07ae0008d5083d3000474641e180023aea0efc00118d50776000874683b7000479041d580023b0a0e5c00119b5071e0008f24838700046ac41bb800230020dbc0011c7906d60008df88357000471a41a980020b3a0d1c001194d06860008e26833f00041644199800236920c8c001187d063e0008ba683170004634418380020b1a0c0c001079905fe00083ca82fb0004753417980023afa0b9c0011ca905be0008e0882db000475e41678002354a0b2c0011921057e0008cd482b3000465e4153800235a20a2c001079d050600083c6819b000474740c7800232da04ac0011d5901fe0008cc8807f0004617807b08964bcc460803f1175010e03d8755008601bc617844b00fe000401281710852414450384f10b85010e000806f185e1d5403d844b004a010c06380cd0852414450384f10129033603f807a818f000403d844b0e3e23042df88ba80ff0004225895900fd01be0a0875500f605c4066804300de031c3fa8aba819b033403d871f00f6112c7d640cd800201ec214802520a216940c84095800201ec5ef842902e2025406683630de5050603d844b0b02256446d40ff8536003206dc001001a366c1478da48177109c001c003013700040c08d528133))) (q (q (ReplayFast.packedGroup 6 0x2c01b80731f62001c42889510c8e255c88685a3202204fc00f807b00fe206c02b8085826e085a03fc5a30a9a06b40d78fd9114e1c3c4c2407b8ca221cc06b4073809a001c01f88f304c23eac09b8ad8809b00ec01b801b0ca2001c228801d0d620834130875f0abe1bb201dc03f006e006c0058651000e4fdc50e86bf0c42081c36084d7088e114434580310076013425282170f2a01cc06b800280e7040c289404d8396076c23e81c68077006c99493f6806f006c32880d90e7e1534507401b8016194400d8f8908b2114c008819700f5006e003801b037a04dc003401b800e006c026814d0016001c32884e10076061c03f8f55099e34bc07d803b03ce1a3c68f8833006e4212026c04d0ba2194400d84e1007601cc3588793003901ce0058651009a0364039407fa3fa01ee00e8073840e0a22026c65100361124003820d04c209cc7fe403f837a001a01dc5cf02f900de2c285510cfe128a00dc00b0ca2001c42893f71f820a9c872868d042e44043a980588017139400393f70c8e255c4a8812b1151001e00d803b000e013c272865108b6271c07c80bf01864fdc323887311e9001e022803b003600dc3e7800b03c60134329812d022e001c3e885d713960724000400b80360114005812d022d002e01d801b226a002a003c00702b5002e01d864b0016006c022826b003a1f444fe85d5025a002c00e8037044a00fc018910100b30b3c164851d00a308ec0148ab28017011400d800b0076057408b8ff70cfa00c406c803e806f011401d801b006e014408b864b0ea6036401f80310d02002a028c03b00a2006a01bc03b003600dc028c75302b900de00d8117093a498401d8653009a078c022811303ae05c407280730fa206341778036807f01ec0c98225007e11dc14581aa80770114006801b010a024403f809300b203ac07280510c9a4e4427180c50076062a062c00d012601fc32e86a902c61d2c4908081025e0bbc0b640518122014202cc09100620214006801b00b2023c7d586db00f50246042800d0036002c3408092810321cc040408f801a05b4132828f1cc2033202cc031003609e4132805908fa50241274085825a006a02cc279001a0a6403d4051803604b4018800d00f6014436d815e80a3006c018800d00f60a3c01f87bf00fd00fe0f484770199006e028801b00b200fc67d8199010317ec0ee403f8036003402286ab0d5201440428519007e00c402c82c70b364784418904700d20724013806d04420be41fd91ed2792078461892e71512410402e406981220ad2028c0590036003402280f70ea6053a01fc01b008a00fc09c822700d2003201fc01b043a00fc12c801b001a011411385350d02023a01fc0450a76006c00686ab018a239c29a8059043a089c3e1822b04c601441aa820d0c9e02048b681590db2432c01f40c58036003435586a9008a14ec02c85a323d603d202cc01b001a0874113804511e601640428535091a023e0ac90cb04d9021600d8227001a011409c8069926201fa02cc01b043a00340228fab1f1217dc95780590a7a1b4403f4059803608747d58f890bee112c8328000803701641058069010a4904042803100b2006c047810d018a11ec063408580b201a4022853b0416194c428808503a9006e034801b00b2011429d93f70e7e032c1498fb10e2a06fc24b401b80d20114090805904162b1400d4069808a01a402c80190415031e0b2828d018d03160f5828d03d101a603489fd05de0752034c0450272016410586530526092408b80550896048c7d590e50e6a168c7f38069032206847db80c510e2032447a41a182464fda0c8c5c90d1621cc51b4123822e0164105865305261384091817d8bae1d22091c0450272045c02c820b0382061a02cc04502460164022817d09b6135c29d803103221b24507819b831e077c23d81ec832301140b9817d0332136c11b417da7ee471c39f823682e714f40b8c75327ed032e325853b1f810166022898f027205c4347899f0c963f04265824902e60a1406582f700e219dc02c888282e7192c3478fc1133e0bdc038805924cd05c6347899f0e72192c7e085fb03221e4a0b7c72b033105660ea86d9038d04360ac82e902f100fe0b9810d02fa1aec1b2803e80ff076c36d81d4801701fc0928071025608cc0cd8113003601fc0928071025608cc38b871515c6251c071804d001605c203fc12b00e2049403f81a102b209140b741a1849608fc0d1407f80fe068412080948533099414c847703550ba623d81e085cf173c1234237841608dc50742e5843a4a3410542e3850e06a216fd0491e7d02de2308030808b011401480b70ea626fc4b740b7808a00a405b896c85bb4f4c01842058a4610fa04ec855043a089c102809c844327a401482208287067c09381a8800300040a1405d8002017201ac0010069041e00081068223000408840d78002035a01ec0010079053e000814e81eb000407a412f800204ba022c00100890b6e000839c8113000404442d780021cf216ac0010b650b4e000860e85a300041cf41f1800207c2167c00108bd0b3600083ac8597000421c42c9800218d202bc00100ad0b1e0008656858b000466e42c3800217a2160c00105890afe00083d88577000458042b7800223ba15ac0010d850ac60008ada855f000449642ad800223f2154c00111f5) (ReplayFast.packedGroup 6 0x9a4133866f00161a7406940618052009c018806d1f56018401291ed03ee0b4c087805c80c300a400f896b027a07dc0ce4019809a1c24202880510ee015c4348045006200a4036801903923254030801f0e3a25ac1db82ff01da02d40c18109095614c42454061804a1af417f80ed0439015e7b287fb005201b402281c90142325402b8027097214ec47082d280af202c02880a10d0212dc2f6851d21ae12a422e84c711620bfc21d8f5b0986034434e85c300860872026c029005e0222024c02510e621540ee404380860154024904b1f51012687280550caa470c97d80431f56078c01283550092077412d86750b5101267d580430caa078c026404383c61954872805523863eac2d18042808f04e40224043804a096c38c40418092010c020865521ca3eac8e1909701460f6a020c0432392009402386b30d7201042d386ec808f010c024802500ae027c121809f008d015e0218b050bf20b62023c0a30631010e0248025008e015c02180611f92115415e86190c3a019402281690286282413d831507e60b5c1bc8c9d0e5e0a9413b82bf0a3a3762032c0651a3204c410e4065a2c206a404d822d0bea190c10f82e680c3011c02b8065028601842fc804303ba087c394828700d216b4628406580c2010c86480af0ebd01862fc8057043e015c02380610bf20194249804300d206a4472918080d317e42a6822d20220d74123406580ae011c0248457014e35b430d821f05c50186024802501420bfc09282388087015c0238049004a010c22b8b05016208b42a685f90e56018403282ff001501960538d6d048e06a2030c04908ae186c62880ad050e050a021c0470092010c02fc07706b1010e249805723921584021888e80af4ffc02091c90b46009435c8056808f4724012865521ca3eac2d1804700af1acc37640479f56012432a91c321ca47242d181dd00871ca43764025804a011201fc7390ed500ee02a8881028d009601f8043008e009411b803a808f00ec32980430492009402b8293000e011c506808b003207d47d88fc080af00ec00c91c6809b19d4439403b808600fc01d82268087001c09881bc8077009451181dc804b171c2fd85f5004a1464022803b00b200148ab846102364f7c0a6403b8e7e17e42fd803b21ca0094021804d00ae00c402f847503d603fc0f0405f82f203fc0f740578bf6009400380450b8e17d408c915700b1013600381250089010e01d8949000d00ee39f8045004a17d42fd85c70076087401fc125000d00ee28c8059000a44048ab8a09022a0942002c031000a149c164402580760344012873f007e019410e403f804a00fc0038135108100fe2fc85fb21ca00ec39f80250bea001c09980d112a60b5413140258e7e00ec0688025049a001c12f814c807717ec01d93f50e7e001c0938129011d00ee021813b00860bac01d85f50bf217ec01f8a99039e074c89186ab230d00fe02182eb007e17d42fd806d058d010e01d85f50bf61cfc1778d370d56009a01dc045007604ac01d82f9025a05b201dc5f50bf60be401d82c7007f1cfc69b81371ac100ee0148043224620c482388292042165401d81490bf217ec0e48169007e088442c8a7f1f964f2454440438bea17e40268ab7153217ec01f88e6807717d42fc803b00860136014806d045d010e2fc85fb0076239c2fa8ab7153200fe2ed86051056213c95a403b807604dc0b3403b8bf217ec39f821d21ca098a00fc01f005200bc02f401f803e00de0e48044803f007c54289f103660bd457481b2803f007c017c1d10089007e00f89f10136418408482c101fa081455d401f8f3206ca00dc5af0061004633181e504160874347864b00850036137823100e1002e005821d01da067c0608d18801708740cf800b04f203040928a1a801701d4003c00b000e04ac0de400b8022015c00d8153003e06d400582e103e5002e008800b0036013400681170c9606ec3628006803f004400d80450376003434e800705d609c414f87b91096007c28c81730dce19bc017806127ed007e006868f0022006c0dd800b022e01844cf401b807e002c003801f00360034003803f12ea1a3c005899f02ae04dc24c402f8016136c29d80310336283c0cc401b800e00dc01d801b00ae004404380450522002c0f48649126a001c017808480af0354003403b800e011409b801b001607ac003811702ce11dc01886810299003600d800b002224d4003800d0076013408b824d127e11dc3f9877900ae01a4140805b006e020a034ccdf029a07e411483d280af003449f87f30ef211dc14e80570502337c0a681f30452341202bc641006e00ba026c065000d00ee0f5829d035500460058011000e019408b403784520532008c011000d006e01f801b04fe0a540058007026e044408b401b80361a3c01d8037133d00ee00d800b022e00fc0b98199006f063c030401b800e06f40038165001a002c00d801f826e045a00dc007053a068c008c2610299002e01f80070256002c00380370076003400d81dd003e094400890ef238500ee47980550caa09848e181dd0e5205fc37640378332002c00686a90d5601a400385f30a5e14f42778cef0b9a25d40d4828311e6098409782230c123f9c7b8401f83860a740db401b944606a2005c03b0036002c029875e801700fc328804d1f82006c2a6803b0e7e)) (q (ReplayFast.packedGroup 6 0x60178001039a01142eb803b0052078c002858f02f605dc0738199007e023c3dd40058116066432a80550026052c0f180ab015a001400b4045813a066201dc65500aa475c0494029808a01a40a5802909aa13240d785d88053035c01d8029008d00ee06b806903ee015432a81e305720a840148cef028a00ec18e80630be617dc049807b0002015432a814b00cd018e6778145063a0c940f18055007619540a588a308d6018c033c01324dd018e0178000808b01a402a81e30182011413a83230179011621a81c5015100ee13a9323017100a6062803b00aa19540f180291102018c0338074805307dc06b802903c6052c02a8069007617dc02287bd018e01ba03ac0d703c633bc35a8a54808b034c82a84ab1f16220201dc0d700d2015432a814b03c6024c8f2804500fe220401d80c700de14bca0f819880d300bc0b74003800607c2032c0031289018600182b68097000c540402d80060a5a010c0031561007600189ee8037000c0dc400f801e005604d80410145004e00d85a70125003e00e800f0026028403c8fa9014d004e001801300960b5a007c04500060b5c04e87290b9e026c11680a1002a02ac00e80130bf600841f98247159a003c1ae844f0161008604e87290136010400a80ab003a17ec01282ab01ba07ec053809300424ca4058835c804317ec04d801d013a173c11680a1048d007601085fb0136007402080dd004a083c7d480d70efd008604d802501ae030c1134013804a005405580a1066a004c016802102fe017a016c0450bf6026c0b59011002a02ac050833500260094010809300bd00860108025005a195402fc0d7014d00b604e872901420a1c0164049816a036a00bc025015602744c287290406005c37640418b8e174c0ee40398ebe025a019c4d7172900c600181d280530acc01940238006073a008c00305ad002604880410061001e032819900fa00e407480e500c2008c38780070b4a1d7c8f68f91239e014c5ca86770101001e004807d00ca03a407280610e1e00941688049031200440038395059a07dc06c805f06be01a402980ef014d002603282d10072242c4128f7f01d200a42bc82b70e9d001e03282d10072242c41490210a5601242ce8195001201d40a88007059901f6024806505a203a401c807100a301f4485852b0ce220a485b90210906104201cc06505a2014407985230071014605b8051017601dc07480e500c2061473440bb8b9a02fc28840518a3200e603282d100923cfc415884f1062411c4128f7f01d200a401c805107fa1d342b5806b0e360274034406b85ea0ff43a685010e4241f437286e30e0e18dc3508fd080cb1e740744049806e0192015c0b7010a1452003c0e9000e00442d2802f01ca01847c8854d004606649f285f9030a08d4330804880232a34014806a800f03a4003803700ca008c01480e105a20adc07580610ea6007c406887f208e0044061802a8023001c008802b8a0201c2008c1f7129e086405d835900220c7c01540eb900a0e3c0ba88790f9620fc1b780710426030c4a740e181ca018401b80651e8220c48238555000e140403880c303ee253c02f800d016a004205dc0c301c100ae05a80bb0055028e01280d7014503a60018214817b02f401540e5806e27ec032404d80ee01347c840e380ee02dc01840d983ee0bf403b804d0e31021e05b8510808b021c0224085810a0112041c083008901fe03f804481af03b402240d58a7a0112069c531008903460908044819f04b402240cd826e0112065c12b0089032608f8044818f04c402240c582660112061c2ff008903060828044817f042402240bd8202011205dc0e3008902d607480448163118c05d40af804a0552040c09b010102b6317862280f301e415540ab804a0472053c02504a9028e04d86148143009430f409f804a4fda04ec02504a5026e01286bc812f11bc229409388de1162018c4a30061024624d8030811f1234018408d891e00c2045c4470061021e29d8030810b14d40184083812e00c203fc08d006101ee232803080ef16b40184073854600a453f406d843600a44f0406983fe00a4544406583fa00a44f14061834a080202ec257005227aa02bc2a90052230a028c2090052232a011c02303b100f61568029118d00e61088029119d00d601289d8800b052c1ab4003805e01140148199004a0504001806d00a2001408489ab20c20a6c168856727ca00f44838031214600d443d884f0a1e01c401c80aa807b01b4002800300a20424830810705a200a49ce887b109e066401289ab053606142b3870f017a00c401a850f00e200e40fb80cf0cb21b3201cc7d705fd000e022806d000a07240c2802f00520abc27a8027003e0094368803d05a2418420681af20820b6c3958101020a044c08f812104ba060402e832b065209f416188b5013a00e40018ecf1bb2203c15d403d805e00a40028025039200f4157857308064e742b3829b10ee289c0768f65045e2d9c12a404d8d0200c2013c02f0e66066200cc753003d001602281d10009002e0fb821c800b01b40268029100a21e43e5800505624cbc01b803c800b0134014880510f6213c43c87cb10ee21a47b284050e12015c00c8027000a01840d380050052009c018806d0ace002c169850d0b2d002e384802902c232541ac8175061a0dc4109804505fe) (q (ReplayFast.packedGroup 5 0x7400580191062411c0c2930f0006002402c800100a247b4038800f0022006c027400f806e003400280c303ee00d432c80af0091000e00e800d0006002c00c8831208e006c027800f0022052449d807100720112007c00b003a00644138f650b3a00ac011810b0cde1f047c88077008200c401040038052002c01180bf0192034436880031d9d002e00580150052004c01680c901a2003c763400b801601c401c8725003a009c17980428017003400e80c30016004400f80130129002e002800d03ee030c165802d0cb2004c057800b0076033c7674045803a008c179802700a9000e014800301fa0112016c5190012014a005c00d0186002a00ec037005e0074016805900960172016c037005e007448588250ffe00b402e80bf1efe428c402802900d901660428008802f016400b4007802e01ac003405180a2005a02ac2df002d013e6188016809b27ec00b404b802e0c0400340478b56005a022c6a3000d010e86280168083164c003403f90b2005a018c597000d00b657f80068057177c00340278732005a011c529000d007e1ca8016801f0ff400b4009800e0024293800f003605b2004c027017e021c2e680b7001e007c0118249008e020c21b807705ba1c540044023817e021c25985cd016e003405a804f01c601dc38a8463114d003e064800d018600ac00380cb018e0034061807109ea149c338800f0d26357c6728d7d00b601940598812801f009c003800d018601c43388527003e3cc42898515004601042c6857f0c96003a015c027003e02dc03b80090d2600aa011c5851975006e17a801680331c040034017802e00dc00d4017800e00bc01885290b3a464c41287ff1efe005c00c90a300510066003802f006214a42ef90750111005e00380fd017e06c401640078046001c01b8042800f001c00c80450b3a27ec02c8055073201340384007803201142ce804b003e00fc8f088251efe428c4fd8059002e01541ca80068033012c00c405985ea0ff4052404b804600bc01b80452762010a01fc5270a560112012c05505fa012a006c025007e007a004c00d00110156006807280a7003402c404f801a3462022c00d0591010e006822080470034011403f801a027c04c4007802203c4003403b8746037a01cc3a300c100ce1bf80068053418400340178e56001a00ac40d000d003e3308556801b003400a8025001d005600680d50331004e17a8030801f000402f400d805e00540cc4001801e0004066808f011a0032007c001019e033410e801300a608f410e86510072003a009c6510065003e5ca804f05c9000601780010332003c02140018002010c002c02f0331) (ReplayFast.packedGroup 2 0x178003001a0074002800900e200b400080190b3a2094414883110563dfc8109047109e002c0fb893b029200fc01e80572146001c0198024801700742ce8001008e005a004c01d004e000c00e859d002d000e00e8001009a0b12000c00d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30681 : (runProg 6 (evenMask 217) (s30681,get4 s30681 0) p30681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h23 h30 h56 h63 h64 h78 h79 h80 h87 h92 h122 h124 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30681 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z4955,Z926,Z926⟩,⟨(R u63 Z1585 63),(R Z6314 u30 30),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7420 u55 55),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R Z163 u8 8),(R Z3976 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1090 u87 87),(R Z5132 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1859,(R Z6642 u55 55),Z1859,Z1859⟩,⟨(R u124 Z2674 124),(R (R Z7588 u30 30) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4484,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1248 u87 87),Z5466,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R (R Z2022 u47 47) u55 55),Z6934,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R Z2972 u60 60),(R Z7744 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4797 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1409 u92 92),Z5772,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2229 107),Z7190,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z984 u87 87),Z5006,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1653,(R Z6390 u55 55),Z1653,Z1653⟩,⟨(R u113 Z2510 113),Z7440,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z186,(R Z4032 u8 8),Z186,Z186⟩,⟨Z1122,(R Z5158 u78 78),Z1122,Z1122⟩,⟨Z1887,(R Z6762 u122 122),Z1887,Z1887⟩,⟨(R u56 Z2737 56),(R Z7627 u55 55),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u80 Z388 80),Z4548,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1284,Z5608,Z1284,Z1284⟩,⟨(R u56 Z2055 56),Z6963,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7784 u30 30) u55 55),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4839 u8 8),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1439 u60 60),Z5982,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2269 107),Z7227,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,(R Z5075 u78 78),Z1001,Z1001⟩,⟨Z1754,Z6466,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z7463,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4140 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1139,Z5316,Z1139,Z1139⟩,⟨Z1962,Z6824,Z1962,Z1962⟩,⟨(R Z2782 u120 120),(R Z7656 u30 30),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4733 u8 8) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,Z5664,Z1315,Z1315⟩,⟨(R Z2096 u120 120),(R Z6990 u122 122),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u80 (R u79 Z752 79) 80),(R Z4863 u8 8),(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1507,Z6058,Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R Z7253 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,(R Z5095 u78 78),Z1028,Z1028⟩,⟨(R u107 Z1815 107),(R Z6550 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z7523 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4182 u78 78),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u23 Z1160 23),Z5391,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1986,(R Z6866 u55 55),Z1986,Z1986⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),(R Z7693 u92 92),(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨Z501,(R (R Z4757 u8 8) u78 78),Z501,Z501⟩,⟨Z1360,Z5715,Z1360,Z1360⟩,⟨(R Z2202 u122 122),Z7023,(R Z2202 u122 122),(R Z2202 u122 122)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4909 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1558,Z6174,Z1558,Z1558⟩,⟨(R u45 Z2332 45),(R Z7287 u55 55),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,Z4961,Z930,Z930⟩,⟨(R u79 Z1601 79),Z6334,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7425 u30 30),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4001 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1095,(R Z5140 u78 78),Z1095,Z1095⟩,⟨Z1869,(R Z6690 u55 55),Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R (R Z7595 u92 92) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4492,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5475,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2034,Z6938,Z2034,Z2034⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7752 u92 92) u122 122),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z565,(R Z4803 u8 8),Z565,Z565⟩,⟨Z1415,Z5789,Z1415,Z1415⟩,⟨(R u107 Z2234 107),Z7196,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5013,Z989,Z989⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z6410 u92 92),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2514 113),(R Z7445 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z190,(R Z4050 u78 78),Z190,Z190⟩,⟨Z1126,(R Z5165 u78 78),Z1126,Z1126⟩,⟨(R u45 Z1892 45),Z6786,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2749 56),Z7639,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z392,Z4564,Z392,Z392⟩,⟨Z1292,Z5612,Z1292,Z1292⟩,⟨(R u56 Z2063 56),(R Z6968 u55 55),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u109 Z3139 109),(R (R Z7792 u30 30) u122 122),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4844 u8 8),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1488 u30 30),Z6002,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2273 107),Z7234,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R Z5079 u78 78),Z1005,Z1005⟩,⟨Z1770,(R Z6494 u92 92),Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R Z7477 u122 122),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4144 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,Z5325,Z1143,Z1143⟩,⟨Z1970,(R (R Z6839 u30 30) u92 92),Z1970,Z1970⟩,⟨(R Z2786 u120 120),(R Z7664 u55 55),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z459,(R Z4739 u8 8),Z459,Z459⟩,⟨Z1322,Z5670,Z1322,Z1322⟩,⟨Z2102,(R Z6996 u92 92),Z2102,Z2102⟩,(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u80 (R u79 Z808 79) 80),(R Z4874 u8 8),(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,⟨Z1514,Z6078,Z1514,Z1514⟩,⟨(R u109 Z2316 109),(R Z7258 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u92 92),(R Z5115 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1828 107),(R Z6570 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R (R Z7529 u92 92) u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z4330,Z285,Z285⟩,⟨(R (R u23 Z1173 23) u55 55),Z5437,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z1990,(R Z6871 u55 55),Z1990,Z1990⟩,⟨Z2893,Z7708,Z2893,Z2893⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4761 u8 8) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1365,Z5745,Z1365,Z1365⟩,⟨(R Z2206 u122 122),(R Z7073 u30 30),(R Z2206 u122 122),(R Z2206 u122 122)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1568 u78 78),Z6190,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2336 45),(R Z7401 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z4986,Z934,Z934⟩,⟨Z1625,Z6354,Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z7430,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z176,(R Z4008 u8 8),Z176,Z176⟩,⟨Z1101,(R Z5146 u78 78),Z1101,Z1101⟩,⟨Z1877,(R Z6722 u30 30),Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R Z7600 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,Z4514,Z380,Z380⟩,⟨Z1257,Z5501,Z1257,Z1257⟩,⟨(R Z2044 u111 111),(R Z6943 u55 55),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u107 Z3041 107),(R (R Z7761 u92 92) u122 122),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4826 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1421,Z5823,Z1421,Z1421⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7205 u92 92),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,Z5021,Z993,Z993⟩,⟨(R u128 (R u80 Z1671 80) 128),Z6426,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2518 113),(R (R Z7450 u55 55) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z4080,Z194,Z194⟩,⟨Z1130,(R Z5172 u78 78),Z1130,Z1130⟩,⟨(R u109 Z1930 109),Z6800,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2768,(R Z7647 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z396 80),Z4604,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1302,Z5638,Z1302,Z1302⟩,⟨Z2079,(R Z6973 u30 30),Z2079,Z2079⟩,⟨(R Z3153 u127 127),(R Z7834 u55 55),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4851 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1494,(R Z6018 u55 55),Z1494,Z1494⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7239 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,(R Z5083 u78 78),Z1009,Z1009⟩,⟨Z1775,Z6510,Z1775,Z1775⟩,⟨(R u113 Z2554 113),(R Z7492 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,(R Z4148 u78 78),Z247,Z247⟩,⟨Z1147,Z5355,Z1147,Z1147⟩,⟨Z1976,(R (R Z6846 u92 92) u122 122),Z1976,Z1976⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7679 u55 55),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z475,(R Z4743 u8 8),Z475,Z475⟩,⟨Z1338,Z5693,Z1338,Z1338⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7002 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩,⟨⟨(R u80 (R u79 Z812 79) 80),(R Z4884 u8 8),(R u80 (R u79 Z812 79) 80),(R u80 (R u79 Z812 79) 80)⟩,⟨Z1518,Z6114,Z1518,Z1518⟩,⟨(R u109 Z2324 109),(R (R Z7263 u30 30) u122 122),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,(R Z5119 u78 78),Z1042,Z1042⟩,⟨Z1841,(R Z6586 u30 30),Z1841,Z1841⟩,⟨(R u56 Z2647 56),(R Z7569 u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z294 u78 78),Z4426,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1206 23),Z5448,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1994,Z6904,Z1994,Z1994⟩,⟨Z2953,(R Z7728 u122 122),Z2953,Z2953⟩⟩,⟨⟨(R u43 Z516 43),(R Z4784 u8 8),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1386,Z5756,Z1386,Z1386⟩,⟨(R u43 Z2214 43),(R Z7098 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3351⟩,⟨⟨Z906,(R Z4919 u78 78),Z906,Z906⟩,⟨Z1572,Z6214,Z1572,Z1572⟩,⟨(R u109 Z2356 109),(R Z7409 u122 122),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z4994,Z970,Z970⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6370,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),Z7436,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,(R Z4017 u8 8),Z181,Z181⟩,⟨Z1108,(R Z5151 u78 78),Z1108,Z1108⟩,⟨Z1882,Z6742,Z1882,Z1882⟩,⟨(R u113 Z2726 113),(R Z7609 u55 55),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z384 80),Z4524,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1278,Z5592,Z1278,Z1278⟩,⟨Z2049,Z6959,Z2049,Z2049⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z7777 u30 30),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4832 u8 8),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1430,Z5958,Z1430,Z1430⟩,⟨(R u43 Z2246 43),(R Z7217 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,Z5042,Z997,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6442 u122 122),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7456 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4100,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1134,(R Z5181 u78 78),Z1134,Z1134⟩,⟨Z1947,Z6812,Z1947,Z1947⟩,⟨Z2778,(R Z7652 u30 30),Z2778,Z2778⟩⟩,⟨⟨Z402,Z4656,Z402,Z402⟩,⟨Z1307,Z5657,Z1307,Z1307⟩,⟨Z2086,(R Z6980 u122 122),Z2086,Z2086⟩,(R u128 Z3186 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4859 u8 8),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1500,Z6042,Z1500,Z1500⟩,⟨(R u45 Z2306 45),(R (R Z7248 u30 30) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3528⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨Z1021,(R Z5091 u78 78),Z1021,Z1021⟩,⟨Z1781,(R Z6526 u122 122),Z1781,Z1781⟩,⟨Z2575,Z7507,Z2575,Z2575⟩⟩,⟨⟨(R Z269 u8 8),(R Z4166 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u23 Z1153 23),Z5376,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1982,(R Z6852 u30 30),Z1982,Z1982⟩,⟨(R u56 Z2853 56),(R (R Z7688 u30 30) u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z488,(R (R Z4752 u8 8) u78 78),Z488,Z488⟩,⟨(R (R Z1355 u92 92) u122 122),Z5709,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨Z2175,(R (R Z7006 u30 30) u55 55),Z2175,Z2175⟩,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨(R u80 (R Z829 u78 78) 80),(R Z4896 u8 8),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1550,(R Z6134 u30 30),Z1550,Z1550⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7280 u55 55),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3613⟩⟩,⟨⟨⟨Z151,Z3883,Z151,Z151⟩,⟨Z1067,(R Z5125 u78 78),Z1067,Z1067⟩,⟨Z1852,(R Z6618 u55 55),Z1852,Z1852⟩,⟨Z2664,(R Z7576 u122 122),Z2664,Z2664⟩⟩,⟨⟨(R Z298 u78 78),Z4472,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 Z1216 56),Z5459,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R Z2017 u47 47) u55 55),(R Z6908 u30 30),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R Z2968 u60 60),(R (R Z7737 u30 30) u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R Z4789 u8 8),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1403,Z5763,Z1403,Z1403⟩,⟨(R u43 Z2224 43),(R (R Z7134 u55 55) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3359⟩,⟨⟨Z921,Z4942,Z921,Z921⟩,⟨(R u23 Z1577 23),Z6298,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2361 109),(R Z7414 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z927,Z4956,Z927,Z927⟩,⟨(R u63 (R u23 Z1587 23) 63),Z6318,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7421 u122 122),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3980 u8 8) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1091 u87 87),(R Z5133 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1862,Z6658,Z1862,Z1862⟩,⟨(R Z2677 u120 120),(R Z7590 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z330,Z4488,Z330,Z330⟩,⟨(R (R Z1249 u87 87) u120 120),Z5467,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2023,Z6935,Z2023,Z2023⟩,⟨Z2999,(R (R Z7745 u55 55) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z4800 u8 8),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1410 u92 92),Z5774,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2230 107),Z7191,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z985 u87 87),Z5007,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u80 Z1654 80),(R Z6394 u122 122),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2511 113),(R Z7441 u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z187,(R Z4041 u8 8),Z187,Z187⟩,⟨Z1123,(R Z5159 u78 78),Z1123,Z1123⟩,⟨Z1888,Z6782,Z1888,Z1888⟩,⟨(R u56 Z2745 56),(R Z7628 u122 122),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z389,Z4556,Z389,Z389⟩,⟨Z1286,Z5609,Z1286,Z1286⟩,⟨(R u56 Z2057 56),Z6964,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7787 u30 30),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨Z618,(R Z4840 u8 8),Z618,Z618⟩,⟨Z1466,Z5986,Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z7228 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,(R Z5076 u78 78),Z1002,Z1002⟩,⟨Z1755,Z6478,Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z7465 u55 55),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4141 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z5317,Z1140,Z1140⟩,⟨Z1964,(R Z6826 u55 55),Z1964,Z1964⟩,⟨(R Z2783 u120 120),(R (R Z7657 u30 30) u55 55),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4735 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5665,Z1316,Z1316⟩,⟨(R Z2099 u120 120),(R (R Z6992 u30 30) u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u80 (R u79 Z753 79) 80),(R Z4866 u8 8),(R u80 (R u79 Z753 79) 80),(R u80 (R u79 Z753 79) 80)⟩,⟨Z1509,(R Z6062 u92 92),Z1509,Z1509⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7254 u55 55) u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R Z5096 u78 78),Z1031,Z1031⟩,⟨(R u107 Z1818 107),(R Z6554 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7525 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,(R Z4184 u78 78),Z276,Z276⟩,⟨(R u23 Z1162 23),Z5432,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1987,(R Z6867 u122 122),Z1987,Z1987⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R Z7695 u92 92) u122 122),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨Z505,(R (R Z4758 u8 8) u78 78),Z505,Z505⟩,⟨Z1361,Z5726,Z1361,Z1361⟩,⟨Z2203,(R Z7031 u55 55),Z2203,Z2203⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1563,Z6178,Z1563,Z1563⟩,⟨(R u45 Z2333 45),(R Z7288 u122 122),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z931,Z4964,Z931,Z931⟩,⟨(R u79 Z1604 79),(R Z6338 u55 55),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7426,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z173,(R Z4004 u8 8),Z173,Z173⟩,⟨Z1096,(R Z5141 u78 78),Z1096,Z1096⟩,⟨Z1873,(R Z6694 u122 122),Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R Z7597 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4496,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1253 u120 120),Z5482,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2035,Z6939,Z2035,Z2035⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7755 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z573,(R Z4807 u8 8),Z573,Z573⟩,⟨Z1416,Z5791,Z1416,Z1416⟩,⟨(R u107 Z2238 107),Z7198,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,Z5014,Z990,Z990⟩,⟨(R u80 Z1665 80),(R Z6414 u30 30),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2515 113),(R Z7447 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z191,(R Z4052 u78 78),Z191,Z191⟩,⟨Z1127,(R Z5166 u78 78),Z1127,Z1127⟩,⟨(R u109 Z1918 109),Z6787,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2750 56),(R Z7641 u122 122),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u80 Z393 80),Z4568,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1293,Z5615,Z1293,Z1293⟩,⟨(R u56 Z2066 56),(R Z6969 u122 122),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u109 Z3141 109),(R Z7805 u55 55),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z4847 u8 8),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R Z1489 u30 30),Z6006,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7235 u55 55),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,(R Z5080 u78 78),Z1006,Z1006⟩,⟨Z1771,(R Z6498 u30 30),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z7483 u55 55),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4145 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1144,Z5346,Z1144,Z1144⟩,⟨Z1972,(R Z6842 u92 92),Z1972,Z1972⟩,⟨(R (R Z2834 u120 120) u127 127),Z7669,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z460,(R Z4740 u8 8),Z460,Z460⟩,⟨Z1323,Z5672,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6997 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨(R u80 (R u79 Z809 79) 80),(R Z4876 u8 8),(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,⟨Z1515,Z6086,Z1515,Z1515⟩,⟨(R u109 Z2317 109),(R Z7260 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1039 u92 92),(R Z5116 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1830 107),(R Z6574 u30 30),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),(R Z7535 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z4331,Z286,Z286⟩,⟨Z1201,Z5438,Z1201,Z1201⟩,⟨Z1991,(R Z6872 u122 122),Z1991,Z1991⟩,⟨(R u49 Z2902 49),(R Z7716 u122 122),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z509,(R (R Z4762 u8 8) u78 78),Z509,Z509⟩,⟨Z1371,Z5753,Z1371,Z1371⟩,⟨(R u43 Z2210 43),(R Z7086 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3326⟩,⟨⟨Z883,(R Z4914 u78 78),Z883,Z883⟩,⟨(R Z1569 u78 78),(R Z6194 u92 92),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2337 45),(R Z7402 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4989,Z936,Z936⟩,⟨Z1630,Z6358,Z1630,Z1630⟩,⟨(R u49 Z2500 49),(R Z7432 u122 122),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z177,(R Z4009 u8 8),Z177,Z177⟩,⟨Z1102,(R Z5148 u78 78),Z1102,Z1102⟩,⟨Z1878,Z6724,Z1878,Z1878⟩,⟨(R u113 Z2719 113),(R Z7601 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z381 80),Z4515,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1258,Z5587,Z1258,Z1258⟩,⟨(R Z2046 u111 111),(R Z6944 u122 122),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u107 Z3045 107),(R (R Z7764 u92 92) u122 122),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4827 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,Z5826,Z1424,Z1424⟩,⟨Z2242,(R Z7206 u30 30),Z2242,Z2242⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,Z5023,Z994,Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6430,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7451 u92 92) u122 122),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4082,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1131,(R Z5173 u78 78),Z1131,Z1131⟩,⟨(R u109 Z1931 109),Z6801,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2769,(R Z7648 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z397 80),Z4632,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1304,Z5641,Z1304,Z1304⟩,⟨Z2080,Z6974,Z2080,Z2080⟩,⟨Z3158,(R Z7837 u55 55),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z664 109),(R Z4853 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1497,(R Z6022 u122 122),Z1497,Z1497⟩,⟨(R u45 Z2299 45),Z7241,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1016,(R Z5086 u78 78),Z1016,Z1016⟩,⟨Z1778,Z6514,Z1778,Z1778⟩,⟨(R u113 Z2555 113),(R Z7502 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z264,(R Z4150 u78 78),Z264,Z264⟩,⟨(R u23 Z1149 23),Z5357,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1979,(R Z6849 u30 30),Z1979,Z1979⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7682 u55 55),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z478,(R Z4745 u8 8),Z478,Z478⟩,⟨Z1339,Z5696,Z1339,Z1339⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7003 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4887 u8 8),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1546,Z6118,Z1546,Z1546⟩,⟨(R u109 Z2325 109),(R Z7269 u55 55),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3585⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R u23 Z1044 23),(R Z5120 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1847,(R (R Z6590 u30 30) u55 55),Z1847,Z1847⟩,⟨(R Z2652 u60 60),Z7570,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z295 u78 78),Z4430,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5449,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1995,Z6905,Z1995,Z1995⟩,⟨Z2956,(R (R Z7730 u55 55) u122 122),Z2956,Z2956⟩⟩,⟨⟨(R u43 Z521 43),(R Z4786 u8 8),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1397,Z5759,Z1397,Z1397⟩,⟨(R u43 Z2216 43),(R Z7109 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3352⟩,⟨⟨Z907,Z4937,Z907,Z907⟩,⟨Z1573,Z6218,Z1573,Z1573⟩,⟨(R u109 Z2357 109),Z7411,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z4996,Z971,Z971⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6374,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),Z7437,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,(R Z4019 u8 8),Z182,Z182⟩,⟨Z1111,(R Z5152 u78 78),Z1111,Z1111⟩,⟨Z1884,(R Z6754 u92 92),Z1884,Z1884⟩,⟨Z2731,Z7614,Z2731,Z2731⟩⟩,⟨⟨Z385,Z4528,Z385,Z385⟩,⟨Z1279,Z5593,Z1279,Z1279⟩,⟨Z2051,Z6960,Z2051,Z2051⟩,⟨Z3105,(R Z7778 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z593,(R Z4833 u8 8),Z593,Z593⟩,⟨Z1434,Z5962,Z1434,Z1434⟩,⟨(R u43 Z2247 43),(R Z7218 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,Z5045,Z998,Z998⟩,⟨Z1731,Z6450,Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z7457 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4104,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1135,(R Z5185 u78 78),Z1135,Z1135⟩,⟨Z1955,(R Z6819 u92 92),Z1955,Z1955⟩,⟨Z2779,(R Z7653 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z414 1),Z4668,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1309,Z5658,Z1309,Z1309⟩,⟨Z2088,(R Z6982 u92 92),Z2088,Z2088⟩,(R u128 Z3188 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4860 u8 8),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1501,Z6046,Z1501,Z1501⟩,⟨(R u45 Z2307 45),(R Z7249 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1022,(R Z5092 u78 78),Z1022,Z1022⟩,⟨Z1782,(R (R Z6534 u30 30) u92 92),Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z7509 u55 55),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4168 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u23 Z1154 23),Z5377,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1983,(R (R Z6853 u30 30) u55 55),Z1983,Z1983⟩,⟨(R u56 Z2856 56),(R Z7689 u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z489,(R (R Z4753 u8 8) u78 78),Z489,Z489⟩,⟨(R (R Z1356 u92 92) u122 122),Z5710,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨Z2177,(R (R Z7007 u30 30) u122 122),Z2177,Z2177⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1552,Z6138,Z1552,Z1552⟩,⟨Z2329,(R Z7281 u122 122),Z2329,Z2329⟩,Z3614⟩⟩,⟨⟨⟨Z155,Z3884,Z155,Z155⟩,⟨Z1076,(R Z5127 u78 78),Z1076,Z1076⟩,⟨Z1853,(R Z6622 u122 122),Z1853,Z1853⟩,⟨(R u124 Z2668 124),(R Z7578 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z299 u78 78),Z4473,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 Z1219 56),Z5462,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2018 u47 47),Z6913,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2969 u60 60),(R (R (R Z7739 u30 30) u92 92) u122 122),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4791 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1404,Z5766,Z1404,Z1404⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7141 u30 30),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3372⟩,⟨⟨Z922,Z4946,Z922,Z922⟩,⟨(R u63 Z1579 63),Z6302,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2363 109),Z7415,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,Z4958,Z928,Z928⟩,⟨(R u63 (R u23 Z1590 23) 63),Z6326,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7423,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z165,(R Z3998 u8 8),Z165,Z165⟩,⟨Z1093,(R Z5136 u78 78),Z1093,Z1093⟩,⟨Z1863,(R Z6662 u55 55),Z1863,Z1863⟩,⟨Z2681,(R Z7592 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u79 Z331 79),Z4489,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5468,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2028,(R Z6936 u92 92),Z2028,Z2028⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7746 u92 92) u122 122),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z4801 u8 8),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R Z1411 u92 92),Z5777,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2232 107),(R Z7192 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,Z5010,Z986,Z986⟩,⟨(R u128 Z1655 128),Z6402,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2512 113),(R Z7442 u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z188,(R Z4042 u8 8),Z188,Z188⟩,⟨Z1124,(R Z5160 u78 78),Z1124,Z1124⟩,⟨Z1889,(R Z6783 u92 92),Z1889,Z1889⟩,⟨(R u56 Z2746 56),(R Z7633 u92 92),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u80 Z390 80),Z4560,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1287,Z5610,Z1287,Z1287⟩,⟨Z2060,Z6965,Z2060,Z2060⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7788 u30 30) u55 55),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4841 u8 8),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1477,(R Z5990 u92 92),Z1477,Z1477⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7229 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,(R Z5077 u78 78),Z1003,Z1003⟩,⟨Z1756,(R Z6482 u55 55),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z7466 u122 122),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4142 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1141,Z5321,Z1141,Z1141⟩,⟨Z1965,Z6833,Z1965,Z1965⟩,⟨(R Z2784 u120 120),(R (R Z7658 u30 30) u122 122),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4736 u8 8),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,Z5666,Z1317,Z1317⟩,⟨(R Z2100 u120 120),(R Z6993 u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3204⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4868 u8 8),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1510,(R Z6066 u30 30),Z1510,Z1510⟩,⟨(R u109 Z2314 109),(R (R Z7255 u92 92) u122 122),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,(R Z5097 u78 78),Z1034,Z1034⟩,⟨(R u107 Z1819 107),(R (R Z6558 u55 55) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),(R Z7526 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z277,Z4266,Z277,Z277⟩,⟨(R u23 Z1165 23),Z5433,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1988,Z6869,Z1988,Z1988⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),(R Z7701 u30 30),(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4759 u8 8) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,Z5738,Z1362,Z1362⟩,⟨(R Z2204 u122 122),(R Z7032 u122 122),(R Z2204 u122 122),(R Z2204 u122 122)⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1566 u78 78),Z6182,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2334 45),Z7399,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z4981,Z932,Z932⟩,⟨(R u79 Z1610 79),(R Z6342 u122 122),(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2490 49),Z7428,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z174,(R Z4005 u8 8),Z174,Z174⟩,⟨Z1098,(R Z5142 u78 78),Z1098,Z1098⟩,⟨Z1875,(R (R Z6702 u55 55) u122 122),Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R Z7598 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4508,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1254,Z5483,Z1254,Z1254⟩,⟨Z2041,Z6940,Z2041,Z2041⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7757 u92 92) u122 122),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z579,(R Z4808 u8 8),Z579,Z579⟩,⟨Z1418,Z5797,Z1418,Z1418⟩,⟨(R u107 Z2239 107),(R Z7200 u122 122),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3420⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z991,Z5015,Z991,Z991⟩,⟨(R u128 Z1666 128),Z6418,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2516 113),(R Z7448 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z192,Z4059,Z192,Z192⟩,⟨Z1128,(R Z5167 u78 78),Z1128,Z1128⟩,⟨(R u109 Z1924 109),Z6794,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2754,(R (R Z7643 u30 30) u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u80 Z394 80),Z4570,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1296,Z5626,Z1296,Z1296⟩,⟨Z2076,Z6971,Z2076,Z2076⟩,⟨(R u109 Z3150 109),(R Z7810 u122 122),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4849 u8 8),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R Z1490 u30 30),Z6010,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7236 u122 122),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1007,(R Z5081 u78 78),Z1007,Z1007⟩,⟨Z1772,Z6502,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R Z7484 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4146 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1145,Z5352,Z1145,Z1145⟩,⟨Z1973,(R Z6843 u92 92),Z1973,Z1973⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7670 u55 55),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z471,(R Z4741 u8 8),Z471,Z471⟩,⟨Z1327,Z5681,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6999 u92 92) u122 122),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u80 (R u79 Z810 79) 80),(R Z4878 u8 8),(R u80 (R u79 Z810 79) 80),(R u80 (R u79 Z810 79) 80)⟩,⟨Z1516,(R Z6094 u122 122),Z1516,Z1516⟩,⟨(R u109 Z2322 109),(R Z7261 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u92 92),(R Z5117 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1833,(R Z6578 u30 30),Z1833,Z1833⟩,⟨Z2626,Z7567,Z2626,Z2626⟩⟩,⟨⟨Z289,Z4332,Z289,Z289⟩,⟨(R u23 Z1203 23),Z5441,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1992,(R Z6892 u30 30),Z1992,Z1992⟩,⟨(R u113 Z2937 113),(R Z7721 u122 122),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4763 u8 8) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1383,Z5754,Z1383,Z1383⟩,⟨(R u43 Z2212 43),(R Z7092 u55 55),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3328⟩,⟨⟨Z904,(R Z4915 u78 78),Z904,Z904⟩,⟨(R Z1570 u78 78),(R Z6198 u30 30),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2338 45),Z7405,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z941 23),Z4992,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6362 u92 92),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2502 49),(R Z7434 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z179,(R Z4010 u8 8),Z179,Z179⟩,⟨Z1105,(R Z5149 u78 78),Z1105,Z1105⟩,⟨Z1879,Z6725,Z1879,Z1879⟩,⟨(R u113 Z2720 113),(R (R Z7602 u30 30) u55 55),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z382,Z4516,Z382,Z382⟩,⟨Z1275,Z5588,Z1275,Z1275⟩,⟨(R Z2047 u111 111),(R Z6949 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7772 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4828 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,Z5830,Z1425,Z1425⟩,⟨(R u43 Z2243 43),Z7215,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,Z5030,Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6434,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z7454 u30 30),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z199 1),Z4084,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1132,(R Z5176 u78 78),Z1132,Z1132⟩,⟨Z1939,(R Z6808 u92 92),Z1939,Z1939⟩,⟨Z2770,(R (R Z7649 u55 55) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z398,Z4644,Z398,Z398⟩,⟨Z1305,Z5645,Z1305,Z1305⟩,⟨Z2082,Z6975,Z2082,Z2082⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7843 u55 55),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4854 u8 8),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1498,Z6030,Z1498,Z1498⟩,⟨(R u45 Z2300 45),Z7244,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3842,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,(R Z5089 u78 78),Z1018,Z1018⟩,⟨Z1779,Z6518,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R Z7503 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,(R Z4152 u78 78),Z267,Z267⟩,⟨(R u23 Z1150 23),Z5363,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1980,(R Z6850 u30 30),Z1980,Z1980⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7683 u122 122),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z483,(R Z4746 u8 8),Z483,Z483⟩,⟨Z1341,Z5700,Z1341,Z1341⟩,⟨Z2155,(R Z7004 u30 30),Z2155,Z2155⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u80 Z820 80),(R Z4889 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1547,Z6126,Z1547,Z1547⟩,⟨(R u109 Z2326 109),(R Z7275 u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u23 Z1045 23),(R Z5121 u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1849,(R (R Z6594 u30 30) u122 122),Z1849,Z1849⟩,⟨(R u124 Z2662 124),Z7571,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z296,Z4444,Z296,Z296⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5452,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1996,Z6906,Z1996,Z1996⟩,⟨Z2964,(R (R Z7733 u30 30) u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u43 Z522 43),(R Z4787 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1398,Z5761,Z1398,Z1398⟩,⟨(R u43 Z2222 43),(R Z7125 u55 55),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3353⟩,⟨⟨Z908,Z4939,Z908,Z908⟩,⟨(R u23 Z1574 23),(R Z6222 u55 55),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2358 109),Z7412,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,Z4997,Z972,Z972⟩,⟨(R (R Z1650 u16 16) u64 64),Z6378,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z7438,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z184,(R Z4020 u8 8),Z184,Z184⟩,⟨Z1114,(R Z5155 u78 78),Z1114,Z1114⟩,⟨Z1885,(R Z6755 u30 30),Z1885,Z1885⟩,⟨Z2734,Z7619,Z2734,Z2734⟩⟩,⟨⟨Z386,Z4532,Z386,Z386⟩,⟨Z1281,Z5598,Z1281,Z1281⟩,⟨(R u56 Z2052 56),(R Z6961 u92 92),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7782 u30 30),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4836 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1435 u60 60),Z5974,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2249 43),Z7223,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5049,Z999,Z999⟩,⟨Z1742,(R Z6454 u92 92),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R (R Z7458 u30 30) u55 55),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4116,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1136,Z5314,Z1136,Z1136⟩,⟨Z1956,(R Z6820 u30 30),Z1956,Z1956⟩,⟨Z2780,(R Z7654 u30 30),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z434 65),Z4676,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,Z5661,Z1310,Z1310⟩,⟨Z2090,(R Z6983 u30 30),Z2090,Z2090⟩,Z3193⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4861 u8 8),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1503,Z6050,Z1503,Z1503⟩,⟨(R u45 Z2309 45),(R Z7250 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z5093 u78 78),Z1025,Z1025⟩,⟨Z1784,(R Z6542 u92 92),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7512 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4170 u78 78),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u23 Z1156 23),Z5380,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1984,Z6857,Z1984,Z1984⟩,⟨(R u56 Z2859 56),(R Z7690 u92 92),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z495,(R (R Z4755 u8 8) u78 78),Z495,Z495⟩,⟨(R (R Z1357 u92 92) u122 122),Z5711,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨Z2178,Z7012,Z2178,Z2178⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1554,(R Z6158 u55 55),Z1554,Z1554⟩,⟨(R u45 Z2330 45),(R Z7284 u55 55),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3615⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨Z1077,(R Z5128 u78 78),Z1077,Z1077⟩,⟨Z1856,Z6630,Z1856,Z1856⟩,⟨(R u124 Z2669 124),Z7584,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z300,Z4475,Z300,Z300⟩,⟨Z1238,Z5464,Z1238,Z1238⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z6915 u122 122),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R Z2970 u60 60),(R Z7742 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4793 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1407 u92 92),Z5768,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2226 107),Z7158,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3373⟩,⟨⟨Z923,Z4953,Z923,Z923⟩,⟨(R u63 (R u23 Z1581 23) 63),Z6306,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨Z2435,Z7417,Z2435,Z2435⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z929,Z4960,Z929,Z929⟩,⟨Z1599,Z6330,Z1599,Z1599⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7424 u92 92),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4000 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1094 u87 87),(R Z5138 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1866,(R Z6678 u55 55),Z1866,Z1866⟩,⟨(R u49 Z2688 49),(R Z7593 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z333,Z4491,Z333,Z333⟩,⟨(R (R Z1251 u87 87) u120 120),Z5471,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2032,(R Z6937 u30 30),Z2032,Z2032⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7750 u92 92),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4802 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1414,Z5781,Z1414,Z1414⟩,⟨(R u107 Z2233 107),(R Z7193 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z988 u87 87),Z5012,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u80 Z1659 80),Z6406,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2513 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,(R Z4044 u8 8),Z189,Z189⟩,⟨Z1125,(R Z5163 u78 78),Z1125,Z1125⟩,⟨Z1890,(R Z6784 u30 30),Z1890,Z1890⟩,⟨(R u56 Z2748 56),(R Z7634 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z391,Z4562,Z391,Z391⟩,⟨Z1290,Z5611,Z1290,Z1290⟩,⟨(R u56 Z2061 56),Z6967,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u109 Z3137 109),(R (R Z7791 u30 30) u55 55),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4843 u8 8),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1487 u30 30),(R Z5994 u30 30),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2272 107),Z7230,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R Z5078 u78 78),Z1004,Z1004⟩,⟨Z1768,(R Z6486 u122 122),Z1768,Z1768⟩,⟨(R u49 Z2531 49),Z7475,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4143 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,Z5322,Z1142,Z1142⟩,⟨Z1967,(R Z6837 u122 122),Z1967,Z1967⟩,⟨Z2785,Z7661,Z2785,Z2785⟩⟩,⟨⟨Z455,(R Z4738 u8 8),Z455,Z455⟩,⟨Z1321,Z5667,Z1321,Z1321⟩,⟨(R Z2101 u120 120),(R Z6994 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z3209 u122 122)⟩,⟨⟨(R (R u79 Z776 79) u111 111),(R Z4871 u8 8),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1513,Z6074,Z1513,Z1513⟩,⟨(R u109 Z2315 109),(R Z7257 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1036 u92 92),(R Z5100 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1827 107),(R (R Z6562 u92 92) u122 122),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),(R Z7527 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z4329,Z283,Z283⟩,⟨(R (R u23 Z1171 23) u55 55),Z5435,(R (R u23 Z1171 23) u55 55),(R (R u23 Z1171 23) u55 55)⟩,⟨Z1989,Z6870,Z1989,Z1989⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7703 u30 30) u122 122),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4760 u8 8) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1364,Z5741,Z1364,Z1364⟩,⟨(R Z2205 u122 122),Z7071,(R Z2205 u122 122),(R Z2205 u122 122)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1567,Z6186,Z1567,Z1567⟩,⟨(R u45 Z2335 45),Z7400,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,Z4985,Z933,Z933⟩,⟨(R (R Z1620 u87 87) u127 127),Z6350,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2496 49),Z7429,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z175,(R Z4007 u8 8),Z175,Z175⟩,⟨Z1099,(R Z5143 u78 78),Z1099,Z1099⟩,⟨Z1876,(R Z6721 u92 92),Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R Z7599 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4513,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1255,Z5494,Z1255,Z1255⟩,⟨(R Z2043 u111 111),Z6942,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7759 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4811 u8 8),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1419,Z5818,Z1419,Z1419⟩,⟨(R u107 Z2240 107),Z7204,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,Z5016,Z992,Z992⟩,⟨(R u128 (R u80 Z1667 80) 128),Z6422,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2517 113),(R Z7449 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z193,Z4076,Z193,Z193⟩,⟨Z1129,(R Z5170 u78 78),Z1129,Z1129⟩,⟨(R u109 Z1925 109),(R Z6796 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2759,(R Z7646 u92 92),Z2759,Z2759⟩⟩,⟨⟨Z395,Z4572,Z395,Z395⟩,⟨Z1301,Z5632,Z1301,Z1301⟩,⟨Z2077,(R Z6972 u92 92),Z2077,Z2077⟩,⟨(R u109 Z3151 109),(R Z7813 u122 122),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 (R u79 Z660 79) 109),(R Z4850 u8 8),(R u109 (R u79 Z660 79) 109),(R u109 (R u79 Z660 79) 109)⟩,⟨Z1493,Z6014,Z1493,Z1493⟩,⟨(R u107 Z2277 107),(R Z7238 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,(R Z5082 u78 78),Z1008,Z1008⟩,⟨Z1774,Z6506,Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R Z7491 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,(R Z4147 u78 78),Z244,Z244⟩,⟨Z1146,Z5353,Z1146,Z1146⟩,⟨Z1975,(R Z6844 u92 92),Z1975,Z1975⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7675 u55 55),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z472,(R Z4742 u8 8),Z472,Z472⟩,⟨(R Z1328 u30 30),Z5685,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7001 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u80 (R u79 Z811 79) 80),(R Z4881 u8 8),(R u80 (R u79 Z811 79) 80),(R u80 (R u79 Z811 79) 80)⟩,⟨Z1517,Z6102,Z1517,Z1517⟩,⟨(R u109 Z2323 109),(R (R Z7262 u30 30) u55 55),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1041 u92 92),(R Z5118 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1837,(R Z6582 u30 30),Z1837,Z1837⟩,⟨Z2628,(R Z7568 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z292,Z4350,Z292,Z292⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5444,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1993,Z6902,Z1993,Z1993⟩,⟨(R Z2942 u122 122),(R Z7725 u122 122),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4766 u8 8) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1385,Z5755,Z1385,Z1385⟩,⟨(R u43 Z2213 43),(R Z7097 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3339⟩,⟨⟨Z905,(R Z4916 u78 78),Z905,Z905⟩,⟨(R Z1571 u78 78),Z6206,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2339 45),Z7406,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z4993,Z960,Z960⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6366 u30 30),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7435 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,(R Z4012 u8 8),Z180,Z180⟩,⟨Z1107,(R Z5150 u78 78),Z1107,Z1107⟩,⟨Z1880,Z6727,Z1880,Z1880⟩,⟨(R u113 Z2725 113),(R (R Z7603 u30 30) u122 122),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z383,Z4520,Z383,Z383⟩,⟨Z1276,Z5590,Z1276,Z1276⟩,⟨(R Z2048 u111 111),(R Z6950 u30 30),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7776 u30 30),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4831 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1427,Z5855,Z1427,Z1427⟩,⟨(R u43 Z2244 43),Z7216,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z996,Z5036,Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6438 u55 55),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7455 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4096,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1133,(R Z5178 u78 78),Z1133,Z1133⟩,⟨Z1943,(R Z6809 u30 30),Z1943,Z1943⟩,⟨Z2777,(R (R Z7650 u92 92) u122 122),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z399 80),Z4652,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1306,Z5653,Z1306,Z1306⟩,⟨Z2084,Z6978,Z2084,Z2084⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z693 u16 16),(R Z4857 u8 8),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1499,Z6034,Z1499,Z1499⟩,⟨(R u45 Z2301 45),(R Z7246 u122 122),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3525⟩⟩,⟨⟨⟨Z87,Z3843,Z87,Z87⟩,⟨Z1019,(R Z5090 u78 78),Z1019,Z1019⟩,⟨Z1780,(R Z6522 u55 55),Z1780,Z1780⟩,⟨(R Z2574 u122 122),Z7506,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4164 u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u23 Z1151 23),Z5374,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1981,(R Z6851 u30 30),Z1981,Z1981⟩,⟨(R u56 Z2852 56),(R (R Z7685 u55 55) u122 122),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z484,(R Z4749 u8 8),Z484,Z484⟩,⟨Z1350,Z5708,Z1350,Z1350⟩,⟨Z2172,(R Z7005 u30 30),Z2172,Z2172⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u80 Z821 80),(R Z4892 u8 8),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1549,(R Z6130 u92 92),Z1549,Z1549⟩,⟨(R u109 Z2327 109),(R Z7276 u122 122),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3591⟩⟩,⟨⟨⟨Z150,Z3882,Z150,Z150⟩,⟨(R u23 Z1046 23),(R Z5122 u78 78),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1850,Z6606,Z1850,Z1850⟩,⟨(R u124 Z2663 124),Z7574,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4452,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u56 Z1214 56),Z5454,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2000,(R Z6907 u92 92),Z2000,Z2000⟩,⟨Z2965,(R (R Z7736 u30 30) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z542 107),(R Z4788 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1399,Z5762,Z1399,Z1399⟩,⟨(R u43 Z2223 43),(R Z7126 u122 122),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3357⟩,⟨⟨Z920,Z4940,Z920,Z920⟩,⟨(R u63 Z1576 63),(R Z6226 u122 122),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2360 109),(R Z7413 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z983 u87 87),Z5002,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6386,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z7439,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,(R Z4024 u8 8),Z185,Z185⟩,⟨(R Z1117 u30 30),(R Z5157 u78 78),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1886,Z6758,Z1886,Z1886⟩,⟨(R u56 Z2736 56),Z7623,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u80 Z387 80),Z4536,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1283,Z5603,Z1283,Z1283⟩,⟨Z2054,(R Z6962 u30 30),Z2054,Z2054⟩,⟨(R u45 Z3115 45),(R Z7783 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z606,(R Z4838 u8 8),Z606,Z606⟩,⟨(R Z1437 u60 60),Z5978,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2251 43),(R Z7225 u122 122),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,(R Z5073 u78 78),Z1000,Z1000⟩,⟨Z1746,(R Z6458 u30 30),Z1746,Z1746⟩,⟨(R u49 Z2527 49),(R (R Z7459 u30 30) u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4138 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1138,Z5315,Z1138,Z1138⟩,⟨Z1959,Z6823,Z1959,Z1959⟩,⟨(R Z2781 u120 120),(R Z7655 u30 30),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1311,Z5663,Z1311,Z1311⟩,⟨Z2093,Z6988,Z2093,Z2093⟩,(R u128 Z3198 128)⟩,⟨⟨(R u80 (R u79 Z751 79) 80),(R Z4862 u8 8),(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1506,Z6054,Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R Z7251 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1027,(R Z5094 u78 78),Z1027,Z1027⟩,⟨(R u43 Z1789 43),(R Z6546 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7520 u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z272,(R Z4172 u78 78),Z272,Z272⟩,⟨(R u23 Z1159 23),Z5384,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1985,Z6863,Z1985,Z1985⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R Z7692 u92 92),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4756 u8 8) u78 78),Z500,Z500⟩,⟨(R (R Z1359 u92 92) u122 122),Z5712,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨Z2196,Z7022,Z2196,Z2196⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1556,(R Z6162 u122 122),Z1556,Z1556⟩,⟨(R u45 Z2331 45),(R Z7285 u122 122),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3616⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3886,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1089 u87 87),(R Z5130 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1858,Z6638,Z1858,Z1858⟩,⟨Z2670,(R Z7586 u122 122),Z2670,Z2670⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z4476,(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1239,Z5465,Z1239,Z1239⟩,⟨(R (R Z2021 u47 47) u55 55),Z6933,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨Z2971,(R Z7743 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z4794 u8 8),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R Z1408 u92 92),Z5769,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2228 107),Z7189,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3375⟩,⟨⟨Z924,Z4954,Z924,Z924⟩,⟨(R u23 Z1583 23),(R Z6310 u92 92),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7419,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30681 ok30681)
