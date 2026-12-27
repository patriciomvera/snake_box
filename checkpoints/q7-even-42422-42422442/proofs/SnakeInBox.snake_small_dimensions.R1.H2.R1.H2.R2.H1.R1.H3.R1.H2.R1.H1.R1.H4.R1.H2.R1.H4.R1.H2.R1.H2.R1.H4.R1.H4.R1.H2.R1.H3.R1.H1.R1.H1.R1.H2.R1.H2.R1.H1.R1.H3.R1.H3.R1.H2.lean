import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s20150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372080980121890029592) (lf 57349) (lf 57349)) (node (lf 8929043885775664726162) (lf 1062965521542905892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564368585) (lf 8781695128555888640080) (lf 14564368585) (lf 14564368585)) (lf 3195173)) (node (node (lf 92919001391241) (lf 6715425577628246376478) (lf 92919001391241) (lf 92919001391241)) (node (lf 106115557187765) (lf 87970325921804) (lf 106115557187765) (lf 106115557187765)) (lf 1990851) (lf 3408255)) (node (node (lf 1237015) (lf 112162400469046) (lf 1237015) (lf 1237015)) (node (lf 57729796874249) (lf 129754989428756) (lf 57729796874249) (lf 57729796874249)) (lf 139654017663206) (lf 1135014320695902262)) (node (node (lf 1008911880453079184) (lf 954868686601748538) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6510223439) (lf 882808892064038948) (lf 6510223439) (lf 6510223439)) (lf 2072701) (lf 112163072114764))) (node (node (node (lf 1597587) (lf 12482723868) (lf 1597587) (lf 1597587)) (node (lf 134702322573477) (lf 104459175182392) (lf 134702322573477) (lf 134702322573477)) (lf 2056413) (lf 3195205)) (node (node (lf 11476885643) (lf 918839887703670814) (lf 11476885643) (lf 11476885643)) (node (lf 106115691372703) (lf 9002776796880513089548) (lf 106115691372703) (lf 106115691372703)) (lf 15906676901) (lf 1144003925751349272)) (node (node (lf 10330573011789929414664) (lf 14228652116) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893197963) (lf 1098968479770247204) (lf 13893197963) (lf 13893197963)) (lf 16443662515) (lf 1144030866671910996)) (node (node (lf 8412526037914533249156) (lf 1144027567935701070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1008921229322190992) (lf 1044928579018096682) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 139104127525053) (lf 1008889885857382424))) (node (node (node (lf 13221601413) (lf 105565598990364) (lf 13221601413) (lf 13221601413)) (node (lf 855784546461073558) (lf 1099008065611399276) (lf 855784546461073558) (lf 855784546461073558)) (lf 16980353237) (lf 3359067)) (node (node (lf 113809185431691) (lf 17047027838) (lf 113809185431691) (lf 113809185431691)) (node (lf 565315) (lf 9003074034455920082956) (lf 565315) (lf 565315)) (lf 128108608430249) (lf 878300893987373086)) (node (node (lf 12550627475) (lf 138553498501216) (lf 12550627475) (lf 12550627475)) (node (lf 121510062301381) (lf 1098976176351641650) (lf 121510062301381) (lf 121510062301381)) (lf 139104664330421) (lf 10604380190)) (node (node (lf 92919873962120) (lf 1071972718918615048) (lf 92919873962120) (lf 92919873962120)) (node (lf 1098997070630109380) (lf 1062947375842525234) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2072801) (lf 12886147096))) (node (node (node (lf 7305658333200028598407) (lf 1144052852273938460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 138001528627387) (lf 1044938476770623496) (lf 138001528627387) (lf 138001528627387)) (lf 15101272225) (lf 3506545)) (node (node (lf 114909770817673) (lf 1144026466813460556) (lf 114909770817673) (lf 114909770817673)) (node (lf 8412670170696942895236) (lf 1098968476816801812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1024109) (lf 13691805772)) (node (node (lf 8191075032088930599054) (lf 9372080995515052818484) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1695823) (lf 1071986464424575084) (lf 1695823) (lf 1695823)) (lf 2007257) (lf 14228258900)) (node (node (lf 303117) (lf 130856044576788) (lf 303117) (lf 303117)) (node (lf 1728711) (lf 1071984262045827128) (lf 1728711) (lf 1728711)) (lf 3178773) (lf 864793393237540888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105563719712796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638579237) (lf 950357389318963242) (lf 31339638579237) (lf 31339638579237)) (lf 1843417) (lf 3211559)) (node (node (lf 6198790635083801870468) (lf 7527082316872943042590) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105565801365684) (lf 6567779557548658819084) (lf 105565801365684) (lf 105565801365684)) (lf 7047258149) (lf 13087408156)) (node (node (lf 10268893331) (lf 138550679928886) (lf 10268893331) (lf 10268893331)) (node (lf 8560262142083443769540) (lf 1062977062656868372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449976937) (lf 1144021520219095098)) (node (node (lf 417827) (lf 9371864826031473524794) (lf 417827) (lf 417827)) (node (lf 6510223433) (lf 1098981674178215972) (lf 6510223433) (lf 6510223433)) (lf 208915598835820) (lf 927851484065415240))) (node (node (node (lf 1409359877) (lf 14227767324) (lf 1409359877) (lf 1409359877)) (node (lf 134153036538034) (lf 116012436914256) (lf 134153036538034) (lf 134153036538034)) (lf 1826971) (lf 3162439)) (node (node (lf 5167489035) (lf 1144019869072605214) (lf 5167489035) (lf 5167489035)) (node (lf 140200551866527) (lf 9002812825677532119052) (lf 140200551866527) (lf 140200551866527)) (lf 7047274535) (lf 100066497314844)) (node (node (lf 972865490711134344) (lf 112163608428616) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 59928551710733) (lf 801734202898137130) (lf 59928551710733) (lf 59928551710733)) (lf 13724936101522781798452) (lf 83572547616792)) (node (node (lf 1324114369164140578) (lf 1135030264285593696) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1745107) (lf 882808892466692138) (lf 1745107) (lf 1745107)) (lf 14093884496544902398014) (lf 6641539518842936737816))) (node (node (node (lf 2617319431) (lf 116561118134300) (lf 2617319431) (lf 2617319431)) (node (lf 1107989974220062870) (lf 765699906710355976) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1040479) (lf 3375457)) (node (node (lf 711647915559436422) (lf 105565331456054) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1663171) (lf 93469226123284) (lf 1663171) (lf 1663171)) (lf 1049465172316979368) (lf 900827138461597726)) (node (node (lf 156132597514260) (lf 864791196093300788) (lf 156132597514260) (lf 156132597514260)) (node (lf 121510062301325) (lf 129753110380600) (lf 121510062301325) (lf 121510062301325)) (lf 2023667) (lf 918821195066474526)) (node (node (lf 127554691563656) (lf 116011094343692) (lf 127554691563656) (lf 127554691563656)) (node (lf 974937) (lf 8707908135768241799218) (lf 974937) (lf 974937)) (lf 3187075) (lf 138548666662936))) (node (node (node (lf 9740205143286557491204) (lf 1134999475678314526) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 138001394393259) (lf 8707800026287440527368) (lf 138001394393259) (lf 138001394393259)) (lf 942183) (lf 3342709)) (node (node (lf 936836693155233928) (lf 1144037461929738336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 13893181639) (lf 1044928579017981972) (lf 13893181639) (lf 13893181639)) (lf 139104127590605) (lf 15033983072)) (node (node (lf 8191210140077751713934) (lf 918839889314283574) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 113813078204559) (lf 846770199440212004) (lf 113813078204559) (lf 113813078204559)) (lf 8523849851) (lf 837768496401563700)) (node (node (lf 1466419) (lf 122606956314666) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 936856487249707076) (lf 1826967) (lf 1826967)) (lf 3424537) (lf 9371783742546483036184)))) (node (node (node (node (lf 1335429) (lf 102265856147484) (lf 1335429) (lf 1335429)) (node (lf 64324987412517) (lf 950363986388828202) (lf 64324987412517) (lf 64324987412517)) (lf 1777817) (lf 3178809)) (node (node (lf 1006739467) (lf 7527091324072197799966) (lf 1006739467) (lf 1006739467)) (node (lf 138551351550132) (lf 8707601870102859120652) (lf 138551351550132) (lf 138551351550132)) (lf 7852564549) (lf 12886237328)) (node (node (lf 10671546515) (lf 112162668904506) (lf 10671546515) (lf 10671546515)) (node (lf 8560262142083443769480) (lf 765702107344224292) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 909393) (lf 123158390112352)) (node (node (lf 1466531) (lf 1008916280579457096) (lf 1466531) (lf 1466531)) (node (lf 123709085573321) (lf 846770199574429734) (lf 123709085573321) (lf 123709085573321)) (lf 139105067180221) (lf 1135030261064368224))) (node (node (node (lf 2483134469) (lf 819754091852234780) (lf 2483134469) (lf 2483134469)) (node (lf 34638441930803) (lf 129754989428819) (lf 34638441930803) (lf 34638441930803)) (lf 2056395) (lf 3359055)) (node (node (lf 79174300680324) (lf 9371873817837565493278) (lf 79174300680324) (lf 79174300680324)) (node (lf 9371810785588751548574) (lf 855787292689154060) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15638257863) (lf 112163272884252)) (node (node (lf 118757994471560) (lf 123158993305676) (lf 118757994471560) (lf 118757994471560)) (node (lf 12249124497688531386380) (lf 936842191719497770) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16443662517) (lf 1143997877900525592)) (node (node (lf 127005875314855) (lf 9372081008709192351820) (lf 127005875314855) (lf 127005875314855)) (node (lf 1744981) (lf 1071960076816597034) (lf 1744981) (lf 1744981)) (lf 17114816703) (lf 9371657641756916432920))) (node (node (node (lf 10134560903) (lf 927851479636181020) (lf 10134560903) (lf 10134560903)) (node (lf 171527639564312) (lf 1098966279136378888) (lf 171527639564312) (lf 171527639564312)) (lf 2089183) (lf 3490145)) (node (node (lf 927828394254614662) (lf 105565599891514) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97926681115941660810297348) (lf 129753110380564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726059) (lf 1144003926154002462)) (node (node (lf 1302559) (lf 9371783757939645825076) (lf 1302559) (lf 1302559)) (node (lf 130305886822541) (lf 127555966599272) (lf 130305886822541) (lf 130305886822541)) (lf 17114783987) (lf 112161461502028)) (node (node (lf 128654337392778) (lf 950352989393338382) (lf 128654337392778) (lf 128654337392778)) (node (lf 974919) (lf 104466221613112) (lf 974919) (lf 974919)) (lf 3350935) (lf 7379508360984463310872))) (node (node (node (lf 92918464454791) (lf 12886196254) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816351084699) (lf 765688905285664780) (lf 102816351084699) (lf 102816351084699)) (lf 1876163) (lf 3375485)) (node (node (lf 945853788618670227) (lf 12886376500) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 13893165191) (lf 103366038798356) (lf 13893165191) (lf 13893165191)) (lf 138554371817676) (lf 107215270084660)) (node (node (lf 106113677910161) (lf 1135012671428460598) (lf 106113677910161) (lf 106113677910161)) (node (lf 8781650092566125297806) (lf 801730897383931940) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980599027) (lf 1135006071808557108)) (node (node (lf 92487031319405306755432466) (lf 130856850292846) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002143725928598) (lf 1044949475376562256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3473693) (lf 1135012669415194648)))) (node (node (node (node (lf 1597575) (lf 138549740404764) (lf 1597575) (lf 1597575)) (node (lf 64325255864341) (lf 1062965521945559082) (lf 64325255864341) (lf 64325255864341)) (lf 12765696389844098957338) (lf 3506491)) (node (node (lf 13624254603) (lf 7379535385880762466334) (lf 13624254603) (lf 13624254603)) (node (lf 69823216705567) (lf 846770197829599244) (lf 69823216705567) (lf 69823216705567)) (lf 15638241477) (lf 107212584484888)) (node (node (lf 12282159239) (lf 139650460008506) (lf 12282159239) (lf 12282159239)) (node (lf 13893214411) (lf 882795697656070180) (lf 13893214411) (lf 13893214411)) (lf 860241) (lf 954873085252239432)) (node (node (lf 125906229469349) (lf 1135019269169315916) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724066449) (lf 801734195918815274) (lf 114912724066449) (lf 114912724066449)) (lf 16980484317) (lf 10200776728))) (node (node (node (lf 9463472261) (lf 837769590141796380) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680295) (lf 130856850522222) (lf 34638307680295) (lf 34638307680295)) (lf 15101305045) (lf 3424597)) (node (node (lf 1171471) (lf 12483625018) (lf 1171471) (lf 1171471)) (node (lf 12953575613) (lf 1062952875548573708) (lf 12953575613) (lf 12953575613)) (lf 15503777959) (lf 139651063988252)) (node (node (lf 3959676955) (lf 139651802185806) (lf 3959676955) (lf 3959676955)) (node (lf 114912724082829) (lf 97867272749106) (lf 114912724082829) (lf 114912724082829)) (lf 16443547861) (lf 102264245534748)) (node (node (lf 92919941079177) (lf 116011094310920) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544308434414017740820) (lf 8707746001783609655338) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089213) (lf 1134999475275661336))) (node (node (node (lf 11208351879) (lf 1008919572671741980) (lf 11208351879) (lf 11208351879)) (node (lf 11585104749883086422042) (lf 7674647250169005228040) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 114909770817679) (lf 138551351378044) (lf 114909770817679) (lf 114909770817679)) (node (lf 125908377247941) (lf 801730896981164052) (lf 125908377247941) (lf 125908377247941)) (lf 15772246187) (lf 13087752250)) (node (node (lf 10551960982613777367054) (lf 7527172400960118521908) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8707800064226900869260) (lf 1062953976402378814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577781943) (lf 12483428410)) (node (node (lf 352269) (lf 116009885581332) (lf 352269) (lf 352269)) (node (lf 1827033) (lf 134153036005432) (lf 1827033) (lf 1827033)) (lf 3293449) (lf 9371756720948718764056))) (node (node (node (lf 84122371432581) (lf 116558836432926) (lf 84122371432581) (lf 84122371432581)) (node (lf 9224227824150620029082) (lf 1062926485121302540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892547) (lf 3506557)) (node (node (lf 46732801155093) (lf 138550545711156) (lf 46732801155093) (lf 46732801155093)) (node (lf 40136939708425) (lf 129749620293652) (lf 40136939708425) (lf 40136939708425)) (lf 8523735119) (lf 900827140072210486)) (node (node (lf 123705863905425) (lf 9298086854736732602422) (lf 123705863905425) (lf 123705863905425)) (node (lf 53331750412365) (lf 103365099323428) (lf 53331750412365) (lf 53331750412365)) (lf 17114816747) (lf 105565599694906)) (node (node (lf 102816485367955) (lf 1004400584444756004) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385241) (lf 1071984267280367720) (lf 5973385241) (lf 5973385241)) (lf 3408159) (lf 7600977376260437671960))))) (node (node (node (node (node (lf 90119) (lf 92369580179484) (lf 90119) (lf 90119)) (node (lf 8929061900174174208146) (lf 1098994318561935396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777877) (lf 8781713142954398154832) (lf 1777877) (lf 1777877)) (lf 3309861)) (node (node (lf 110511187435657) (lf 6862999530218191224862) (lf 110511187435657) (lf 110511187435657)) (node (lf 139101174472891) (lf 103364831576076) (lf 139101174472891) (lf 139101174472891)) (lf 8929278100447367282850) (lf 3473791)) (node (node (lf 2080579607) (lf 113261912113206) (lf 2080579607) (lf 2080579607)) (node (lf 128107132035269) (lf 130854501072916) (lf 128107132035269) (lf 128107132035269)) (lf 131407344877774) (lf 105565599850554)) (node (node (lf 1008911880453030032) (lf 1135012671696896058) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 53331750395977) (lf 936852087592583204) (lf 53331750395977) (lf 53331750395977)) (lf 1711436586065756268) (lf 113262583742542))) (node (node (node (lf 7158066364012550996100) (lf 1572892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702859460773) (lf 129756532932664) (lf 134702859460773) (lf 134702859460773)) (lf 1810587) (lf 3260741)) (node (node (lf 13624500363) (lf 927847086958428190) (lf 13624500363) (lf 13624500363)) (node (lf 140200686117023) (lf 801717703244398604) (lf 140200686117023) (lf 140200686117023)) (lf 16443547845) (lf 1144021517937393688)) (node (node (lf 10330573028832560988180) (lf 15033958496) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15772246155) (lf 765703206855852070) (lf 15772246155) (lf 15772246155)) (lf 9224480056519836713138) (lf 1135030264486920288)) (node (node (lf 1026919682161262724) (lf 1008922877649223764) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1008921229322158224) (lf 1062942977796014122) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 9335178535360133824700) (lf 1134990677302804504))) (node (node (node (lf 13221798021) (lf 1135009369000722460) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220161190) (lf 846753704886501384) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16980353229) (lf 3391835)) (node (node (lf 87420906365063) (lf 105565197238324) (lf 87420906365063) (lf 87420906365063)) (node (lf 581699) (lf 1062937482520002574) (lf 581699) (lf 581699)) (lf 15638241449) (lf 819744752982736926)) (node (node (lf 12550627467) (lf 139653010145376) (lf 12550627467) (lf 12550627467)) (node (lf 130306155323589) (lf 12617777208) (lf 130306155323589) (lf 130306155323589)) (lf 9298262528114529304756) (lf 810734804009386014)) (node (node (lf 127554691580068) (lf 116007872135180) (lf 127554691580068) (lf 127554691580068)) (node (lf 1098999269653364932) (lf 1098976173398360114) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2072769) (lf 113259898847256))) (node (node (node (lf 1122313) (lf 11275583518) (lf 1122313) (lf 1122313)) (node (lf 103916399648939) (lf 1062952875280138248) (lf 103916399648939) (lf 103916399648939)) (lf 15101206689) (lf 3195253)) (node (node (lf 720655664502898824) (lf 1135020367070330958) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8412670172895966150788) (lf 801734195516096532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 893005) (lf 13826023502)) (node (node (lf 8191210140627843104918) (lf 864793395250806838) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100949364644900102929465414) (lf 1099008062188847212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1908953) (lf 15033565280)) (node (node (lf 892965) (lf 116009483894820) (lf 892965) (lf 892965)) (node (lf 2023635) (lf 1071986461069115448) (lf 2023635) (lf 2023635)) (lf 3293461) (lf 7379535382582227583000)))) (node (node (node (node (lf 1106053) (lf 1134993975837704220) (lf 1106053) (lf 1106053)) (node (lf 31339638579221) (lf 116009885696042) (lf 31339638579221) (lf 31339638579221)) (lf 15101272217) (lf 3309863)) (node (node (lf 7379454313395251101828) (lf 9297969747952281223198) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1135012671898730676) (lf 738667308461096972) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 7852630117) (lf 107212988088350)) (node (node (lf 10671562903) (lf 139650191573046) (lf 10671562903) (lf 10671562903)) (node (lf 7969930299079227113608) (lf 1071984262045827092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976913) (lf 109964250579016)) (node (node (lf 1351843) (lf 9371954898024021098554) (lf 1351843) (lf 1351843)) (node (lf 114912858317001) (lf 7674728330355460833316) (lf 114912858317001) (lf 114912858317001)) (lf 16980599029) (lf 927853683088670796))) (node (node (node (lf 2483101701) (lf 15033171996) (lf 2483101701) (lf 2483101701)) (node (lf 134152566751396) (lf 122609506680912) (lf 134152566751396) (lf 134152566751396)) (lf 1728715) (lf 3391821)) (node (node (lf 5167620109) (lf 9371846796239801221150) (lf 5167620109) (lf 5167620109)) (node (lf 140200551833759) (lf 103363488710668) (lf 140200551833759) (lf 140200551833759)) (lf 7449927719) (lf 107214597963804)) (node (node (lf 118757994471574) (lf 139651399532616) (lf 118757994471574) (lf 118757994471574)) (node (lf 44535388872717) (lf 93469226237994) (lf 44535388872717) (lf 44535388872717)) (lf 13724904574675183108148) (lf 10201727000)) (node (node (lf 1324114368157466630) (lf 1144052856703139964) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1728707) (lf 936852087995236394) (lf 1728707) (lf 1728707)) (lf 14093884496544365527102) (lf 6862900447727854010392))) (node (node (node (lf 4764803079) (lf 123158187999260) (lf 4764803079) (lf 4764803079)) (node (lf 9076653868811560468630) (lf 103364831543304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778271) (lf 3408225)) (node (node (lf 927820697673220230) (lf 900819992307105846) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1613893) (lf 97867272699924) (lf 1613893) (lf 1613893)) (lf 16040960235) (lf 954870333990141982)) (node (node (lf 156132597514252) (lf 7527091336166825705524) (lf 156132597514252) (lf 156132597514252)) (node (lf 130306155323533) (lf 134151156957240) (lf 130306155323533) (lf 130306155323533)) (lf 2089207) (lf 927828394321231902)) (node (node (lf 129205167022219) (lf 122608164110348) (lf 129205167022219) (lf 129205167022219)) (node (lf 729111) (lf 8781695112063214223410) (lf 729111) (lf 729111)) (lf 3285391) (lf 139648178307096))) (node (node (node (lf 1188989885655097350) (lf 98966650126366) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 105015911276715) (lf 9002947931467330224136) (lf 105015911276715) (lf 105015911276715)) (lf 1892581) (lf 3449251)) (node (node (lf 936836693155217544) (lf 1144052855092527228) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 15503794375) (lf 1062942977795899412) (lf 15503794375) (lf 15503794375)) (lf 1135037413930598604) (lf 16912769148)) (node (node (lf 88521357598865) (lf 927847088569040950) (lf 88521357598865) (lf 88521357598865)) (node (lf 131405532684431) (lf 7010528450110397169700) (lf 131405532684431) (lf 131405532684431)) (lf 8389615675) (lf 105565197041716)) (node (node (lf 32439284441139) (lf 122607493185586) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023623) (lf 1044942878306795588) (lf 2023623) (lf 2023623)) (lf 3375389) (lf 918839887301017624)))) (node (node (node (node (lf 1597573) (lf 12886278172) (lf 1597573) (lf 1597573)) (node (lf 64324987412501) (lf 950367284923760682) (lf 64324987412501) (lf 64324987412501)) (lf 1007691) (lf 3277113)) (node (node (lf 9597722763) (lf 8264961087021922041886) (lf 9597722763) (lf 9597722763)) (node (lf 1564735) (lf 9002749775282748817420) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 13087801488)) (node (node (lf 12282159251) (lf 116560715481146) (lf 12282159251) (lf 12282159251)) (node (lf 8560262142083443753096) (lf 801730904363253796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315726417) (lf 138551552901244)) (node (node (lf 1351717) (lf 1135017070146060360) (lf 1351717) (lf 1351717)) (node (lf 114912858284177) (lf 846774597621006374) (lf 114912858284177) (lf 114912858284177)) (lf 16980549869) (lf 1144037460319125600))) (node (node (node (lf 2483200005) (lf 1008905279020367900) (lf 2483200005) (lf 2483200005)) (node (lf 31339772796967) (lf 129756533588076) (lf 31339772796967) (lf 31339772796967)) (lf 1663131) (lf 3408207)) (node (node (lf 112159850864778) (lf 9298167906335885885470) (lf 112159850864778) (lf 112159850864778)) (node (lf 1144019871287689374) (lf 882808890453426188) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 15638257831) (lf 116559171977244)) (node (node (lf 1269787) (lf 139651667968076) (lf 1269787) (lf 1269787)) (node (lf 12249124496039062568972) (lf 1044928582776586282) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 139104664576181) (lf 86871082516508)) (node (node (lf 1035927981128999074) (lf 9372081019704308629600) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 64327135043605) (lf 1098981674580869162) (lf 64327135043605) (lf 64327135043605)) (lf 17114783983) (lf 105564391800856))) (node (node (node (lf 11208302727) (lf 1008916274136809500) (lf 11208302727) (lf 11208302727)) (node (lf 1531963) (lf 846766899026231304) (lf 1531963) (lf 1531963)) (lf 1826975) (lf 3514795)) (node (node (lf 88520417992845) (lf 1008908582387449914) (lf 88520417992845) (lf 88520417992845)) (node (lf 97926681115943859833552900) (lf 130852622024724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943819) (lf 1144021518340046878)) (node (node (lf 10551960965571011592206) (lf 918839889180065844) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 130306960629901) (lf 129754989854828) (lf 130306960629901) (lf 130306960629901)) (lf 16577880247) (lf 123156577779808)) (node (node (lf 1053944578863022218) (lf 14966587412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 974871) (lf 114361826410552) (lf 974871) (lf 974871)) (lf 3178761) (lf 7527082313574408159256))) (node (node (node (lf 92919001325703) (lf 109961766567966) (lf 92919001325703) (lf 92919001325703)) (node (lf 138001260109995) (lf 801717702841499660) (lf 138001260109995) (lf 138001260109995)) (lf 1876131) (lf 3391869)) (node (node (lf 46731190509587) (lf 113261777895476) (lf 46731190509587) (lf 46731190509587)) (node (lf 15503777927) (lf 1062947375842476052) (lf 15503777927) (lf 15503777927)) (lf 1135037413930598604) (lf 1144021519816441908)) (node (node (lf 123705863954577) (lf 1144019870683217974) (lf 123705863954577) (lf 123705863954577)) (node (lf 8781650092566125265038) (lf 846774597486788644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16980599019) (lf 1144013271063314484)) (node (node (lf 102816619602099) (lf 134155385176180) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777753) (lf 1062963873886077008) (lf 1777753) (lf 1777753)) (lf 3490077) (lf 1144019868669952024)))) (node (node (node (node (lf 1204363) (lf 139649252048924) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 1071972721200316458) (lf 64324987297813) (lf 64324987297813)) (lf 1827037) (lf 3350935)) (node (node (lf 10403045515) (lf 9297996769550045495326) (lf 10403045515) (lf 10403045515)) (node (lf 69823216672799) (lf 7010528436916257636364) (lf 69823216672799) (lf 69823216672799)) (lf 15638241445) (lf 878288798956634136)) (node (node (lf 6715326495144419672198) (lf 13423345736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15772262603) (lf 936838893184614436) (lf 15772262603) (lf 15772262603)) (lf 1657385143260479568) (lf 1135017070347386952)) (node (node (lf 810740302977712260) (lf 1144026468424073292) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 123709085556881) (lf 8707664936990316838954) (lf 123709085556881) (lf 123709085556881)) (lf 16980484285) (lf 810731499300290584))) (node (node (node (lf 11074084997) (lf 105565330522140) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407855638) (lf 134154580099188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101305037) (lf 3490133)) (node (node (lf 1215988393071165446) (lf 1573032) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953575585) (lf 1071960074803331084) (lf 12953575585) (lf 12953575585)) (lf 1908841) (lf 107213659291678)) (node (node (lf 10671579283) (lf 123159530176596) (lf 10671579283) (lf 10671579283)) (node (lf 130305886871749) (lf 103366039699506) (lf 130305886871749) (lf 130305886871749)) (lf 16443547829) (lf 113259361976348)) (node (node (lf 128104447402149) (lf 122608164077576) (lf 128104447402149) (lf 128104447402149)) (node (lf 9003002018649834406084) (lf 9003056036550084984874) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114833089) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 1144027563506122780) (lf 13355835527) (lf 13355835527)) (node (lf 105016045559987) (lf 936823494652919816) (lf 105016045559987) (lf 105016045559987)) (lf 193520556818520) (lf 3408241)) (node (node (lf 88520417976457) (lf 139650863005822) (lf 88520417976457) (lf 88520417976457)) (node (lf 117111747289221) (lf 90163711868948) (lf 117111747289221) (lf 117111747289221)) (lf 9224444023324234301610) (lf 1573027)) (node (node (lf 105014166282383) (lf 9298077846437966217268) (lf 105014166282383) (lf 105014166282383)) (node (lf 8707854109071898132620) (lf 1062963872007028816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023669) (lf 1573008)) (node (node (lf 892971) (lf 14161510420) (lf 892971) (lf 892971)) (node (lf 1777863) (lf 1044949469739221048) (lf 1777863) (lf 1777863)) (lf 3326217) (lf 6863008534118911098904))) (node (node (node (lf 92918464454789) (lf 123155906297886) (lf 92918464454789) (lf 92918464454789)) (node (lf 9224227824150619963546) (lf 1098955282677137420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990891) (lf 3539325)) (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729796874309) (lf 134148203675668) (lf 57729796874309) (lf 57729796874309)) (lf 140203773485263) (lf 918841538581725238)) (node (node (lf 123708011454617) (lf 9298167919530025418806) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436465229) (lf 1062939679261130788) (lf 5436465229) (lf 5436465229)) (lf 17114816699) (lf 1135009370343440442)) (node (node (lf 133603213615283) (lf 116011094540324) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510288969) (lf 1071986466303623276) (lf 6510288969) (lf 6510288969)) (lf 3490079) (lf 9298077831044803428376))))) (node (node (node (node (node (lf 155655) (lf 10603446300) (lf 155655) (lf 155655)) (node (lf 8929061901273685835922) (lf 1099000915631702052) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564368537) (lf 8781713156148537688168) (lf 14564368537) (lf 14564368537)) (lf 3326245)) (node (node (lf 110512261177481) (lf 864790095105261598) (lf 110512261177481) (lf 110512261177481)) (node (lf 139100906021045) (lf 1062937482385784844) (lf 139100906021045) (lf 139100906021045)) (lf 1876069) (lf 3506559)) (node (node (lf 3691192343) (lf 116560447045686) (lf 3691192343) (lf 3691192343)) (node (lf 114912455598217) (lf 134153036005396) (lf 114912455598217) (lf 114912455598217)) (lf 139654017663182) (lf 107215270133818)) (node (node (lf 303139) (lf 1144019870951653434) (lf 303139) (lf 303139)) (node (lf 5436448841) (lf 1044938478649671716) (lf 5436448841) (lf 5436448841)) (lf 208915598884980) (lf 138551351181436))) (node (node (node (lf 1089541) (lf 13422362652) (lf 1089541) (lf 1089541)) (node (lf 103366241173668) (lf 116011631607876) (lf 103366241173668) (lf 103366241173668)) (lf 1827019) (lf 3293509)) (node (node (lf 7453250302387237781643) (lf 954868684722700318) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015911309471) (lf 846774595876175884) (lf 105015911309471) (lf 105015911309471)) (lf 16443547813) (lf 107212987154460)) (node (node (lf 88520954929289) (lf 16913006716) (lf 88520954929289) (lf 88520954929289)) (node (lf 1679437) (lf 103365234393126) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 1144037463741677664)) (node (node (lf 1368103) (lf 1135023667215827028) (lf 1368103) (lf 1368103)) (node (lf 1008921229187940496) (lf 1098971775351849002) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2089087) (lf 1143997876691763224))) (node (node (node (lf 882795696314450053) (lf 1144016568389681180) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1107989974220161174) (lf 7674476113383164837896) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 794719) (lf 3539291)) (node (node (lf 113809185431687) (lf 1135006073419169844) (lf 113809185431687) (lf 113809185431687)) (node (lf 1614019) (lf 1062952875682791438) (lf 1614019) (lf 1614019)) (lf 128108474212521) (lf 878301993499017246)) (node (node (lf 837756402512576650) (lf 139654889193596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 114912724033677) (lf 107762877497400) (lf 114912724033677) (lf 114912724033677)) (lf 2023543) (lf 819742003264143390)) (node (node (lf 1044928033423917192) (lf 950352989259120652) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 729171) (lf 855787295239290930) (lf 729171) (lf 729171)) (lf 1843393) (lf 116558433779736))) (node (node (node (lf 1188963496369373188) (lf 900812295054622750) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916399648923) (lf 1071960074534895624) (lf 103916399648923) (lf 103916399648923)) (lf 8302034753247350751392) (lf 3277173)) (node (node (lf 936828446616682632) (lf 1144030864859971668) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 5302198343) (lf 93462246801428) (lf 5302198343) (lf 5302198343)) (lf 8389501005) (lf 14228676692)) (node (node (lf 8191210140627843104910) (lf 9297996782744185028662) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 100949364644900102929465358) (lf 6567806592340562624548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 135256306680024) (lf 16912613500)) (node (node (lf 892941) (lf 122606553661476) (lf 892941) (lf 892941)) (node (lf 1728663) (lf 1099008059235991608) (lf 1728663) (lf 1728663)) (lf 3326229) (lf 7527109335172172431384)))) (node (node (node (node (lf 1138821) (lf 1376284) (lf 1138821) (lf 1138821)) (node (lf 64325255864371) (lf 116011094589482) (lf 64325255864371) (lf 64325255864371)) (lf 1777865) (lf 3162419)) (node (node (lf 7379454317793297612932) (lf 9371756724247253647390) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 138551351550138) (lf 846766899294666764) (lf 138551351550138) (lf 138551351550138)) (lf 7315693637) (lf 1597584)) (node (node (lf 10268893319) (lf 12886425658) (lf 10268893319) (lf 10268893319)) (node (lf 8560226109437932765320) (lf 1071986461069115412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 909421) (lf 112163273834572)) (node (node (lf 1368227) (lf 9372080998813587701818) (lf 1368227) (lf 1368227)) (node (lf 123709085573325) (lf 8560172045895129923620) (lf 123709085573325) (lf 123709085573325)) (lf 16980599021) (lf 1008918476381487180))) (node (node (node (lf 4630585349) (lf 16912449564) (lf 4630585349) (lf 4630585349)) (node (lf 134153036538020) (lf 127557510332520) (lf 134153036538020) (lf 134153036538020)) (lf 2056403) (lf 3457357)) (node (node (lf 112709673787531) (lf 9298077834343338311710) (lf 112709673787531) (lf 112709673787531)) (node (lf 864796144299327646) (lf 1062926485121597452) (lf 864796144299327646) (lf 864796144299327646)) (lf 16040927463) (lf 13087801372)) (node (node (lf 118757524684936) (lf 113263388508236) (lf 118757524684936) (lf 118757524684936)) (node (lf 59928551661581) (lf 103365502828586) (lf 59928551661581) (lf 59928551661581)) (lf 112434676543674628493180980) (lf 105563317993496)) (node (node (lf 10847144912192639614982) (lf 9372081006510169096264) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1990867) (lf 1044938479052324906) (lf 1990867) (lf 1990867)) (lf 14093884494345342271550) (lf 7526983234382605828120))) (node (node (node (lf 2617368583) (lf 138551351017500) (lf 2617368583) (lf 2617368583)) (node (lf 31339772813337) (lf 882793497022201864) (lf 31339772813337) (lf 31339772813337)) (lf 1843423) (lf 3440993)) (node (node (lf 927828394321764490) (lf 1008906383364194358) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 46734412161093) (lf 10737877012) (lf 46734412161093) (lf 46734412161093)) (lf 16846266603) (lf 1008913529518686238)) (node (node (lf 1279038238836817932) (lf 9297978767246163886132) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130306960629957) (lf 107764757299268) (lf 130306960629957) (lf 130306960629957)) (lf 2023655) (lf 1144001176435408926)) (node (node (lf 102266058326154) (lf 1062965519932293132) (lf 102266058326154) (lf 102266058326154)) (node (lf 974931) (lf 8781713126461723738162) (lf 974931) (lf 974931)) (lf 3293443) (lf 6715425574329711493144))) (node (node (node (lf 1188989885655097348) (lf 100066161770526) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 105015911211163) (lf 87970325626892) (lf 105015911211163) (lf 105015911211163)) (lf 1925349) (lf 3187075)) (node (node (lf 3422724115) (lf 100067638165556) (lf 3422724115) (lf 3422724115)) (node (lf 13490512007) (lf 1098971775351734292) (lf 13490512007) (lf 13490512007)) (lf 138554371817700) (lf 16913031292)) (node (node (lf 106113677910169) (lf 954868686333313078) (lf 106113677910169) (lf 106113677910169)) (node (lf 8781650092566125297862) (lf 8707628904894762926116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523833403) (lf 918833289694380084)) (node (node (lf 92484965266054652776169490) (lf 14161510560) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1630359) (lf 1062957276816310340) (lf 1630359) (lf 1630359)) (lf 3391773) (lf 927847086555775000)))) (node (node (node (node (lf 1138823) (lf 109962437656604) (lf 1138823) (lf 1138823)) (node (lf 31339638464533) (lf 950373881993625642) (lf 31339638464533) (lf 31339638464533)) (lf 614427) (lf 3359035)) (node (node (lf 10403029131) (lf 9297978755151535980574) (lf 10403029131) (lf 10403029131)) (node (lf 34638576148511) (lf 6567806579146423091212) (lf 34638576148511) (lf 34638576148511)) (lf 6778560549) (lf 123158389719136)) (node (node (lf 10671546503) (lf 123157785346106) (lf 10671546503) (lf 10671546503)) (node (lf 1663051) (lf 90170691354660) (lf 1663051) (lf 1663051)) (lf 893033) (lf 139650862964862)) (node (node (lf 10773348927598900822020) (lf 1144024269400817736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 123709085573265) (lf 936852087726800934) (lf 123709085573265) (lf 123709085573265)) (lf 16980549853) (lf 1144052853481914492))) (node (node (node (lf 4630683653) (lf 1135006070465789980) (lf 4630683653) (lf 4630683653)) (node (lf 34638441930791) (lf 129757338894444) (lf 34638441930791) (lf 34638441930791)) (lf 2056347) (lf 3457359)) (node (node (lf 112159649513604) (lf 9372080983420424912926) (lf 112159649513604) (lf 112159649513604)) (node (lf 1144019321196298398) (lf 936852085981970444) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 16040911047) (lf 116561319460892)) (node (node (lf 2080612379) (lf 123159127523406) (lf 2080612379) (lf 2080612379)) (node (lf 114912724082885) (lf 1062942981286101034) (lf 114912724082885) (lf 114912724082885)) (lf 16980549845) (lf 1179676)) (node (node (lf 1035920284480454790) (lf 14966587475) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12544182333624451366932) (lf 7674728333653995716650) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17114718399) (lf 900812294651969560))) (node (node (node (lf 13355786375) (lf 1144024264971190300) (lf 13355786375) (lf 13355786375)) (node (lf 34638576115755) (lf 846770197561163784) (lf 34638576115755) (lf 34638576115755)) (lf 1843297) (lf 3539297)) (node (node (lf 114908697059469) (lf 1144016571208810554) (lf 114908697059469) (lf 114908697059469)) (node (lf 117111747322053) (lf 134151156957204) (lf 117111747322053) (lf 117111747322053)) (lf 16040943787) (lf 12080930868)) (node (node (lf 10551960982613777399830) (lf 1008911881727639604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8707854109071898132676) (lf 130854501482606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114783975) (lf 12080775220)) (node (node (lf 1053944578863022218) (lf 116009482878996) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038938879508502) (lf 129754989428792) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3211529) (lf 8264952076524132401176))) (node (node (node (lf 110511187370119) (lf 112160789856286) (lf 110511187370119) (lf 110511187370119)) (node (lf 7010609527555859234970) (lf 76969572204556) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1925351) (lf 3416479)) (node (node (lf 29139004497941) (lf 116560312827956) (lf 29139004497941) (lf 29139004497941)) (node (lf 8486430125394151096454) (lf 1098976173398310932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 138554371768524) (lf 105565331415094)) (node (node (lf 123708011454623) (lf 9298077847537477845046) (lf 123708011454623) (lf 123708011454623)) (node (lf 8781650092016033906830) (lf 8707664933691781955620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980598971) (lf 105565331259446)) (node (node (lf 100617462112403) (lf 950352990869733412) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288981) (lf 1071971073140834384) (lf 6510288981) (lf 6510288981)) (lf 3522845) (lf 7600959361861928157208)))) (node (node (node (node (lf 1335435) (lf 12080021532) (lf 1335435) (lf 1335435)) (node (lf 103915996995749) (lf 1098994318964588586) (lf 103915996995749) (lf 103915996995749)) (lf 1810643) (lf 3547567)) (node (node (lf 11476787339) (lf 9371783745845017919518) (lf 11476787339) (lf 11476787339)) (node (lf 106115691405495) (lf 7231889365801174908940) (lf 106115691405495) (lf 106115691405495)) (lf 16443613413) (lf 13087473688)) (node (node (lf 1253401) (lf 13691781196) (lf 1253401) (lf 1253401)) (node (lf 13758980235) (lf 1044925284241702948) (lf 13758980235) (lf 13758980235)) (lf 8255348851) (lf 1144024269602144328)) (node (node (lf 1026919682362613922) (lf 1008919579114340430) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 123709085524113) (lf 9002812842170206535722) (lf 123709085524113) (lf 123709085524113)) (lf 16980353213) (lf 819738698689249304))) (node (node (node (lf 13221568645) (lf 918834384642424860) (lf 13221568645) (lf 13221568645)) (node (lf 105015642742935) (lf 134155385405556) (lf 105015642742935) (lf 105015642742935)) (lf 16980386013) (lf 3359063)) (node (node (lf 1216014781350232070) (lf 13825802318) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12953559201) (lf 1098981672567603212) (lf 12953559201) (lf 12953559201)) (lf 1621353597059760200) (lf 10940039198)) (node (node (lf 10671579275) (lf 138552693194836) (lf 10671579275) (lf 10671579275)) (node (lf 112713566560397) (lf 936846589766008882) (lf 112713566560397) (lf 112713566560397)) (lf 16443416757) (lf 123154966773788)) (node (node (lf 128104447402121) (lf 950373879711924232) (lf 128104447402121) (lf 128104447402121)) (node (lf 990910679573217476) (lf 9003074050948594499626) (lf 990910679573217476) (lf 990910679573217476)) (lf 2089185) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 1135030259721961500) (lf 11208417415) (lf 11208417415)) (node (lf 105016045559979) (lf 882808890184990728) (lf 105016045559979) (lf 105016045559979)) (lf 193520556818512) (lf 3457393)) (node (node (lf 114908697043081) (lf 1008916278968844360) (lf 114908697043081) (lf 114908697043081)) (node (lf 7822338331541218279556) (lf 103365099159572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941613) (lf 1597632)) (node (node (lf 87421577519247) (lf 9371864822732938641460) (lf 87421577519247) (lf 87421577519247)) (node (lf 8707854107422429315212) (lf 1062977066146562152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023657) (lf 13422952520)) (node (node (lf 2885984269) (lf 14966816788) (lf 2885984269) (lf 2885984269)) (node (lf 2023641) (lf 1062963868517138488) (lf 2023641) (lf 2023641)) (lf 3162383) (lf 8264961083723387158552))) (node (node (node (lf 92919001325701) (lf 138549069316126) (lf 92919001325701) (lf 92919001325701)) (node (lf 9224218816401005428890) (lf 738678309214519308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1925315) (lf 3359103)) (node (node (lf 83418980840614172431630340) (lf 102266795671606) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 44535120437257) (lf 104466221613076) (lf 44535120437257) (lf 44535120437257)) (lf 140203773452495) (lf 1008906383028650038)) (node (node (lf 1008894837821472912) (lf 9371954895824997842998) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 53331750412361) (lf 1098968476816965668) (lf 53331750412361) (lf 53331750412361)) (lf 16846315707) (lf 1144016569598197818)) (node (node (lf 133603213631667) (lf 122608164306980) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288921) (lf 1099008064067895404) (lf 6510288921) (lf 6510288921)) (lf 3522847) (lf 9371864807339775852568))))) (node (node (node (node (node (lf 155659) (lf 837756396002066460) (lf 155659) (lf 155659)) (node (lf 1482805) (lf 950352991003951142) (lf 1482805) (lf 1482805)) (lf 15101272265) (lf 3162407)) (node (node (lf 110512261243017) (lf 7379508364282998194206) (lf 110512261243017) (lf 110512261243017)) (node (lf 139101174472885) (lf 6272631652368769122316) (lf 139101174472885) (lf 139101174472885)) (lf 7047258181) (lf 3539327)) (node (node (lf 3691241495) (lf 123157516910646) (lf 3691241495) (lf 3691241495)) (node (lf 128106595131529) (lf 1071971067906097172) (lf 128106595131529) (lf 128106595131529)) (lf 139654017630414) (lf 1144016570873266234)) (node (node (lf 319523) (lf 9298077849736501100602) (lf 319523) (lf 319523)) (node (lf 6510223437) (lf 1062952877159186468) (lf 6510223437) (lf 6510223437)) (lf 208915598884972) (lf 139650862809214))) (node (node (node (lf 872488965) (lf 13825064988) (lf 872488965) (lf 872488965)) (node (lf 1098981675319574692) (lf 122608701374532) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 2056415) (lf 3342661)) (node (node (lf 1155085) (lf 1135012669817847838) (lf 1155085) (lf 1155085)) (node (lf 140200551866551) (lf 8707664920497642422284) (lf 140200551866551) (lf 140200551866551)) (lf 15369543845) (lf 1597468)) (node (node (lf 87971199107208) (lf 17047224446) (lf 87971199107208) (lf 87971199107208)) (node (lf 42336231399437) (lf 1062940782262845478) (lf 42336231399437) (lf 42336231399437)) (lf 68727329169461) (lf 1144052856904466556)) (node (node (lf 1324087979878400006) (lf 1144030866470584404) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 696403) (lf 855787294702420010) (lf 696403) (lf 696403)) (lf 14093884496544902529118) (lf 86871619387416))) (node (node (node (lf 1006706695) (lf 112163071557660) (lf 1006706695) (lf 1006706695)) (node (lf 1107986125593821334) (lf 936823494652624904) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 778319) (lf 3318163)) (node (node (lf 113810124972175) (lf 1144013272673927220) (lf 113810124972175) (lf 113810124972175)) (node (lf 1630403) (lf 90170691190804) (lf 1630403) (lf 1630403)) (lf 15638012073) (lf 107215269904414)) (node (node (lf 1279038238836817932) (lf 6863008549512073887796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130306960662733) (lf 114359947362360) (lf 130306960662733) (lf 130306960662733)) (lf 8523800631) (lf 105563720646686)) (node (node (lf 127554691580040) (lf 116007872430092) (lf 127554691580040) (lf 127554691580040)) (node (lf 729159) (lf 1098981675117740082) (lf 729159) (lf 729159)) (lf 139654889996480) (lf 123155503644696))) (node (node (node (lf 1188989884648439812) (lf 1008898686111711262) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916399583387) (lf 7674728314962298044424) (lf 103916399583387) (lf 103916399583387)) (lf 843877) (lf 3309941)) (node (node (lf 936836693155233932) (lf 1135030262674980960) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 98531217785703672605851654) (lf 103365501861908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104127639757) (lf 15033720928)) (node (node (lf 8191210140627843072142) (lf 900825490804768822) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100949364644900102929432590) (lf 765702100364902436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056315) (lf 17046831230)) (node (node (lf 7315169293) (lf 116009886548010) (lf 7315169293) (lf 7315169293)) (node (lf 2023647) (lf 1062953978281427006) (lf 2023647) (lf 2023647)) (lf 3408153) (lf 9297996766251510611992)))) (node (node (node (node (lf 1204357) (lf 100066832859164) (lf 1204357) (lf 1204357)) (node (lf 29140480991253) (lf 122608164356138) (lf 29140480991253) (lf 29140480991253)) (lf 14564270233) (lf 3522871)) (node (node (lf 1138699) (lf 864791194616905758) (lf 1138699) (lf 1138699)) (node (lf 138551150198964) (lf 7010501415318493364236) (lf 138551150198964) (lf 138551150198964)) (lf 7315693605) (lf 107214598701110)) (node (node (lf 12282175639) (lf 109963645616186) (lf 12282175639) (lf 12282175639)) (node (lf 8560262138234951729288) (lf 1099008059235991572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 909417) (lf 116561320345684)) (node (node (lf 1400995) (lf 927851487286640712) (lf 1400995) (lf 1400995)) (node (lf 114912858316945) (lf 9003074047650059616292) (lf 114912858316945) (lf 114912858316945)) (lf 16980598973) (lf 1144026465202847820))) (node (node (node (lf 1409392645) (lf 17046683676) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 127558315638888) (lf 1499191) (lf 1499191)) (lf 1728667) (lf 3490125)) (node (node (lf 112709673787525) (lf 9371864810638310735902) (lf 112709673787525) (lf 112709673787525)) (node (lf 1144019871287689398) (lf 1098955282677432332) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 16577798375) (lf 109964249595932)) (node (node (lf 972865490711134344) (lf 116561923440716) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12249124497688531386436) (lf 882798996190953514) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16443662549) (lf 1008889889079164952)) (node (node (lf 100616656707719) (lf 9298167931624653324364) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728659) (lf 1062952877561839658) (lf 1728659) (lf 1728659)) (lf 17114816751) (lf 9297870665461944008728))) (node (node (node (lf 9597689991) (lf 139650862661660) (lf 9597689991) (lf 9597689991)) (node (lf 1405154423445291032) (lf 1062937482117349384) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1827023) (lf 3473761)) (node (node (lf 927828394321764486) (lf 1135007172930797622) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97926681079912863791333380) (lf 12617777172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726091) (lf 1135014319085289502)) (node (node (lf 156132597465100) (lf 9371765743541136310324) (lf 156132597465100) (lf 156132597465100)) (node (lf 121509793800333) (lf 114361827065936) (lf 121509793800333) (lf 121509793800333)) (lf 2023607) (lf 12886278288)) (node (node (lf 128655344099490) (lf 1098994316951322636) (lf 128655344099490) (lf 128655344099490)) (node (lf 679959) (lf 9003074055346641010738) (lf 679959) (lf 679959)) (lf 3318163) (lf 864790094702608408))) (node (node (node (lf 84122371432583) (lf 102265185058846) (lf 84122371432583) (lf 84122371432583)) (node (lf 138001528610987) (lf 738667307118788620) (lf 138001528610987) (lf 138001528610987)) (lf 1990885) (lf 3219847)) (node (node (lf 12013756563) (lf 102266661453876) (lf 12013756563) (lf 12013756563)) (node (lf 15503843527) (lf 97860293378068) (lf 15503843527) (lf 15503843527)) (lf 130307833233612) (lf 17047249022)) (node (node (lf 123705863954585) (lf 1008911881861857334) (lf 123705863954585) (lf 123705863954585)) (node (lf 8191291231262545068174) (lf 9002776810074652622884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114833147) (lf 1008905282241953844)) (node (node (lf 92487031301390908245950482) (lf 14966816928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023575) (lf 1071964476071067716) (lf 2023575) (lf 2023575)) (lf 3440925) (lf 954868684320047128)))) (node (node (node (node (lf 1204359) (lf 123156577386524) (lf 1204359) (lf 1204359)) (node (lf 64325255864357) (lf 1044951123436044330) (lf 64325255864357) (lf 64325255864357)) (lf 1007643) (lf 3391803)) (node (node (lf 11476770955) (lf 864793393640194078) (lf 11476770955) (lf 11476770955)) (node (lf 69823216705591) (lf 765688906225369100) (lf 69823216705591) (lf 69823216705591)) (lf 15906709733) (lf 139651064135806)) (node (node (lf 12282224791) (lf 138550948364346) (lf 12282224791) (lf 12282224791)) (node (lf 5302231115) (lf 103365100175396) (lf 5302231115) (lf 5302231115)) (lf 893009) (lf 139651064529022)) (node (node (lf 99517145063557) (lf 927853686309896268) (lf 99517145063557) (lf 99517145063557)) (node (lf 123709085556937) (lf 1062952877293404198) (lf 123709085556937) (lf 123709085556937)) (lf 16980549821) (lf 711652306021744664))) (node (node (node (lf 4630814725) (lf 1144013269854748700) (lf 4630814725) (lf 4630814725)) (node (lf 65425170178103) (lf 130856045215854) (lf 65425170178103) (lf 65425170178103)) (lf 9224371956932425629850) (lf 3391829)) (node (node (lf 112159850864772) (lf 12215189558) (lf 112159850864772) (lf 112159850864772)) (node (lf 106115691421857) (lf 1044938477039058956) (lf 106115691421857) (lf 106115691421857)) (lf 16040911015) (lf 138551552344092)) (node (node (lf 3959660571) (lf 138552290541646) (lf 3959660571) (lf 3959660571)) (node (lf 130306155323595) (lf 1098971778305130538) (lf 130306155323595) (lf 130306155323595)) (lf 16980549813) (lf 98965710602268)) (node (node (lf 1035927981061849222) (lf 950352988990685192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544308436063486623764) (lf 8560172049193664806954) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9408965512754617893054) (lf 954855490180513816))) (node (node (node (lf 10134610055) (lf 1144026463994478620) (lf 10134610055) (lf 10134610055)) (node (lf 11585104751532957909018) (lf 7674611221371986198536) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1585320401457315920) (lf 3342697)) (node (node (lf 88520417992841) (lf 123158188589152) (lf 88520417992841) (lf 88520417992841)) (node (lf 125908377215173) (lf 765702099425329172) (lf 125908377215173) (lf 125908377215173)) (lf 16846250155) (lf 13087719478)) (node (node (lf 10551960982613777399822) (lf 1135012671294242868) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8117504253868195217548) (lf 936853186835775550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114783927) (lf 12214992950)) (node (node (lf 352293) (lf 122606552645652) (lf 352293) (lf 352293)) (node (lf 1777875) (lf 130854501072952) (lf 1777875) (lf 1777875)) (lf 3260681) (lf 9297969744653746339864))) (node (node (node (lf 110512261111943) (lf 113260301500446) (lf 110512261111943) (lf 110512261111943)) (node (lf 9224227824150620029098) (lf 103363488415756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1990887) (lf 3441021)) (node (node (lf 46731190542357) (lf 123157382692916) (lf 46731190542357) (lf 46731190542357)) (node (lf 1646665) (lf 12616925204) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 107215270101046)) (node (node (lf 106113677861009) (lf 9371864823832450269238) (lf 106113677861009) (lf 106113677861009)) (node (lf 1712209) (lf 9002812838871671652388) (lf 1712209) (lf 1712209)) (lf 17114816755) (lf 1008906381753581622)) (node (node (lf 133602945179827) (lf 950357388916310052) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973385289) (lf 1062977068025610344) (lf 5973385289) (lf 5973385289)) (lf 3359007) (lf 9371846792941266337816)))) (node (node (node (node (lf 1597579) (lf 12214255644) (lf 1597579) (lf 1597579)) (node (lf 134702859460787) (lf 1062965522482430002) (lf 134702859460787) (lf 134702859460787)) (lf 1810635) (lf 3178821)) (node (node (lf 13624270987) (lf 900825489194156062) (lf 13624270987) (lf 13624270987)) (node (lf 106115691405471) (lf 8707628891700623392780) (lf 106115691405471) (lf 106115691405471)) (lf 15906676933) (lf 107215269855256)) (node (node (lf 31337759285257) (lf 13825998926) (lf 31337759285257) (lf 31337759285257)) (node (lf 15772278987) (lf 1062939682751217700) (lf 15772278987) (lf 15772278987)) (lf 7852679219) (lf 1144026468625399884)) (node (node (lf 1026913085091496068) (lf 1135020368680943694) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1008921229322191048) (lf 103365501976618) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 139104664527037) (lf 105563317043224))) (node (node (node (lf 11074117765) (lf 1135007169977434140) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322663) (lf 1071972723750453328) (lf 135802505322663) (lf 135802505322663)) (lf 14832804045) (lf 3408215)) (node (node (lf 87420906365067) (lf 15033761888) (lf 87420906365067) (lf 87420906365067)) (node (lf 106115624304800) (lf 8707908114877520871436) (lf 106115624304800) (lf 106115624304800)) (lf 15638257833) (lf 13087522846)) (node (node (lf 12550660251) (lf 139652204838996) (lf 12550660251) (lf 12550660251)) (node (lf 130305886871693) (lf 1062947379332612146) (lf 130305886871693) (lf 130305886871693)) (lf 139104664461493) (lf 139647641436188)) (node (node (lf 128104447385737) (lf 1004417075240370184) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098999269854716114) (lf 103366038847538) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2089153) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 1144037459110920220) (lf 13356032135) (lf 13356032135)) (node (lf 105016045559963) (lf 936852085713534984) (lf 105016045559963) (lf 105016045559963)) (lf 15101304993) (lf 3482023)) (node (node (lf 114909770817677) (lf 1135019267558703180) (lf 114909770817677) (lf 114909770817677)) (node (lf 8412634141899923931268) (lf 1062939679260966932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389501005) (lf 13423370312)) (node (node (lf 105014032031887) (lf 9298167918430513791028) (lf 105014032031887) (lf 105014032031887)) (node (lf 8707854109071898083468) (lf 1071984265401319528) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007273) (lf 13691387980)) (node (node (lf 7315218469) (lf 129756532932628) (lf 7315218469) (lf 7315218469)) (node (lf 1777815) (lf 1062977062656868408) (lf 1777815) (lf 1777815)) (lf 3293455) (lf 9371765728147973521432))) (node (node (node (lf 110511187370117) (lf 139648580960286) (lf 110511187370117) (lf 110511187370117)) (node (lf 9224227823600260169882) (lf 765699906978791436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1925283) (lf 3383707)) (node (node (lf 83418980840616371454885892) (lf 12886392886) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 57729259970569) (lf 114361826410516) (lf 57729259970569) (lf 57729259970569)) (lf 1144045712696983758) (lf 1008913531129298998)) (node (node (lf 1008911880453079192) (lf 9372080996614564446262) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5436465225) (lf 855787294299766820) (lf 5436465225) (lf 5436465225)) (lf 16846250171) (lf 109964048859208)) (node (node (lf 8929061901273753084066) (lf 950367284521107492) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101272277) (lf 8707908152260916215888) (lf 15101272277) (lf 15101272277)) (lf 3178789) (lf 9371954879332323426328))))))
set_option maxRecDepth 524288 in
private def p20150 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197c31a4ce581ee048a655c44b053632aa671c5a9193a116a622cc4504f533860f58c1499bf07cc114445787f60e2422b4cdd875a10da66dc4b309913366603802299af15a464a4cd581ea052263fc49b033931a609a8569053205246348c7e99a7114c6694cab8ad232ac6044cd3853e30321dfc441077d187e1d4861e99a33244081865502aa17f630e85fc999f10ec1cd84648cd70ff464881230c9a17a633585e8999b15342a484829957305c64a46738cea19cc2c345f7995617da665c5790aee120a664c3ad0aee148a2f1c3a90bc5331e228857b055216da662c0c706dd330e1d4843f077d33061d483be87770b541dd4cbf892e13b265ec3a9077519463298650948f132c5234cbb826e05222f3c5ed0bcd32e609a810318d6055265bc5310a76120a65ac0f718fb0e9c63e4cb383e609d2658c56b0b0932be0f98278995b1044095423b849a08ea652c449194932ae33f864898ff112463f4ca988a60a84653c11702c5329622d86490cfe31fe2fb867d18fd328e2088c74994304f405f81608c1f18743074c9f992a32763248c9b8cfe19f264cc54f022e325e0f98244992b11242a3829b0b51324e1528117181932461fe845a991f04e42b5844b020e07ac14a82570c2e19d42fc8154991b0ba41884c8b98461612644c6750ce519de33b8639076d321e3258c0a990b18ec32986790b09320e6118c0a98f3104463c46398cd618e2614c3a707ea0edc6148c0a990319cc33a868098ff05541e985a898fb0edc63dc6390cd617bc0a44c7982da31de085812a9847308c3394c75821e04aa639c1f3052117ee32985fa98e330940a445ed8cea17b2637c10f0aae0912636c5690b0931ae0a485f718d319fc2f54c6382163032620c44d1881314621f82d5077929ae04b8c4294d3019c303c6070cda174a533c4d50a010dae2a6836a94b311ec23f80ef0405295e04b80b0948f125c27749bf831e26fa522c4d1137f025c0e945d1846a12ac2e840b7814210da059c0b3001a02da4dec40d07e119a6208812c86bf12dc26a835f036d199e26881ce8c4b056c156461f88720efa306c54f0bc3103426385648ba306140d445c9813a07422d0c6470c49164619f8353086d13d6175831085db0bb401142d185820ecc168436b89720fc219ec5d10cd10b8e26584ec85a7050c0a0802284ef11ec280413180b2074423a81b681ff050413c402f894213b2012c18b004a11b42508a6903ca076c5228c5114ad009652f8a4701fe00940178035148a299c13b8a6903b604c452b427786a20b4a098c18b137a26fc04b8131016903fe523818b01fe29a40f281db148a295c01f8097034602d410e8a59044629ac04b818b137a26fc17183b304ed0b8e1928a690916025c1b5818b137a26fc2e581d504ef299c098c34f067a04c426b843704ce073207fca4706d6062c07f8a45007e068c111821d14d6296413b82d3064a0d4453384910b960752169c03f137a26fc05a84f50b421644603427787620ecc53381f1858a0d4417141d5858212441d982d281ff291c0c581d914ae134407f8a6b0446318c0e840ff8a4a076452b818b09a209dc1b589bd137e03fc0d1821d14b2075453385c903e209a22e4c2c505c613cc62a8441067710041df4269869a0cec21b41f189a2062c13481ce83ab03b428f82c109220ecc2e582d3064a02ac27985810ccd03fe0ec8a5706d6062c006804303aa074c5338a5904a60b0424883b30312147c07681f10c1a17242f0861f01fe02ac1694c678cda1832632c43106b5199e29680ff0b9f173c3334665858a0b8a311c05f07e1172e28f86230b9619942954c47831600fc0cd4a5b8cda181a1b5cc4714b20dac52d4c638316003404b81a3148a12840f28a6886d7082c523405b858e016c1b584b505e9311e6238a4698c316d42804c5f899a133c21b4c5982320922623cc5914ae081c0c58c4708da11bc52f82630406006c0e94c47840e062c0d1800d001e311c101847b03a5075601f8a45001a062c0f28a5f14d2098c0ea4c5d8316129429081a3001e080262dc55f038d316652d821914d6081c0c584a5034600fc0ec8a44989f062c62c819f08d611b46274c59801600340da847503a1315e26881d083db03b40f64c55858a010c25382de98a70b1402184a705c1178e20183c08b9f173c2f14c51812e0742627c1b506bf00540e8435986be107c1ac4c4d8a42080a625c18b0086129c0cf4c4989b2028c0e94c4784c6297a622c09d188713540e84c4188720ffc23244f189e211b427a40cf8cfe17da066c0cd002a033a61fc049095206aa61ec0a3086d027e04f843683ab13440ea4c3b889a101c1ce8464987311341d483ff07e130de26a8502986b135c0e84c338a32145c5ef4c318afe15f42414c2f982205a4189c13d00450c3618983db061930b6207812c9857103c0974c298c9618de33a8636984f0ed40a386390cd617ba612c5ed184719d43254c2186420dd260fc44f05d20c641c5836e86e711341c882e906e530762ba85a28a0f13540ea45058a0e11d42824c1b882204ba60cc5a9182f17ec3298684982b04dc12b4c1389b210da098c27703a609a421b412782620f7c093427784ce02840e9427584ee10d413a4c11822204ec0b44c0f89ce13a42414c0d827e058a605c44507ea116a604c10702a9301e04a8099086d) (ReplayFast.packedGroup 6 0x15a433b4cdf8502337a6e9c4d1005d374607b8dcf826a37366388c909b9730946484123849a048a6e4c09703a1371e6b286489b8b04041224dc385960d5a2fbc5f71815305e60b85ac9b83033c6c040a389b2028c0e84dbf87be0f7414e8c969b7b04e414c856d194936ee01f81a2898b130426284829b73132c2414db78af609e26bbc1391aed13f6313860489f713f427d8482981304d46044d7f89f215a464d8d7f0b5602e414981669b6b04d40aa42f585ea0fc265cc107197136ce2b5863e9b6336946d7cc2508b536b604980b09b5715ec2db4da985d20db26a1c64b0bda32246a14da788260cc26d2c1350291368e33c865108b93686039810d0cd1367e18b863e8a9315242914d9d80820b726cdc3ef0255366625182e09b2f03140114d499a920eda6cac2e1093e0d6a6c9c5f708b1364604081269b1f02040974d8d83fa148a6c5c3db07da04b26c4c5471a89361e26184829b0b129c3324d838c6a193a6c0c295027234e21d0c2e9074135fe64d86310ad213e42d383d106cd35f626584ee9af717b40a34d798c6a1a0c2d64d77853234526bac04105bd35ce2828b609ae303e429383b69adf10c41ae42d7880214e416b8cbc9adb131c26182de997304e465c4d6b8ae210da6b4c5690b4d34061aa80931a0107de2a981f70a45359e20985a69acb033c64d8ce799ce30226b1c13f03e6332413c82750afe17226b0c13f02d134fe0898d3e9abf02746214d5d8a4a33026adc2e906dd356601e82dc9aaf12742b24d55893a13b26a9c31b086d354604980b49a9f040c09a81529a9b116c09a8649019e054a6a5cc9d08b5352631b864b08b5351e08880229a8b15a42d44d439a0616126a0c40d098e19ae335830e9a7f07d40784d3d86320db265cc56d052a306262cc11101e130be24c82de984f06bc62c467f812e02d233ac043094e068a337c1f3048119b626383110cd70fac2b2466786320dba331c4f906c5197e263830c8cb3153c2b24657807a0ef202ac05507e1194e222866a8c8f112c65c45cb841a172a322c453185d190e1d38c268263063c098435f831e199a0f6c18f06bd06260c481ec82af112c0ab41a7830e069a0f7c18903dd06ae0c381aa8353061c0d442cf85820b3a1dbc3a7076d0ee61d383b888bb111422e45a9889216a20a9c44b02a5056622581588b5711242d545a78892169a1b3c44706cd0d8e223836286cb111c1b24195830a06522f9c6530be5190633786628c4319bc31046018cde1802316c65f0c5918a633a86288c5719d4315463f8cfe18fa30ac67f0c29186e30d86568c4f186c31345df8c8e177a2ecc6470bb1184e32c861285cf19b417345dd8cda177220cc645083118fe32084188c53190c20c43d58c7e0f52173c62905cd34ee25481ad830e06b222bc44508ad34e608381558896055269bc3fd08b3111422c4d358036080a1ddc401087e0eea2d6c4490b59333e2268cce98c7114c63141d5806a07522e4c18f0b9129ae0c78a6a989b06446264c5d84423172699c4b7186d30d60c78c349843113c6104507831e141a0d1c18b034506860c581a085c30b141704523875a148a078c3af01e106760c5819c833f062c0cf419b8316066a0dbc18d036d07360c781cc88cb113423241b5831a06d20d9c18d03650f0e1d483c2877b0ea41de43c187520f0216ec2c505b90b7e16282de86df113c1b742f5858e0bd20e7c18f039d074e0c781d283a3063c0e84371889e0dc21b6c44f06d90dd622783748b6f11442db42038322080a102c191040908060c8820083ff06440ff4cf7821e306a0b3c45302cd05862298160981b114c606416388a6058a0b2c45302c933261528cf68aa315446644a45831e2912624c18f189130462298c1082d3114c0b44d3185d60fc2697c2e907260c42696c31906b534ae1cc830a9a53113c17483f09a4f14942b24d258432086c5bc4ca188a63282691c2a5022e0912690c315014e0d6a33bc5270ced347e2938c7c9a3b04d4655462f8cf2194c3174677874e19da68dc49b09913466087812c8cef161407d8676992311146484d17817e030c011445b888a116a68ac44b0206055263fc0f7197515ce0c58c7e8ae315cc2b884829a270e3c1aa4655884610d42d1461d8caa32ec2fac61d0be919f633f84490cfa16a2688c56d08920a5c2a385a89a1f15b4686c1370532329665283cb07923062685c56d052e3382662c45305d20e4c6624cff880a33fa684c0af00450ed61d383b4987705e461d43bf88060efa63ec0fb18f9173607d81488013002432385cc98df0a9c6374d07826a33462258cd099ff150467f4c43831e310a682c143063a10da604c44b0536302231dc6530c7518c633f863098af063c62b4d03882e05221dfc3a9077d0eee1d483ba98a30ea46284d01808202c232ec65f0cb931be0f98c6e86770ea42208541067531162ab8c45198d0efe29a83be99cb0fe46724cff87520efa67ec10b02d604aa67dc0f7029133e62f38122988b15ec153813f188a33da60cc449183133de2298117027e05a267ac13719a9338e18c8436848711142b48ce2848309041f7824299e717cc3298678983330640aa4cf1821e33be202812a99db108421182789927114c6494ca78846106c6534ceb810630aa674c07900de008a30bc6750c2d18f633f863d07a9339e20b8c948c6b)) (q (ReplayFast.packedGroup 6 0xba41904c3d88a215ec61e827a9d7b014c0db465783160892094c65702513236203839119192f4e5e98b429b4f369c2c34ebb89be162275cc46317e52f4e2318bd29d6f074c23681a29d6b0b1c1d583f081e307e40784b7796ee078c0eb8bbc977307940ec8bb881e304240784d9b87ba366a721c191031a091a6d9c3e3075a080c12346b38d02185c12b46ab874e18a2354c6b30d6a008a036c6ab0d52008a035c06b000201b26c7c1391b651b160878d8e8d871b0c36280229ab70e4c6ad4c33872a11941ed83df06de10cc0b04bdb98662f6a091c105024539060888e4285cf086472042c385860b9a756c4511d5938ae04b8e2a9d6702740e64d7187f235c21b1c10b06c53a361ff8e8c8aa307ec2a84db181f636c2752c2570c32185c2fd86811d493a460f98199032e3a421b1c16d19a50b961be82e506c53ac668f84170ced3abe09f84530aea110c21b4ce982d6042c0978ca119d136c61fa8db09d5b0eac16384110a960fc231ac56d0c690ede29383b69bc7378c33c4eab87fe10e465e4afb859211f41638479072a2bea600c3991d412ffe5ff850d18012bee280836c95c32b6457d820915c13aa628083749d4f13e43774ea5827216a614c85a907a70f4c0aa426d84da10da751c1d703c62e8a74dc5571d353a8616282c70106103c1854aad955a076c54b4bc39786392265ac13719693a7e20183bc9d3b10441d582c70a9e3a6e08783f09d33042c6564e979a6e309467a4e95822e0922749cacb04222b1a748c241035e06c41698c3104f10c86060832106dd3a3621c83bc9b0f12fc6c34cb587f232d264ecc91193a3442739c41719a139be7238e77012e315c7454e479d1a283a0f8c041093e07c24fece4713fa391c73b81d71d1630fc5074e479ce627bc7378e469d1f11f40e84a3d868631524eec9dd147a0ecc5134e739ce63a3c0cf4e73894a126c7394e8f8076391c4f746eb8dd61bb42414c3f812e315a0c3c187187d022602980889d1b075c4fe4011802202d2745ca3503c627f2744c03f1c493a1e236819e9d0b0fd46e349e993d22792741c097039927a60eb89e89d03126c01f819e9cff166c2e34e7d896606ca73dc2230ac939be22684531cde060273cc55f045539d624d8e749cef272c0f089fc9ceb06fc7384e7387ce0f642b24e718076067a737c08102fd39b630185d900c939ae23a84ee9cd30c5c2b486348e0b114422987050e2e0a6436342cd914a0b3444f4e67928a13e449b4e6589f2209a731c805105e36f44104caf8852109c6574e6180a606d272fc0531cbb12cc0da48bd889e114446084f91179396e02380649973151c65c4e5988360f641108cc09caf0a6c14b88969a1b15ac68641ab809206aa72ac053096e06d2729c049035912ae02681ab895606aa728c04d095206aa727c135028d39363248e489c9713e42d54e2f8a7a38ba724c3f508b1391e226845302fe0fa41ec812c9c8b113c22885049c87304415d81609c8308545c44e3f98aa0b7c01e81c89c7b189c2ed4e3b881605e46674e399c7208541058b749c732dec1078bc089d7132c2754e378806110429a8cbc9ad7110c6b54307860e126401e82e09c5f10446618e2f078119ae206866a9c6b0fec1be84589b0701642aa4683822e0a840b881668c6b0e0427c83c70b4e0f241e884591b060d8a1e3c6830d0a18d43288363078e11626bcc4f90cc6151c6bc4e3387f60e2433e4e3189861592717c54f021e15940968bdd807a126418382de97b72f7428a8bda9c5b134425084ee96bf2d8428a8b5e9c5700fc05a4e2981b603841ab4e27975a075c5c24e258942067a68bc4a5033933e65c181e115692f0e612814a96ef2dbc0ed8b8e80fb01f4039802296e3372c67a4af587fa33e2577cc071a2e02c256ccaef15ea2ddc10c8ad895eb085c10a8af495df2f0c577821b16e12a260ec81d715112d9654a81e116c9388e250819c9c4302ac0a64e1f85460c4a70ec38708b1386e02183bc9c3311e423e85028aab06dc2aa84b70b6d371e6e3845a92b71384271895a9af735ec2fc4e179a3a1ea230fc3ff0c3d381e210842304f5305e14d8c17181119166088e0702d2191421982f106dd381e1f6811506de0c840114c518802314268bc04107790c4e7038d171c0e059c0b281150625385603d80710045384e01f8dea9c230e0433e4e0f8ada19f2706c43106a9382e14f813f04f134e609f81648bef17dc69c40c585e203141b74e098a8e090a703c13b0222058a614c527185113f627e82ce98b304ec62c4e058222334a701c1031bb933e607a8cf89c0304ec21b4cf999f233d26ffc31706c9351e08a8d468cc70e1418b82e50cc5342e68586170d0234426fec4dd0b0d37ee09a8d149bf3137c2b58586990b07ac14a8bc4876f32141db4df789ca161a6f9cdf303ae078454c4df39be62da26fac1d703c62eba6f9c1d9151937c60eb81e1154137be25281a28b5b16b4436829911f916b614b829b10dd12c62a385ad193a1162257c4b1095e0fc26f6c5470cfb19f422c4deb8942068a6f4c45308a20ad26f3c2cd0769379614d89049bc7194422c4c3584f230d413a4de1801a0742307c60f0d0d377e09b814a9bbb03d4329412381ea048a33ec67d0c91321e2f68c869bb712cc0db4dd9991217e26ebc03f016104c604e81309ac70a841408d629bab) (q (ReplayFast.packedGroup 6 0x122c1d9852d0c4e176c595811f0b9601ac59482ff043a2ccc7c9c49b1b7514b601481e3162213747bf8e0f007e2cb47c08b3709160b440ea82ff09ca2ccc24d81a31656081c10e811f0a5a2ca27c8c1e316223e3e73a8f8d8a2a2cca7c5c01501613e267bf8e0e9f0f2cb40ee8b169f0b11ec2a14a7f9f0a29fc0eb8a7c9f0b07840ec8b109f072a0c0ec8b2c9f03088c6f74f7f83ca076459a4e0f950a076c53f4c1b8102306a698cc4b078118be02183c28c5b34c472445f187ea151c70743b581ee0ed2209c62f0b0d0e462f885f50c5a19ec2c3858908260e427bec171057d3dee77384171bed3de629e8f20828f03dc0a34f77888210da7baccf318d93dce2088cfc9ee314f47ac4f6f8076049a7b6c081025904ae085812a9de706440c68240800f04fc2bd82a904f5000e0038003046607bc23481ac9d5b10fc16a83549d3704246564df59d5a1c5a66cc29d057d155662484d1016e074a0e2c555038932662288e9a84ab11ac77941418926050211cc255047223f2156c10f02160ab24dec10919b10a961528c98899313242a789bc96d337d45c381db16d13dae06386829a4b04f40b04bd995ee34945ec4531890630c429881fb0a913da62a782449ecf043c1224edf88763b7a7b2cc811bf13a962b6813905323a927b1c2bd1599373607a8dcc8d6707ac3598d10982b15ac60a4f61996207a4292822a9e33354c2414ec3871a3c62095c16f081604aa64bc54f192d35d602f81b49a630d9c3244bc78b521922590c3e507ae04b2200cec3078633041a884011ae9126624c82e08a57083c1098b20881f043c2078d30867b0cf42954b89978e2b745c4821316e52f1e5e38af104222c125e3c21b041e2f1a7afc51f03dd3d76249821b006606526cfc489032935e61198d9e98670a6c6bc466382760582319c4df0ad2198c33986328b9f0e54619452d81da0ecc28f80fd0b9e14b21d0cf5d07420e927aec40d08120e9218fc31f06e931f62938c7c9eb7062c0c681c09ca705dc71ec083024d367e52d8c671ca611a40f74487890e0bfc0358e3d059d068601d849b034104a620281288c43011c0138066830f121c0c382cf0c421822546cd9f1519360e09f857b198e357c13d41158aaa360c08a81689eb310146604e91853a3a427abc4d703a50d9e3188c9b06cd3d5626884cd04f503261b6837105e203227a9ce9f0a85023602981b901192b6e56d821316f9367e0f181e115712a365468b8696332c8456383b316310bd61b582f49acf135c0e74c2b821605b46154447888e367a646c3a9075a150a1e8c4c7010e32321b3c36706ca0f446b34c33818e30cc0b9841f08460dbc1f681609ea3003c006826303a611ec1014c7d826e31f27a7c5250b11172626885c89e9b05dc3624f4b82320912323c0f70c8d1bd637a8e43821e153c7214f498c963d1e6448f1085b314e416c4c3382e630ca6c6c5531b19379e1fb8de69c8304ec7204e9183163a42577c3a915dd3be677c83569e8b0c6c26d4f4384423d0629085428b5304e464d80cf0ada16a279fc4b714cd30660838c188613359479b42eb85d60c2279ec38108b93cee2528542951b07945464f398a4e3b8a79bc64908b93cd626884ec9e67096c1244f31893a150a797cdef05b2068a796c57d0afe361c618854d0ac93cae2b485869e530ebc1d6820099b706ec66d4f2780c63502792c2ef06dd3b0618c8ec0931f0e244c74f2387fa371a60cc54718313c862018cc286430e4c1904f1f863a02923bfc3890efd3c765fe81db17653c6e0398d188caf064432b407580ea30b278cc31906e13c5e2b5845b1e2b308c2c34f13875e0eb41024f118ad63c3e27085869daf138476b4ce3889e338a16dc2db07793c3618c838b1b5133762418c3119b9393e6d78e4e931f0e044c74cd987ca043466c4f0b85de0fc2784c0f71b493c1e60380b48d570c9c3554f0599820f0c2008c54835f06bc0304f03894e0b820fbc1f7181e168a125c191031a092a780c5250c3d1f961dd87e49dff17b46d24efd995625a277dc49f093a32f277cc49f09d93bde2728ee719e6161a333c38f0ccd3bd614a8cd09de711d42764ef189c23b5c22b4eef89ba07945564eed8cf23bae3288456809f013c011414180560652078c14101e136566ca83569b3b0d146ce4ee987363102773c0ab02953a1e01f80971d0e074216cc2d907853b9618c838f06b53b5e76b864a9dc713842c44ee18296369e2f885f50c5a19ec6d34edf871a119276ec39d18810cbe2c38413065d016e02d83f09db7207476cc0f70f7534c62ac8d309d57155c1538daa9bb3021c616453f8a7e14cc24144079bb23602199c62f06650e46755833285d3101c174839106150bb616382ec9daf32242c44ed589ba1622755c2cb0a4a3aaa769c39518810ede07c83b69da315a42b589849d9f14941144a69830e01245344ecb9d96174a5bccb79177e083c57b4ea988f20b1c23e82c91d513b364ad8b5c9b0b010c6c24a51823e2942617c303185d3b2e52d81a687bb0f741ef82449d7b2d24527cad1023e293a5f1c2410492044c1014bdf97be143c5f1466583863af40e444a3894601043324ec984122bca763c56b0ad2262a762c3d9086d3b0e24e849f0785363e2258d8e9b2f0de422c40c18182365a760c2f106e93afe15a82be87430c3c1d0830c8643) (ReplayFast.packedGroup 6 0x1a5e23e84790d2e152c2818cc68d2f05c422a82c907563abc2e3462d81ea18b4379469587662c022a2c5450b4d1a3e2f98cba8d17372c63f46898ad626d231acc811e550df60b98ee8862f170c36740cb8196392c371831706fa1a8c39286b9070234dc74b864b0de617b465d862d858a03dc704872086fb16fc1be43a395c22b64106821115b50df618b871701961a7c72587110dc61ab41be870b081a324432585ed19120e8c2dc871287470b1465d8cb101ee14941e0870e86fb0b141be83a31d2e100c70086f0862f032c72586e30ada0c5c388869f07fa18d4363862d0d2a1bda316c4530e22045c6bc8e0f081a1c2c1be86ad07471c3c09b80f718e234da18bc69706f218d418b85a51c961b8c23e847909fe18b4347868b0d12045c6bc8453070213e4707840d0ec20e8c07b8b068c5b1afc36b8453022e1a0c70780b9070213e431686e48d2f0c5c1bc86e30ada0ff434ac547052e384231ac317053204e468a85fd0d0e2b4c37143178d3a032e18b86350d2a08ec0654695862e1a2c3588e4b062e1a543448d0f0d2d1ac62df86348d272a6c5b581d9151d18d618b86928197007c00c816d0216032c0b343cf9b2636d21e3c21516710de672586e8862f0de418b8e4b0e0a1c921bcc3cf1c310c5e1e786710c92392c371837902ee104436684570c6a0f1c18b86b1021e35e467586c91a1e1aba358c6f918021bea1e3cd110702392427c8457078e0c5c38686b50d623144357470d9a1e3c443868083180230ac2e188ac8e1b0b1438c8e370e351b362e18f110e450f3e72584110dc6326c1e787050e4a344456986ff053235e436647058dc6392c2df8378879f1b8c1e78c9b0822344456982990dae35e435f43cf9c961b8c1bc83cf180216fc38e8e350c9632242e18f110e4d0f3e72586e306f2170c2df83810e3e1c9c70d86b9026e111c6fc83c51bc50de638883790e260f3c3858c010e1a0c5c31a85b90e2d0f3e38882c506f21c4c71b8705019e326c58883cf0d8d2c462088d7902161bdc6888df48e0b1c441be8e4d0e1d0f3e6c08dbd0dee043c6fa43798e220de43868c010e160fec1be86ad16221b1c1e78d930e092c462b584111bd91c166c08ca30ded0f3e0b584590d8e19240678d810dee043c6868df486f31c4412983170d5a04dc588837902d6365c3638649019e363c6c083cf0dee36d43828e9c962315ac1e289b5888e2c421bcc3790ad610444da86c71bdb35e408586f71bea0a5c6f649b5862e365c32480cf1b1e36044da8e9d0ded397e0b98cce9c97171436e4e1b8ada15ac3934b2f82d62cba70cc6491e7a1b8a569c56d1c951ade27c8ad28d530b140098021003e00643548e370d6d0ede1fc83b69c1f100c2a78eb49c13100c700c53d0781376e2a58e19198d2df629e840507812b8656c8ae10416083c5be41a1837e06826bcc54f08a6045c75a4d43885a109c1f84a9b83c2075c54d4c73888232f2622c0df016530be055878e978702ac5e14af598be32fa0a0c21702812a2e64880f51a85147e2528f42854708741318eb684770aec57a85c5053e0a8415182930476241c48a89430a8e2a2c6a2423b84760a8c3b382a1053e08ec3ac851f0ead2bd611d85c30ec92a5e2e1894495173d1c34046b39516075c54b451f993a3a643954243993a1f2211dc23b053e171448a82a1120e0a8c4a18243079b34443408c890ada3c3a121c23b0b8a170c4a0423b879a090c7b9829f05460a4c11d87bf0f961eec3598f730f3208ee1e68243053e0a8c28f881d05460a7c12183cd0a3e20bc151829f04860f3428f82930476208228fcc9115ea193464e85e90a3e23ba57ac105123223ec1268af4879b0ae42e182431ee60a7c15183cd0f92245c64e8944879b090c7b9829f05460a4c1e687bf0f963624340861719121e6460a8c1b996207a476743cd85460a7c1e68919120b15ac648864b19123c3a1e6c3fd04860a4c70442438542090c194c5c31211090e1508f730f7a0ff4151890b053e23f42b684450526207c121845b026e0f34324864b0c7e17b46448cbb029632c42c380f70a4a0ca44828f211201304e71c8af8966f07046ed81c896670a0c15f46b3826e15b43594b2f8216306a595c38109f218b211dc54704763442591ccc9027e3aac2bd8b228c1f00340d1423b8c1e04140f5823a8aa7154c0fe8244965314f430f4b23988a357c639827e962319c46fc4a4d85023362524ce1b1bdd0bd631182f48c5f0ebc7004627982609fa2fdc1bd1cbd17961118d168bb7179c09045cb8bce3392296c39906b5147e1fe8122891b17ec6c040cd841a3d7a064c25f04c2164204dc15f01360324066403583b600d2168c345185d03f608f8a4c80d7101465e4035965a078c588851f165e123403582f7006a13747bf8e0f01fa36ea01ac2d1006a2b2228fc1e31622147c7c78a488a3f2cac0f18b111896147c59181bb1f19147e0f18b110086129c0d1820700d60bdc0248ac90052047c03485d3067a2ca410e8b2c867b03b46bc42d184462b2459b833d05a1122e21f862e867b088c59b83b3043a2ca42e58b2a81fb126c7c6406b83c62c4426e8f7f1c1e00fc5968f81166e122c7c88a49159200a40358b2f18aa3c0c1a783b11e5e081c10e8b29165603b428f811f01fa0cf42f2406b83c62c4426e8f7f1c1e00fc5968f81166e)))) (q (q (ReplayFast.packedGroup 6 0x1942e9806901da2824105833c81db0eb41d783e307ca080c799820080d3283400089f5040e087419e8a08809f00044fa849b136e283401f8e81034606ec103821d13b2281c5048029023e0cf402485d300c9011e1d483e107ae0c3c18883451b0900f625285648067180c2d081d4800b12b400240018002282a018c3a9007900ae17f8186800b0eb41d584971b7100064f380050002281c1d480310056014c01c80db13b200cc0f180b314320c941a581f1142a284c24a81950c06168416782f705f6022c0de8a16805700c4002802b136d00f617b82ff0602284c6ce8a14805700ac1d481e3143207c401e8a13142a125417e81950c0616842ec82cf008e0c944e880d30165011e0238066807b0d2c622403183c22712004c3e307ae1592002c21513b1000e2cf84ea800306940008003040e082434e86b5141a096c5044003875206b430185d90006125424784891426286450b81f1060e27144db80310092019408f89d880070004001823314120eb411783af040a096c5064003800627140d685ff18ce296c00289b70092069a002c1a9034e11a4002804d03de27445048191009d000e0d6803d142600dc30185ff18ce296c0008185092628344f382c10b420adc4ec800305ba01a450e4003834a0f8c1f28247141208cc00180ed03120024129804d0c4a274216ec3ad075e096c10f820280d30ea40ea83b306561d840708a14807b00f400083a900d2119c4db8307060a356450b82e1068611ac2368a190a12318450d406980d2271401882dd007b00f4249c9b708cf2764024868285bb181430d86030bb210ac1d4841d08ce285c25484bd05ee365416e446787520c1c24c89b705ee012403340698c0a186c30185d9075201042498a1508ce285c1838499136e0bdc015804900d22762249c04107520b441a28a1705ba12a417b84bc88cf0ea40f88513143106b623381ac80030004233c493091228742af8a1680030004304860107c60f940d282490d3a06b60ca803313b100061f183e5034a092434e8a11046a0ea42e88c670bfe000469d81ad142e119c0ca80370056284c18389b680030ea40008049032a367c4db8495142e0c1c50946a7809a069a34ec20704123ca450445d1942208d40d48a0d142208d423485d1141207bc00281a68ba312a450b8a110ba2286c11a83e307ca069412483ad075e06441028201043e0a144ec8a1d0d8e3d7450c86030b42069c1d4804d009227444db8307009e284c4e2832d03a9013e01c83ab075e024c027468d87ae3b12341c02b042a047c73681948ca7182c2ef80bc8b773bbc55681d917450b9e17381e103ca07645b642e785ce2a440eb8a9e85cf076c0f18a8681370db404d82e689d71274646436988d611b428042e7889e0f841b4843684df2f641738add042e2c12136c26f04d912062e3855f0b4511c635981e103b22d9a11cc13f1b6d006632980190d761a3200cc6dd0d1a1ba400982c900321afc11c83931ab63a8405c869d07fa040c6a686a68473006435f868d08f211f4374801305920b1c36f83fb0b7e140436086ef06da036411c8dc71b7a1b5c36c829d166508e623c847d0dd21b7c009868d058e0b242df850106da0e3c37084570c96322437786ed0043137c79540198d1a004c164847d09020084163801f08f211c400c80c702e21a0c11d837506de1b0469c81b7040a0e3c2dd81d30dda13ac11c8013071e137c37046cd8552360a365c1711c3d061e0168186890f00b424346c9804e396a1bcc3f506f10ed61fc83b48d6b0ebc35a42a38d860a8a363c4cb197d023601d808c8d8708747a846c19d52004a35dcafb00250b6621f82d883ef110c0fb46b9887e3cba35bc14318791ad61f28db28c4737a40db805d0c451ac62be8d8c80d3047c03446af83c6079453e42db887e0b6a0b1c453086e0f940b146ad88da3e12354ca7514f6083453946a596be14342878b5c878f083c1e3423996b22cfc59a8239164d1a7e14f80c71a711a6e04086688cef0fd433b46998ad23bda342c22107850de607b8d4882af04d40ab401380260de2316c4091cbd0c5e1b38f368027004c3708653062e1b7220dc08318590c5e377848108e211f423c86e31cd2170c37540cb88aa171a009c0130d1901b627c85470b4d004e00980cb0db1004e00983171d3a106c0878411058a0b240368ca2862f1b8c18b86a71e7a192c2f6869f026a1b9467d869c862f18b432980130d4a0c5c342869b0d3e1b2c07b86d30dc611f423c84ff0d6d1a1620886c50d750c5e31680130d0a18b43528013062e05dc34d869f07fa1b2c75880f71a921b042928cde8d0b115416282c902fe104474e810f083601b6714812c8027194c37180130042007c00c86850d5a0e0435c806d0536151c35485690cfa0fec34c46a99d0a1aa2356c6850ca61b8c35686af0e4e170c38b46af8d621abc37b46b19aca192479e46af8b861c02356c685026a194c3778cab0dad1a16329862d0dc6004c010801f00321b4c36185470d8e0c5c27c8d690d0a194464884570d363004364469f858a1a5e21f8e9e8ca716fc36e462d8dc61a5c6ed8c930dae0b241d58eaf0d4e11f4240847908e218b434f86ea8c5b1c5c1b1829f19a61a8c080862d0ca609343798281057d1a7e2a385690dba0d8c34e8c910c92326c75385a68d331abc1fe8c010d31) (ReplayFast.packedGroup 6 0x9fa49ec3e5180d0ce619c8349086d24ee5358a8c918f0ec446349299916116a115c191031608aa461cc891185244e211816091eb04e447348e581f630a2470cc890bda23266818f0e8ccf031c333424b855616e42a5811704962c8a463c0fb0d85230e7b08c14916f137469048798eba2482414c1771945204600c83128d3304d434c47c5886210cc13c47b7991217b47bd477f82e21dfa3cfc1371dcd1dfe15082be8ebb171439247518ce23c3a393ccf31e1d1c9649d8719105117ee2088565025a17ec12447198e32248238dc42108620d5a38cc5bf0e361c6463c88791a1e24fa38dc82912261c6c490403d893600f20eac4111912075238fc0811a311c6e38c871b194605dc3b041d598da14940ea471b8e360d8c43c85c3026a3794652856912790d9e1c083668e331c6438f89208e47152c2db4721815a342238fc7c50e3632443258c89127a1c762b48f0e8e3716fc49f469f82e21a7a38cc5c312411c5e2788a8c8e2719fc546423f85420c4a11ec23d047e0bd2339cc5507790c3e2b48c950ce61a02167c30f059e1e7a388c0c506321c0237ac6f517051c3e4ea89f70426280a386c9f913ae084c502470b95122d92382c471041208342ff47018016005405a46fb8aea09f2052c41f0846029237cc1d917591bde17f822e8deb075c5d546f383ae2cb21b6c2c705920db400946f1955607945ea40ff83f203fa377c5751acd1b9604b86e48b9737840cf401d826a040c2e581468023007400846ed957a07645d946eb941e07644e546e98dd21bac0ec8ab88dd72ebc374c1e503b62a6200dc01b001e02d2372c03901691b8e1d48f768dc3311c0cd803b01c51b7e01a8b488dbb3bcc7b5801306251ace20286b28db303dc58c81d715911b3e01a86cf0daf00d459a46cf83ae2c7a357c6af163e078454246c39db623d235fc1cd1d6602840b046b5852e0a6c44146b3888219d45248c72878711041e1469d807606e40cd46838d062b945d2821317311a0e3418aed04162e72341c219041a2b8a312c1e514e1186e55081e51779183e0ec81db14f1073e0e781cd08da183a2a1c5430d86068a30cc0f51b9d181e5248cbc8c0b0a64323460381de05122e8cea30ba117fe54981d916dd17465b381db16f516c627581db15bd16be0f18e391d92304a2d0c01b001e02c22c2cee7184a365a2bbc21b03ae2b922a1c46d08de34d40e94523894a36ea289c1bb0ae5142601d819a89d72bac0f18ad6897b2be40ed8ae48973171445f41b38366090223bc66f1d5607cc0d9c4b7036509de23b827689532d0c58b8215159d124e33c85f3029d123e1c38750836706cc0da85571e9512365e88b7f042a2bf2034c069116d01e60bb8079024d01d60868074891307ec2914487887e0f0a233c40908c9095e7b28d10827304e443141899bf20e1c6d14139916e22e409c858104ae16fc243856b026a06242334487826a121c65588e8890f04d46c08cab0bf2033c6448649181637e44728f7911c104e62c08257102204e42df8cab1035095e464828d090e204c46881350ad60a546c085f90c2e322460d8256890f230c4648c8f11a1119e65588c688270b7c1e0430585a60c121e9c1771b210eae0058197166d0e0e11d82be86630c64689432d810a350203ec07d024d0c2e2018658860b15ec13f42dd8c3a302a16bc1d10146073c0a184368583073c35b81d084730aa411c42b780ca181c0d5428b88d639aa117c02714d107fe21f8ce283d7100c1f841bd837a0e2449441bd87061d720d6c40d061506a620a841708260cc20c6c5bf0319069e1c38de31bf1063616e82c1060a15dc2b7857b05160cb447885bd035a08bc0ff89230b6207ac64285670cee16c45e285af082210c459d8921034e192c5df845d08b608d41bb83fb1726063444f83811b52228a0c6c18d084206a4208842d08a2042c0b5836b0efe0b5c66541ad8b6216f4478832d0822152c2b7857b05160b741608305026e15dc2bc842d08a21bd415b810f1d3a326465181ad17c605ac09684b9037a332c2928539196219e42f985cd0ec10ade2b3896f0cee25b421881a70c96117422b8377070e259c15b8968867b0fd468f432d8b7a0c1447882dd12462dc43e0430f81f603d43f743058b7e15ec48642dd8b7e208a167c0f910910b1609c8ef4858315bc2df892483130a540c48ce0835b06b465142b79d5a35541dd420382ee043c67541ef8a72187a0dec1bd0ac907562b2812d037b068413741ad8af615dc2ab810f085a114420885bd17c604b40c0836b010239820d4c2c51d3d069e2b38421191235742c241a59df213c20c4c48d0c31061e17a8248830b0f4c6a240ed87c60f94122406991820a6c431404f8b3e3552018c1e51465002624e859309d9000e0ad817e800300044fa80031cea00044fa8a0d00620022023c3e30ac900c61d683a9094a088c2cb85428007282c4db8a0d000227d41f283d713b204b408f804f142e01a400189c5007e011c0188f810fa2086450e400380d200044fa8675136e01a40278a17141a276408f83d707ca04b41f08a13061e121c17f832d0fa2286410c8003143901a6027800113ea28341eb83e31cf5013e4db800113ea28344ec811f07ae0f9409683a9009e271403481bb0f6e03b41118a1d0766312c50940ed800215cc4fa4069940e01240138a0d023e)) (q (ReplayFast.packedGroup 6 0x4a634b867515ba04a40f0835114ed079e03f80bf0b8e07762e288f10b8a07bc07a844d088e10ec1b9839b09260774053814f0bea19ec38e85cc83bb111c4ed81dd0cea1424250835883bb29dc56e81e703ba2b9c2688d5504dd0dce1fb81ef8b8a07bc54d837307a114261ac83570866285a1b9c92501ea2b742b4837287a326ac45484e1026a33542fa867b1e0216220f7c0f5153610e41d4844d0c3e2b740f7844706fa04a457b83d11aaa285c1048a5915e1124e4d38a7d1355111e3a88a7287ef1e1453e876083cf2b7458081e714ed0f4609f8a9b08720ea4226878305b2285c094cadd03c62c0205fc0bf0252170c4784129817e23dc2e28290817f04a42e1812900fe171405f81d58eba29f44a0412f91ce219c4748135025d02fe03f81d5051e02fc09482bd01ea153c20183d1158e19d401e86971b7613c45078a6c87a308240eb8acb04c62b221dccefb142d02fe09485c300fe04a405f875d07f217140ea824d12fa37544bd40bf8252170c03f81290b8a03d405f81d5049a25f44bd88930ad204d43938148871b0794540437383c607842498586817f0a3c03f81290b8a07541268adb12f61bfc37e829f08060af47028d3909c21ddc05f83131c2a0b6c2788a4e83ab04a40ea807e86c713e449a41d581ea3d8a097cf7519a904a649185c1052101fe03f88f703aa04a4097817719460754094812f06c601fc4cf8373165e0e321c8c509024d0dce4698d0b11990d8e0ea812900fe267c097817706c60dcc66c838d87a6219c2e188e71a3a23321b9c129025e07540bb807f133e328c1e9836310ce23341418d1d11cd0b3e270830e83fb05c464941d580fe1d8a035c4050cea2924035412f80fe1f1a094c92300ff171403f40fb89c2138c3fd407f933e01fc2e0829102521e0c2788751025e07540bc80fb12ae3474651894881f70a443c189d703fa269407d8b0083fb04d42b48587061e19e42f9896d12d203ec71041d58f9e0b3c580412f82a20a443c1875109e228c40ea8a93025e07f44c9897083fb04d42b48587061e19c44b5844712d1075609a829109e21d4454d8b870f9e1fc43f580ab0722388410a8bd4825304a471d87c0825304d439681290ed607f43c2412991e21e142b484e11e1e0c3c338877503aa16a43bc407f933e1f042e0812905220e3444288a7114a15a46ea852714d203ec1e483f70ce219e444f8c9b0c76169c1dc84f7059613e445182e907a20dcc786807f0a12354438b438d852210241c689d71c761aec2e784f10ea21f94055878115711f964cc8953125e265c4b485690fca29a21c6c291071a1e0e05984e509e22ae43a8c4e109c626621c6c16f0216102421d8edf08ca0ddc3a841298b8221c41488a9b0872042c0b7812918820e3471d8ca109e202d4546438d86ee0a443c1838d09e202cc546478382de042c3a8c7850f0615a46bf875094e713c458047818022006c67444e581561e02084ccef02120434390439189ca0e424cfc9430b8a249a461c5c511ed1ac66358d4e8b9b170449242d5953e2a6211ec29b183107f62e68760825f05e409741d5889a3a7472181fd052608f4087854f0d62075427b8ae30bf2230c761423d8876153c087840b089a0ea40fe82d904be096c16a8a730479264e71d899902f22a4c76e89931866267a2e6c5271eea1732571c4f9123d2b8607b8f210eb92b6e12688cc94fb0fe47584a698a4e31b23f2cc8100d91ac62a78569021e102c22683a903fa0a4c2d58681191231b429286b114d229f42b241fd8a9e043c61c83a908161134122824903fa0dac02f87e495b301041aa4ad392322dc447d40138026031c3604aad816610fc5774aab998631521b3c4f906cd14ee29d8e309543034c6d6493f8af624fa244c57d091121263ae8848953f101416d42d180820b424dec3e913790c461408e9085db0bb418846c589ca1b1254dc6751d1929ee0fc8c588d8b02ac1c88ee68ce707cc6914559889e1564785412f9dba38ec21c85bd18820ea42e08409089a153c0878cf70d8a29ec09780dd0ce60924159825b0e2d104e790841294f710e41d4844d18762a4c17a47e5881211343f28a7a95330b4c53d4a9382f23b4a548c0850cbd2a1e208853d1ef22df40938d9b150d2a3e009844f1c1d2a2633c865119221e9a199c4e501563bdc6fb841506651f9616d82d28fc7100c1d4810f0a96114415382490e3e27621cbcf210f590bae22e8457070e1f943f1423d847a091a16ac409072e0b541dd852f0abe0bac53d462b880618aa543cbdd0ac929f62578a7b87520b6421f8c311e3129e62a68ccd1862354a539cce30afe30c46668f0a94d3108c66041878a9e100c1d4860d030d18ae29e8cc0865f0e1c22e864b0c56322475d8525065d296e1b78012865f137c19782cb078128766268cc0943714947904a1985ea25ba50bcc5f09d92856201856494230b2c5084a1387be35821dbc569076d284618a8354941f07945684a0d9a3a1ef2505c0ab0f19282600c8022940f0c541b84a059a4e0de24fccdc711d90b7607d82dc93ef153c7b349f58a9e043c2fd49e78a8e305a097c9d9048d01be086806f025d27661f8836b1ae9275e0bc8ca293a331ec6f349cb8d02322438e49c586c202f2461c0b902ad185e30b88c2936f0e3469649b5982208024b7c55705563a5249fc2a9027e) (q (ReplayFast.packedGroup 6 0x15a40d28ef70fd503362e280cd124903ce1fc8cfb01ee176a066c5c508120e6c21d86bb02a2113406687f30226179a066c39b0876112c2b48b290d021f0204dc5c5051900962e085c5004a0a42044c5c51046020e22a85bd025d0096012812b0b8a03cc2de85c5010617044d58983114e32e44b84025804a17142de8926810716f408781dc804b102c044802502f2026c63a8f7302f238ec00e80830b8a053c2d2858111a60b3204dc5c50c51022621c8f70804b17142c0801d089a00940f3846308be0494066854f192e07cc12e8247013602cc41184f10ea2139417389cd0372022204dc2610b8a0a4c2b485a50e3a19c464d85ab09ee25ec7618319013503360b785c50199079e2e2840b18ea04ac066414f9076211c31a85f4819b16942c08746804b1714103801d004a0494066814f02de169415941dd829e1714159414f8a9e27dc10f85fa819b05bc2b485c5029e079c06681dc83cf202465c883a819b0c942e2816f0b4a0ac422f8463023a03340f38774804b04ac2e2840b18ea00940a7c897108234744b14025804a0f34447402599721dd200ec5c5104617042de89490f0a05cc22f846108c610642e2801d004a053c492875108aa04bc11b88a9114215a40d280ab066606a4165838506f6227c17488a2846f1d4422a812f026a06944cd80ab0d8a3b9c4d38da707f203dc4e8864306f6265416582e91341069679586790be6052407b8b2907ed053e4928455025e08dc454871d0ad219c433c8c9b0be618ec4a9844d01ee0ed40a4814f059604cc05381a506ae0d64451842b12ee13e42a2423788aa04bc35d844d0532044e0898b29134d044e38a8103026a112c1d383f901ee191c0a482930bde17b42f4863902420ed4165823712e6153c0f98c9701da044c08c872106ae0d6421989768533112c2b4832707a100962e289490f0a05cc2318419003a24944388ed108aa04bc493890d18d235dc14c85a9023e17e42fe86710c2e1a1c79580250a1616aa3c2c4190b8a252400e85c10812333c2788751149d1846282897b16c110664a485c50832171409387c0859b22a445082cd0ad20cca20cc1790f81055e09a815702a60a4c6e2424f9b860ed2079c285124903360668897114a228444783a70831033609a8cab049e258c4b6861118d23a942d48c6701e619c40668c6c8a5714ac5a0821b16251d1e27087470f0e1e14187877492f72b8c493497795ea355c50b43b987520ee22fac5471a8a335c1498c63101100762fa801d08aa16f405f4957850a243200ec01d116f17042e28924803b1714411801d0b7a1d6c71d87c10c5a0e6c21d88b70bcf22a42f38f79134d179e081844b064e03dc67285e71a0522de1cd871d0ce219e406785f3116e04d46a7814b0172029c07248b78c5a21c2340c327124118a62c0828c83cf10ec72b8a2103ce10662b48449026e344434085ed191218a46ef88b71e550f465948920803b10642e285bd08120074411895713361fac09a85811a320f424abc01d10461a643f989570f0d007648e8823026a02ac77b86c5003a15a44d3495782f2049a20cc5c50b7a252420c887092a72ca445244198b02138449384f102e610624a4c5c50eb517d62e28822834b113418c89b7034a132c2fa8c5e91b7323c4bb467b89be19ea31ac4df0c6919ee6448f2a8beb0f8469e432781ee04d40a485ef0bea18e433d8dfd064d234e09a85691dee0f423bbc15102fd198e3bb8662918f134425085ca811b023407246c38d86231c07c8798919b2ea457383b31765198e5f88a5f05fe2fa2164c1d9156904460888662858f0b1c1648a5a86bf1344466835e83c327ec0f089c8919b15d416b488594ee2acc1d98abc90cf3e1c54147fb83761fea044c0891cc11fee24d840f881e39f2264c0df02c1103e2598e5d00be1322045c17f16a5022601d80530112103c045400b80163e2a02ac0971bad014602880548fcb036c5a94779814614145338d5f0ef11f3e201840d18a51e0e2108c648f0310846b744c980ba13223bcc4b506dd1dde3bb8beb060229723bbc2fb05fa29823b5c76b16e6082c56e476b8412085457841eb875207aa396c4d5186e0c840e94727895a299a38bcd4702d112de0e184b70cc9022601d8088827304e440c46ff807e010c1ae46fd947628941d989da8ca7078c5fb461f84da3a0a2e6c0df16a5140e05e83610a0516c61818c548b4f0244728804d0ca515360dc8e548a4f12b40df8d1a8a13153433244eb9cca20ba1b1c3631285124e27084e3135d0d6e624835506b60104170846d137d111e237847b09d910662e78ae31ae50fde4d2892f0d3222921eac5b103ae13aa1e8cefd13310b3616688a086e700d456842378596018c11b88db07aa197c17c899483bb07744b4888f1bf216a433841dd826e08f40ee4327874e0ed4508841883cf05bc68e8896829b03dc1d381371bf219c433c863f0be618ec0a683270769077612b88a083ab00d45a9412f80fe17042e189228253078458b407f80fe02fc0ee88f703ce02fc03f81dd03aa01fc07a80bf025213c458081e303ca076c56e8a771c562b9a094c07f01ea02fc0f38acf025205c420181dd05b23c8416d81a30a4a157c56e812f03c2072406d8a7683df074401a412983ce01fc05f81dd02521d7453e8790825301fc07a80bf03ba04a40598a0b14ed) (ReplayFast.packedGroup 6 0x5244a08013019200740a489428027052402282810292007448a8013029200740894115912637ec3ee41139e2219c42d4887a8027004c08a4045803a248a009cc79003a052449181490226052400e8013105615a400e871d026e19e477b85f30e5e1e3465d82db15c1004e0b882b90292032400e81670e3a19c433c8c9b0c76344448381590ad2112400e87c70026241c37388bf029a0ed411f807b032e24c416583130089059e0a4816e82b3329c315875c82930564492816702920a040ac80c904be0c143ae83f502da21844c688b512fe0a5408383cf07121e5472989ac82db0524182816702b2097c3ae83f5050205b444d8dc712c905b60a78dbd1015059e0ac80c9128a05240ac810b02da33bc3ae810b02da08ec0b380b916561d940638936829f343c43e414982b20a04064814f03d20a040a4884311361f9c64881350c9617b477382f5130d05260a487a310162f1c0d24149826e343c3d782db1922192c2f6879f02922b84456414f82b20a04064814f03d32184400898d05b60ff46d781370f3e052457089b0829f0564140814f122e090c484414f82b20a040f488430fce0a8408b854f048a087410f8281057a059c6538eb30c56053a0f4c56d0542045c2a78245043a087c0f48281057a32a40b38ca702663acc53f86cf0c5613c41a8875d1632302c324861503ae096211fc171047d05660ac80c9003a0c8c14682cf019200742e382810ad204041e88f0f0eba19e429e865105d50a360ac80c9003a0a34191cca3057a171a189c2a1015e1b72146c2cf0ad236f41898115051a24143cb428d851a04dc29e89051dee0e5a189c159022a0a8415e8ca70c560a32167c0c9059e0c8c140822384460c4a191c0c9124d0b3e0ac82cf022a0c1608782bd19590b3e06481151e2219e4328838508b611743ae83fd070e3de43fe41598192056408a8281060a0c4c140832310720b3c40343238ad20a04191825f07a21d72191c32302021f6a191c71d0ce219e40678651181232443d54313908a227409a82b30efa262417a87e902ee364446a43058502088c1408c790e3a19e43288c910f7d088e42284e10efa3dcc3f48c910c9617b464487b70b0e16244c482231a050bd609a8c910c9617b467d8f790e31056608a815905ea0f3440f8d0f10d90bd663c83cd120a1ef216dc5250a7a32d43ae41dd95c21a3a0acc0c902b2077412f828d870a1d7212fc2bd150d07762b589050f6207743ef42238a4a2b820accc7902b1071630e845a82b303240ac87a51e220ff433c81a703ce194442b873f10b6115c18c8cc510a9056606482b9057a04dc48286a10d460e1415987310eba1ff4189840305b50456064801d0b8d04364478d0f1075040664880f198461c72064c5bf01920454637828c819322ec00e8923022a032434880811eb5032600c875b022a02042a584110192159411181c881930a34086825d04be0a4c08a8081082215ec07883f908a2131c0e28223032e15447b68da11642008c6c385b502020c8c26d843709e2032405280b90182263c22e8649019e056443841c5851a043412d8e78821b0454040854b08220a342bd810d0aca088c6d081c4821b0a342a58dab022a157c2a88d8709aa043410e81971b420c12086c28d0a9636ac2af85511b0e13542698115082214ec27d86c708a23644263808108220b9c0e08b3701be1c04057810d1ef2126417a841d06a90fe608a8f730eb50fde0c8818f127e1c0a08ac5bf02290f462708f1518150e166418f10864f0a9c23b42478752100c4ec4115803a248c08a82470f650ace27080ab070e3b82123c247064e21344538c910c9617b4159432790460ff422d864b064e1edc7bc891c848f04543d9811511b2091c08a88130a960c9c29e8a14848f1f0408a88d9022a091c40983279922192c2f68c890e320ba607b88c8848f0e1425d854b022a208c648864b048e31443db891c848f3244327865d11a2331c27b8246822b16fc08a42998032361a08ac01d12460ba408a83270616155c1c282990fc21fc43f781f3054e302c1ee864b0aca13846448f4e85330c2c2ab83fd07a207cc15383dd0aca14941fb829910990fde1bc871887a326044208dd1112d0c2e29e830a870b094c146433398fe1c6211bc23710450c9e1748115003a05fc14681f3054e3aac363824103761b3c53586ae85d304542ab8673051904562df801d124616fc08a42cd9e92116a08ac11512490ace09a8cfb1dce2694158cf79133104563e083fd022a149414cced708b509862a58cc70abe12da08ac28d0a9617841fe845b0c96193c2f68c890cba045427082610b0e12ec20b85650806248467d882284c31384123858709ee36ac1498e7310e104561fe845b0c9e19742a585e10af60074154813f198e045427b82610aca0f7c6068d610306035c0e342618976091e270851b0712246a11bc1371922192c2f68cfb1241079e78883811bc507762038f0e834b0074648885c82df0074415414f8d9e29fc3ae81f10db104ae15e8b4882270074140891481e704d435840cd999226d204dc6051ef21d72044c2231cea1592012c39b06b1007645b801d0b8a25242de84e10b0221c40b985cf0c5a13c4308401d8b8202242e28823013616f42e28025003a018c3ad80cd124a04d408987f31336040c36280f3134d044e3a8813502a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4148854f0cde36fc3fd8a0484c31c743d8425380421ebc5b8888a8497008443e40c18b7e0302123c2031155053e010874081831d74060814f0496091c09a825312a20cf42e1898c84a71d741fa8dc70b861d7412988290ed237543bd425392ca37544a34247829e03043ae83f50042220c44e8dd5048d092e0a780c10eba092c605864b0bda3c243df424b8042302c32586370f56220c6b882478b86226a0a7c0c10eba053c1238c0b1a1e192416e80cf0ee63604414894e848f053c060875d0042091c16e8742848f1d741fa8021048e223463e85c31169091e2e1856d02ee1d741fa80211052091c6ea88810a8e1ad47198e3d110d091e4458d0b1129053e060875d029e343c16e8ad30fb1053e3ae802105ba21aa060c75d029e03043ac891907ea079c6e388fd08223d3445c41e7804221ba060c5c3029e1d7412380c1070a1e52060c4110eba0fd40bb807900de3a6c0608c0b0c92033c6c08ca301cf0b344bf40c18eba0fd401086d1116a1b4c0d388af0e42079c45880c1071e039a0f3c3f503cd091e0a780211a1e1d040bb8d0f0042091c2088f4d10c5091e00980211d7d07fe1018872834b0a4c15f414f8b861d740a789170eba06940a7c021070a302c32585ed03fe00840a741ff916a3c2440041a584461d74078c0f11815063623c847d0a020db20b2c53d16fa3de462a822c80430084091875a829b14dc11640218042104467e8020824731e4010c021031a048c648814d07fa05920a6c455019600840c18c93031a069409140218b7e170c01080cb0ec900860918c910c9632242f680cb029a00843b980f5151629f468185870a4a1d7479084df0f1d0086091818d14fa1d740658a8b0a4a3c84648864b191200843af418d819605343aa4169875207fa09bc2470491048e39580cb826e0a7c130814d019606342a5816907fa03d46488b710c92192c32686310bda32242f4812312c604fc2dc8cc712e213dc5458a7d19aa340c292896d082a161c1d484df12d210fc1dd8ce312ce0b944b54137826e098412580ca82d309843e0413781960a7c13085b9026e03d46488b710c9623844c14137819616e41558117053e09840a687f10fc215ac33b87ef080604dc063816918223da42118a1c826f114c08b80cb0aae098414f85b90fe215ac33b87ef08060ea409b87ed04a61fac6288a18853f053447882618b7e032a118cb57167a08c45a342538d120f140d3423987020e243fa416d870e0e043fc41658c9a17a411c40cb819605b4648864d0bd20ff40b2814d11e208e609188fe819705940b680cb1922192431882391992324c05c80d9018e14144bd891f070237fc1b38365147e266c18a8eae847305340b2816d11e206965b8890c82db1f040b2c5c302e205340b683fd1922192432685e9034a04fc14f81fd0d3e059405c8239024602e447d836711e508e6648864b1912192448583670e3a25e20d2c16d02b205340d28c910c9a17a41fe81230c9632244778c9d12c21a2c6fc8cb10eba286c4ae41a59922192c2f6814d11da33d447e416d82e205b409f829f0d3e059405c87cb0f8613e41c0831682db05c4147838282b305c41508c93051e0afa0a6c14d02da16e41df82a5062605643e08927192219342f4864b0c6e19241fe8537088a23fc49081050a8e03dc1da816702420b2c793891a82db0534189815902da0a941298013055208e4003854b0d9a331c1fb8d6109aa0f7c0e8801f043a14f428f826082db0564065414d8626056418381a5056216e41fe8c910c9617b40b6814d13090ac60ac83071922192c2f68323121a1e7c48282b0834b0c1c0ac81a5060e056422a85c706b60c8e191833286b725bc185853d037608b2199c9a5120a2602191cc910c9632242f680f718fe340c78789828627056445d430782b21f020d2c1a5121905662df815885f30ec436142f5803a3ae2175c01d17a50b1e1638644817f004c05f41af823206ba173c711001508de0b88236859f33fc3594295802632ca148c013195d08a60098228845b004c11642278026089a147c013051d0a3600982908513004c14442878026195a140ce5905010a160098c468503004c737425f802627f212cc3e314f107de00981f6844b004c112424580261b82121c57f0c4d08fe10b8576846f0a8436e421f9be217fa10ec4891b0e15920acc5c302b107a600980f7045a14f43ae416f8476004c7be4159847604340b887670e5604043b2410d80260afa044c3190716307c6808d2c802700740448013050e248a044c01301120a1c411408980260a1c3ad816f00260a1c0ac813703d233fc044821d1a1e16e44cd810d134d087645088a5021b0e1c5e14089802607a467f8719190e07a40098287026e052c05380890b7233fc38c81591816043432488a91b8225ca044c4110026110c67f8285021e328c2a78d190836166c070808906b60b9a086c01319fe1c6460586490a6e10441fa83a7088604dc0ac8445050e15b4089863f021a0c546518d190cb20c1c71441e980260a1c3e081a5992230940b6416f80260a1c4ab415982b2004c143875a82b33dcc0ac416d877e0cca0b3c3a701ee0ed431e82f9024105660098287050a24343e083bf046d0536486811311fd052618c838f1dca031439041139a963442064c10f192d01ee03d83aa808b184c2eb4013803a) (ReplayFast.packedGroup 6 0x4d4159858100d60a742a7810f0492100c1d486790ca2115c22e838119e204b40bb80530562156415a41ff8b7e13840ff84570c963224795887e83ff07fc3a042b5826a0acc2c0806b053a043c2a98a8f1de611143388679019e19442f9845b08ae11740a583cb078a0f241bb838102a633c405c81770562113c10182d5185d0ac63c48c510f1508e627085bf01fe10fc11c88af056602ac1c381a884731c7433c8651192203b43d64203993615a46b4863f09ee281a0b6c16d18a208e2080c135056613842df8101087e03fc29285890cf21944648845718a21f42080c95d02021f4a0c4c2b109c2100c2a783a9105e043c79586790ca2115c41282031a520622158c4e1105e3cac33c865119221e620c4c18908b90a7e648872881cf153c1d4853d0616039c22982a1022e09243fd822c81cf1604073829e854b079c483429f8b7e01ac731423b847607a214dc6370bda051c35583b4852f04d46bd8dfa8523362448342818f4a0c3c3ce42618eba012c6058649100a326c067882f19ce207a0e1c1c30ecd095e39f804b0f25094e14b85f0849720d4025895e8387070c3a0424785de3082111cc0b0c9618dc40e8d710f3107ae39c87330e7a36f439f41e9817e0afa0f3c943053621ea0e2c23b027323d4035813883870a6c3ab41bd8a322d420dcc021025d06de1b7837105de299a0d3c1bd0ec506964ff89d50766280a0c6c86110161e8c791883e83130e0439d41378a9e04da0b2c4050a7a05940b38dd907de178208ccc510fed017608c805d0b7e062202ec455004201740be8135021a0a4c66841858146310c1ba406180c2282203dcaab0781017608c85bf031a061408c807b009614f403585bf021a055c114853d0456100c00981fb03f201740d281c1038601c470a84c31b0e0b4c79681cb04f5069629e840303323c841e082df1ada02140e3405d850214f420181a500ba14242b2405d8aba12cc0db805d00be07aa0d2c53d080606640dd81b91e420f0471f8d2f031204d41fe81a51a3a24cc2c28938834b0ff409a89030b0a24020c6c293026a33440c44185830a012a0c4ca0d0f95061629e840302cf34c411641578d8203640c6411980d6012c073c29d03e6090414883a90a7a0c2c3fd822680d716fc073806b122d03b61c3845d0cf6192a035c0e71232039c0f3806b0d322442073c0ed1a1e039c4a240ed8496039e03580ed02ae343c02580e70232059c0bb8a870312236c4ae416783121e3a073c06b01da055c68783fd058a039a0abcd0f02ae059c08c818910521e3a0b3c3fd16e2069c4ae41579a1e012c201853d1c5e0c2c08c83fd038a07a41e080431ada312a08cc1890ff903b6035811902ce055c010887f0042342c0768f651121055e08c816716e2055c2a7804b080600840c283fb034e21d20c2c021030a091c3a64185821e012c1d4802110e6080c69487491cd21d2a0b3c02111121d0c44681a704ae0fec1fe8881110e080c3d44119809600840b3811902ae2a1c0bb87490e9a095c3a24119804232443248c9b0231059e025853d080638bc185815707fa07140f483c109363154021860d033d055e01081890f59053e589820b162901ae2df806a81ff100c660406b80960b6421f828f01fe055c09a814f131a1c1c384877d09c2088c4a88dcd0fd201ac0bb810916a63cd4433414f809603fc0ab828f1ef2053c0c28c5102cd061621f806b0f2a25840bb84a882cf3c4433c865108ae24aa0a7c04b1ef231440b3814f100225841c48e9682cf3c4448286791dd61fda0abc021113a22d478886790ca2314422b88aa81ff03fc0258d0f02ae314448741579a1e115c3258c890e3a245a07fc04b004203fc44d871d0cf2194422b8c51113103fe0ab802102ce03fc0bb874081ff055c0b3804b087e01ac14780211e4231446788525056a16b424680fe82cf008412989050f4d055e7bc804a829f343c4d64121845a39d4334411990fe03b62d68d8910d9012e2e1875d01da04d408c804b067a1d92025c11900961d5208cc0ed0eba36c408c85bf0eba03b402583f513f223ea08cc75d01da012c4148c0b0c963b6477f40ff8042222c778888681db170c3ae804b04960084472886a818307cc112801f853a0a54188801f1d1d01b600980fe80971d74060804b0b7e1d9c0a783f5181601b46e3875681930a74064404b809603043ae80ed0b7e2a5c1fa8c0b00da371c19440ed80960304076875d0026302c3248177023204d409081a50bed04863ae8c0b00da16fc48541199936033c09a81a5030903b63ae804b18160304036875d1816192c2f685bf01da3c243e540ed9816192c2f683f51b8e3c243de406d8c92033c2df801303e60a746df866f0a9e09d40ab8225192e02e401e81190d820c440da84750b95012e060875d004203b4025806d0b8621f2036c17708223a6c2df802104c221fc0bb806f00f20fd42a3856900421af400c8023021a0a4c33e8e33070221cc190887680970a7c06080ed0b7e081c3ae80210f4e21b443f8c910c9618dc1da864d0bd203dc1fa8105024200b41bc84910c92326c1d384450a8e059c31e804b00ce174c2ea86410a5211a428e806d05850a7e3ae83f508b6192c64485ed00420ba43d34261804221b2076c5bf0eba0fd401081f3053a03242e1845b0c96322411280ed04c21eba076c29d03e6)) (q (ReplayFast.packedGroup 6 0x128411c800f18621a5c798875d00fa0304100827f0d0603ec09f80f9031a0a043cb407d803a217c42e83b70f4101a60ac828f003a01a4060882a80d3006401982b901e21a4c2df82bd04aa111c00d80130406014c24e804f1e6230c4267843f0cca0414034405388e2087c1138219042e014c03e41598b7e03c401982bd0036004c093815c82573bb438e4127887e100c0808a7e81e3006c6e984d11aaa13b42df82d9051e098c1d180378eba0574009801d049603c44194033987e004c709801b06a20d2c15e812b1aaa32fc276848500360c940ac816303ae2cc40198519174100ce0eb803315d22bb411f8126806700dc10a8127032a00cc5dd41639636146458e415982b22e3428c8b8a82b3075c5db8519176904ae14780131c26006c1a882bd025627a40ac83a900021d740eb81a482b3006c1a983510696056413280131c26006c1a98401074603d6009801d01ea23da0aec04b017d04ae236801b06a20d4c22380131ea5049e24a803705f613f46cf41059a72058c0ae8c0c81f70764354407d84022b94576800f042e37ac56b405383b229ba00dc5c300a61d740ce807d03d20af400d8013025619d4124801d051e124c06082a1020a03ec093808707a602cc0d383a5039e098c12e8230820b03e412684bd1c560412029c07d03d20af400d8013025619d400e83c303de0a3c24980c10542093401a8e2b04c6014c59c822384262d2a0f7c3c30782101407d41cf83b6186c11183b30c49067615e80130256066c006819d08da07bc0f4407d8256004c03e81cf057a00d40f4413183b604c410586248263079454a410583ca29d203ec5bf00320af40f4812b0026148c7c0803b001a1794101800f00fa0a0c07d801b003a124c06082a1049a09242dd82b9020a37742af81c7026234e4270818c81db16ec122820b01d902ae05582511782084c5f242858026150a128c0ab0432082c5e74245954e07645cd41e9857a09245a485c3051e0af400d812b0492004c0f485231f122b44131820b167d07a615e801b04922d8c0d4c21915a103b63078aea81572c3c579820d15f1014e0f286a8808b0114128401b849204ac009801b057a014c07680ab03d206840d441e9857a004c2e18ecc8353004c2e1895b025609242b983d31d7a1eea076c2bd0026170c4ad8abf03423af409381a880a7092400d82bd1f12092400d8053057a004c2e1895b150902ae009876d01561cda029c0130a3212ec124812b00360af42e1895b003a1a945ad8d5f00a61dbc3b8876d01da16fc3b940539586004c00e80e3048a1a740428b27073e0d842d3401b8572170c00981e90b7e23e42e1801302560a142918dbb0936256c33a801b12ba3cac33c865108ae256433580850ed9006e00c85c3002604ac6dd846f007e256c1018387051e006c3808e2b00a60b4c100827f0842159c2c386790ca2387472483f302021d720f4c013003a0af415c85bf03d220ca095c249030e092414d812b057a0ac405380130b86256c0d48a4f0dca1b3a0d4c013003a1f543cd87d30fae0e1c0d482b282570a6c12480130b86256c09542b18d9e1b9409342a189c613844ba429b84920a6c16182a104c60ac415e8ac704162c4a161c249056b0af436742b1853609242e882a1057a2c52150c2630b5d0a7e10c8b768537170c14742498b8613c211cc0131ede37aa113c7050e15088e5dc8a9c840707f436d41ff831e062c6f941fd83fa0af40c7818b0d9e11fc23985c309d907f60fe847f031e062c23984ed16d107f636a818f03162da40c581910b262e220f5c4211c190626711819b007e1ba20c3c2bd0d5d05b614d85f881fb05b41d980fd168905b65288b4a82b30c6c62f835482af3614251822c82a7093470140c98192046209bc381070e24b2091c021103904665ff85110a2e3012064c50f0a32300a060c5c3018201ac06440c18b7e030207ac04b103903062e180c1053a048c07a810d0232055c188411981ea07cc0298227105a14f402540f580a620b4060805303fa046447c87c9192203d432585ed1b4a21f2091c123053a07cc14a81370cdd048e08c80531032014c06081fd118a21a430c87b8823303040bb829d060a0afa064c053105903062e1876500a703242c081590b7e0304029812281830a7408c81f3052a19bc0608137989e0892078c0f1106d04b641480c980a6012c3ae80c9070a2082064c0c918f2014c3ae804b1ac6088a064c5bf08aa03240be805302322934091c04b1cc503262df80530232012c22a80c903d50466029875d0096302c3258c891e72207208bca8d14ae2da203dc22100f5043e62583bc820319d430340ff92762da2073c43f1df5014e029811718f20a84091845301ce16fc2c084e1026e03fc292810f0ad215ac4228ee303fa040207fc2a10a9e045c12484530806159407f81870a26108421f8ca71ed62ab427882bd1519043e1d48053022e114c20182a10a9e09241b58f691de635e463c812301ce14e4297810f090605c40fe8a591951043e2928583020319e4328829e80a7039c2df8189021e04d402984e102020acc6e681191dc63cac2928f210ff9046609a84450ce219e4067865108b6115c22e83cb078a0f241bb815302da02e410181190ff9043e02985bf031208e42928a891dc5014e2df818903fe1604035829d00a63b8c29289f480a7) (q (ReplayFast.packedGroup 6 0xa2205fc4ad017d027e133809e82cf1724072416182c2143428a8b0b1796082c5f0416197be05841058b090a1e2c320b0cbc90a1e2f320afc92711fe21c468e892482bb14ac7498ad4824f004c073cdbb08da372206ac21906e500f601e81a2818f317c24f84f280bb007402e801311ed017600988f10b7e035406380c10b86004c093806f01ce0ff40ae8831129a253c09a856908b624a477b864b0a4a01742f68ae11b49057606085c30026049c03780e701aa031c0ae804b026a057c4b08c910c9617b464487b702962574053843f1e42100c08085251daa061a0afc0d5018e03042e18013024e01bc79180e682bb03042e18013024e01bc07380d5018e3c8c41b412780261cdc09380d5018e170c00981350ee632ac3b841278182004c47641198cea0d7206ac02100262072063c01310d503165f381db174d027e12182d680f30e6c21d807880ff1284171407986b20d5c250831b09d9005e00b817100f20e3c06383190cce03140db8e41043a059c1f6891280f3005c0b7801702e219d41c180170b8a027c03f817105720a3c69c80b90d2e01e43ae409f8b86005a03fc01702a200842e1807e802f027c2e080171046008446b819700d22552065c0cb10b20dfc42940cb87120e044284017813e005c1cc840d019614dc06a8c4b010a19b206ac399019614dc0c58161065a3892065c6751522066a04fc62d0b8d005e08c815f1c6e110c0c58017066205840d1819b1bde11ac236849b09fe027c18e80ad06b9027e04f8b2f02c2110c198815d01aa0d741ac8433019603640e88f8881970ddc0dc81a505260a24664897b024e212c1fa80ca81ab0a2409f80c901aa132204fc443013d058622180130a6e027e2d1865503d61e0406a80df015a05740b040178232057c71b818b0942027c27385930b1a37ac0cf817700e2005c19f831d066e06bc5048169018603920d7c18b1bd612840cf84e702ee01c400b833f086606bc0fc80a30df506be62481ae8197032c41d84b1109d06be0e78127909200844d140178886114c00b8437027a04ec504407187ae0eb40fb401789ce110c22980c300e208a40938017086e1a3400c8f12802f030c00b813f040a09dc760892100a62434491892704a623fa093c12705e606ba0afc443031605cc1cd846510220f5c1ed83df1942079c250858d033e087c34682151d5e057c03881af055d087e6f583df1942062c408843302c2030c5048a7b1a7e0aba0f3c1730736110c23283df003a062c1ac835503d6079c21985230442058462c80c303290466629837d0b8e14d479040c98192145408c421d815a04f478f42178cea0d5210ac4530c5e059e0c58a09032a010c1ab407b880614f40b38229045a131c03d42098c6e093a0e2c3c10389080600580b10216025c13d41fd9a4a28220fbc29903df05dc2b241e98002075c4fd41e7887a168a0eec8cd03b61a545f641cf8dda22140ec8ae707662ea20e2c75d036722140f28b0117da0ecc5fe41b197e6078c5c1412f96a6078c58b40e78f361f5c3e687d90042385a05fc4d501cd026e2e2806f01361ffc4d9885f131604bc7638f0f05b6077433c409b8b8a02fc09781a700de1f1c04d8914834f01fc05fc5c5105501fe2e28943017e17140d385c500de06c445988930e3a079c03f8670836305c411d41a78efe21ea00cc0190439052600c8148834b006438b419d803209620cac0190e4105de00c8ccc82d3006470a4163803214fa0aec0191a8d056600c89bc829f0064298413980321b2a096c0191e5904ae00c8cdc824f00640fb4115803235aa085c01905a5042600c84c4820b00642b840fb803232da07cc019186103d600c8c0e81cf0064241405d81823c8c41e805d129501fe0678c9b1b12045203cc82b105e2cac413406f87a6170c0bb85bf01ce03d42e2840518ee0414628806f102a206440d881710060fec1c48569025a116464f880e80df05dc07a85bf00de2a1c03f406f8b7e03d42e2810b00f205dc202806f01ce31dc07c8105025a03ea082c17700360afa07dcc51118204ac4328d1d119503e600c88e711d621a4060806b026a233c16989e7061208f427c83870ace238c0b488de81eb20342e280f481cf1714082829d052616fc40680e701f6012c47389cb0521039e00c8177020a0ea4202806f021601e416980f909e2039c21f8109117a285a07cc07901f2042e14381fc8213006421f8a9f02ee101403782d301f20ee472289f081f30ae407c4105821213c471d81050389042608480c1097104262e2828f02ee04e408586bf16d2062c03c80f8820b030445f40fb9036012c47440f9901a171407c80f5003205dc2028109087e043c54640f982ee12e4025816507221c4c5b440f5809622fa078c6531709027e00e8e7e80fb0fb41ef8d2a80d3081c097402380320fa41f2805705a6027c0114053931e26441bf899c806f00dc1e3814e806f2b2c5668209158d00ce12081b10365003e034828f006e32fc26884470abe1b1c01982bd0036004c00780c11d5601fc7908ca300fa1d72007c01300a619d46f582390d2e003c3ae82010d060be407d4069806e32fc26880330036004c03486750d2e03d2034c2bd14fd00de0788033057a006c00985bf00d2049c01b4069803216fc14780f100660ae415e8255088e006c009820309ba056403486751bd6) (ReplayFast.packedGroup 6 0x11b40d180ab045209ac74140ab818e00040978067012e0afc0e884d909ae27bc71589ed0156108c30f4067818e00040ea8249006e0d441a586f3162e2d3c59d8b4d1d122d0c0338a4b037e06f2033c001169e00b417e80d5164a01241198ecb00cd035600081bb0379031e0008f83000227b44f7805b0252374c2cc835e80b72d4c0f28a82808705f40ea403780b603bc01a8043007e064404a8a090266092401b83530802384c053875d0016171403780c7019a16fc13087c71056051c2f580cf10f6040c1528154819b04e400b40c781de07cc11b814480b7010c01a8249006e0d4c20083511c263a2425081910002016c0fa80c70eba1bf411e40c784920d4c200835100020f6422683e7018e00546138f1b05761d74060800b02d203f43e340c7832a27743b0405b808600d4124803706a610041a884a100021d7437e823d089a114401a8249006e010c1a9840106960cfc74484a10002016c2e1807f047200bc2f084cd04821a340658565009639d41b18a3915ea2f5c59089c113c2047c3e3405b8492010c1a5833f006a384c2508001089e016c11f836e80b70b9c01f8191012636b4504801701a607e475f40438b8600d40668c4b018e092401b80431ef218346294043800200d406380cd1896010c1248343069a064401784471ba61334375825100b603bc10281430216010c3e78f7918a601dc26382ec819b031c01a8249006e0334000875d1ba6073a066c43f0d09031e1248035006e37ac2458675000206e412140378a4208842c98f3b0cea1a5a01ac001001e00d46f98a8d001313440044035806e00040978035000209245b48097016a01040598c45001e157c0664035801e000401a8b691d16066c04b80c704e609c405581d0819b000407881b1014e1714037817101b605840e4830d0602205446e87b510ca2f6c1fe811f1c9d02ae26a80aa818f000401a8e8316d102ae19c855f019100d601a8a45045500d601a800f0b260aec0008f551aa901760008128806f30fc11540358456006e21a8429085e108c1388554802715ec7ab400f845a089c000c0130002003c00982bd00ba006c11880368037017400d80ab032600d406a86de807700ec6f540ab842202ac56a820b168102ae10682191595027e07c84b51a85016e13480c6803b16cc02d4013851a000604f859b0b2e09fc2cb859d0b36170c093809f0002163c13e803f1542007401f82890026080c229816f180e3c1c6eb824f034900762ce85c3024e163c0098203003a06040bf80db02b219a2000c001015606a400983ad07ae0a2402e801d188e00fc55081db04a6096c79480cd03021c7c0bf40ab800201745bb83d50436076c500409f813e01742cb859b032602ac00980e7013f170c2cd858f0b3a165c02e828904c6083c0f1870f0e1a027a093c5c30512049c2cd859702ba06a60d7805c82bb077c131858f0b3a165c02e8213013d049e2e182890b3a163c0d4815d006a049c4f189e5013d049e0d481270069084e4f589d3042627ca108cb3904462b320efc0350351064e131828482bb06a40ef85c30b360a2410885970326057402e421184c61b5a107c28f04222f3c1078b0e8423086c1088af2851f2e3c56f821316e906a62cd859716922d8c0d4805c81ab03545b1428792460a0e010882284ff017414185d0815702ac0f2827e8463170c147826304610a0e14f83d484ff09fc354428183622da454685170a2229ac5fd427f84fe2aa41058aae84ff08641098aa284fb006c02e827d0502183c0ed827f15810a0600d827d00ba186c538827f843216ea13ec05d03b207945de8aeb04322e8a12ec01b0a461ba204fc25d04c6027a13dc18b031e2da213bc34b09e1045e546811715b202ca132c265044a048a136c5751ead00ae5fb802b17d9099e09182658ed62de2018c031139109660dd8e80835f06bc12c81e5138608644e74259835e277c10c8a4084a7277c5208213143d094600081d91391093e1548016849b086453b424b956e143c55d41c38e6a1d8c0608021038509161648baa8487073c3ae4241945628a462f423f87c208f207ec0fd159d08e61f183e70479085e6f58216845708ac11882391be6164c278834b0dea157c28c8e26847b08ec62f8a1709de16342c84239845a08e4091423b8b320d4c278423984de08c62e1800f04570ad45b4422784de048a10fc5b71b56359a10ec0351d79046605181b902310856247875283ef170c6e9406187ca0f841d78060816302cc0588353012a301c2c68a16839b028c13680b78146359c05b81cc8373315c0068dea82db04d40b68dfa824723c446181b9024621aa0dcc5bf11f61d5403787bb01823c8c476412d837204b2038c1b900e107be0dc81ee83cf100c20940bf831e02fa0dcc22b040506761f3819c833727ec0f18a3282c3298c0f18a52825304a4541413181de08a2076c09d186a3aca027c10b04f9006e00981310b2e006c28f8f3b08f63e04006852300ba013c076401b8b2e004c33a869700360a32076c1d101d904c60f38161094a066c02e80130a4604c462e8675003a170c0608f410d2e124a0b0cf810076179462d8f81001a0a8c26e85e500ba06ec62181608337079c15e80130a46066c0dc41e78b2e0a320dcc38d169106be4e381e51445066e00986750b3e004c2788187888e1a5c798416f827e)))) (q (q (ReplayFast.packedGroup 6 0x3072107c0011e39083600086b68417000473b42058002391a101c0011c0d07d60008cec83bf000455b41d5800228ba0e4c001145907160008a268383000455941bf80022ea20dec001169906e60008be8836b000451241af8002168a0d5c00117f506a60008bee834b000451b41a380022fd20d0c00114c9066e0008bf8832b000455d419380022f5a0c8c001160505c60008b5482df00045c0415d8002294a0a8c001159d053e0008a28829b000457f4141800226e209dc0011375045e0008278822700045ca40ff8002290a078c00114bd039e000827481a300045d540c180022e4205dc00114a902a600082be80d301a43ae85c3018202ec05440c1800219d428f81cf037206ca05dc0010cea374c01786ad039d01a606885c301760304091809d10ba16fc03440bb8002034401580e70de2317409181e50175039e06880a980021bc401580a90246082c0f28a7681a319d434b8248817b079400a40bb8002093407840b18002076c5cf4091802a145404840ab802a00040f28ab48063000401840918002079455b406b8122170c055806b013a2502055c0910b86027441640a980020794552409d89c200aa04dc0010056079455840918b8602742508249012236ec2df8f790eba026c1fa806b018220841c2883f0226218204dc001049202442df803f04ee00bc26784a100fe026c0588363147228dc05540918002128479a809100fe157c06380d4812300dc048800109423cd412482290cea1a5c1214091894200dc048409d800200dc1324091845236ea047c2bb00cd01960a6806481170ebc09d823c81130c64792406580022da400081230b2609ba031c001169d01360008df2808708940008266805300044f6401580560052013c00116d100563ad8015004e00a40e08065005300040138043172d009e0008015004e2fec28880e717e606ec04740158002009c0738001002a2e5c000802914c6009c5fd851117e603740218a8c8053000404e8ac5009a009c5fd80630356182c28885d90bbe2fcc01480df00ce22ea00ac001146628d425981b5081e1fec00a846d03a22da2032c0010111010e000809d158a01340138bfb0956182c2ec85df0a22039c5f980431d0202a4014404380022fcc0df85cd00530004531809d158a2ae407180910d9200ac17a80bb023a1dda013c001146628d40138b9700521fec0008029004e2e5c04e8bf7011600ac2a68a6301a203943748d3307260e3c62a8bed05fe246a014c00101fd009e0008b530002010c256809d158a013401480df15721ba404884d5004e174c2ee8502804f000401480df157203845318027013a2b14026806517aa047c58040298002010c256827b013a00a40728a8d0dd20684293849b09aa053c3964029800200a45358b688053000406d8a6300860274562804d1f26081c5ea8b01023e00a4022c04500c9010e0008b5300022fdc0218a6301c202f2021c001013a2b14728860b0bbe1764026806316a6034455c80e5151a024431086f70d9202ec17b8bed023a054462a839b0085034600080df017b14645f9409d800202f408b405780920ada00ec09d01a2141402b801c822f000404580d30dd22fcc2888d5f17f502f606c8b52815303845a9408f8b9a2a32045c00116a502263f28a8c80870004045802b8b7e00aa01ec93506f624c2015c00100ce00f4044802b1e7e1ba45b48c4517e6146412c8bf680570004044803d00ce0aec5f38bd5172e08d401580b3188a034c06d8bf3158a298c28c804d0d4e2fdc304860b0c02177c0218b870282157c5fe4043807e02d404789c50a0900ae0008bd500ce0aec5f38235011200f42e28ab90dd22a340218d5f09aa00ac56280a9009a1a9c30585df017a0d841bd84ff17e612b4070839f17ee298c17b822e8113000401e806717f6039c2888bf3188a2a342d880010ac6157c0e2403d8002019c15d8be7064a00f455c86e9151a010c0158bfb01ce144424d8bf30732336c000803d0086019c15d8be7064a2ae43748a8d00562fec2888bf3071e17145ea8b97046a0d8c060890309f2242a015c00117aa357c79f84d5158a2e5c048804d046a1a9c30585df017a0d8427f84ad17ee14645f980e114c6071c625802a808700042e280670576057201ec0010b8a019c15d8be7007a2fec2888042807b00042e2806705762f9c01e8bf70a32010e5f980df038500f628284bb09ee019c01e837701be0d241a2851b0cb6198464486510b8a170c2b1855f197a1d7412b8e491e561e4201ec0010b8a00f41a7843f17da1d742af869517f900f6000831900ce0aec1aa80410086034c6ad836f09320f6c1f5862b007a0a02021c00106320d54020827b0112045c6d6849900aa3e4c1638f71008505760e18be681e300040788bfc80b7000402d4155800227b40008f8306be016a0a3c00119f1040600084410dc61a3412f81011c8d05160008a4a827300040ea412f800204ba099c001151903f600086e8801b003407e4129989219d437f835d012e3ada093c4430231040e0bf8017030503f635681d081e3079455e40c38f8a3122049c0931b5a030c50440ef8a2e14545f840e797ee143c5fd40518c4601440e340d58df22ada063c24b03b2143c5d840b19b5a113c1b783e1016102ae01f84a10161019e0638067187e00040638067012e04bc01f82bf03a2) (ReplayFast.packedGroup 6 0x89a00dc04f02ce006c0278117068e0d0c1cc804b0142374c085835f03aa071417f813a821705040da82ff0391028602780a1022e078408c808f09a20d1c105810a82330d1c066411789e238b408ac599019902861cd80718b8213c200dc04f0b92039407184d1197e163424b84ef0736001c19b81ff0036074c0508037097e01c408a845307d21a6c04f401b892e07fc26884ef000e32fc2218037053212fc03885491d5e006c04f812b07d21a6a088c44304da06ba086c50d0a2a066a021c04300b5042e0e6821a81c7038c027410385d603c408f814c8203145c28681a281f706c40f182fd02dd02de02880b681f308140f4858d180d03b608881fc81cf06a41958194819b013410581e106bd032e07d80188003000408140c980020402062c0010ea1030e000874e8007000400140b780020862054c00104bd029600081808147000436d409f800205fa04ec0011351026e00087ea81230004426408f8002171a044c001123901de00087c080eb000443840738002249a037c15d03ae02ea035c00100d501b6535802680d705fc09740698a220682033c001123d017e118830d00950166000815e80ab10ec233405180a200042de892280a70004486405180020a0a027c0010eb5012e000891a808700040c14037800222ea01ac001050d00be00088fe80470004492400d8002014a004c0011245001e0008009000e22ea004c04d001204ca003c001094a003412f8221032e008c07e85931aaa01fc2e385790ab6157c2b08723000e00ba015c001005500be00085c701fa095411681ff006a00bc1558c5900a22824052815b045d00d607e8255045a07fc50b802f0556316409e8051141100be117800102fe0604156869a800f00040ff8007009e3684015c17f045d008e000800d04be008c01585c71ba6156c01881cd016e0834621821e8057000401180a3001a097c29e819703fe164c2c58031086e02dc09f810b00ea0552011c5951ba6157c048401f8002208a006c675003e003421f8118801b19d400f8127001a37ba00fc0fd0b26061a005c39f01b20dd2000c08f0b8a01ac00580350186039c2e18dd30b8a002c01a8069000201ac06181f50446007c1ae8c4b094e14b462985bf0a7a1f3c0968022803f092401a801f01221714005803500d2126c017819e803f16fc01b8249006a00042e2800b00d20434035801f0186039c01581ed038e03843bc40378b8a002c01a8249018601ac07385bf0e4e00aa01ac001006a29ac61f806701be03240058035012e07442368dbb187e00fc7438a6b1c56000403380df01a6170c2e2806b0b7e028c1b8801f0316033403784c7006e010c27580cb031a13846014043809614f40f340378b8a00040d389431282241c68e882a806b00d42df800b0002019c06f80371f2636ec1b480c8806f16fc01a808f0b8a01ac10180e70016088410780371e0a055c02f40378b8a01ac04780e703f607e411082030002019c06f818b02921414064849b1d02158c14c812d1e8900d62e2806b006e0162000c001001700d402140018016000424d819f00aa00be2e2855f005d0006036800b00e6022462585c303ee023c2e2807700d600040fa835c8113092404480730016312c2e283a1042a02aa044c073001601542e18e71094a171403b822880e701b40058e8680db002c2e1808f0b8a01b474480c50b7e070a036c06b00ee039a02cc08f01cd01562e28c4700d100be01f80c30451002e047800b0b8a01aa005c06d003e066402c802f007e019c0c58aa100aa002c2d080b30402039c101842d084e03e401b8c5d011201cc7ac8cc1142605f2044c06702f605d42318461023602242578505019101ce017805501ce00dc036801f18ba083c3ae803f031608042be857f016600540ee834518a60424077406d805e00fc33a8e130a460154059820f0d72017e0ee875c80b300bc01f818b0af60802017c5bf0b8a01ac06180e70046135c2e18069005e06640c581770afa0a6400f805900ce05f4208802b03da027c09281c680b3019c0ba85c300b201fc0e1809a80b3019c0ba802b00d6030c07380690332170c79a402b80d20664035818b004603e406180e7086a03b426b81d1048e170c015402380d202a4061806b01ce065c2e1818b044a045c0368143021601cc6218c57033a008c0e3805900be061404e402380d201ac0c585c30186039c08b814300da065c0858c4318ae06740fa842f08520b5c2ae8563013a0bc418f802307e1027604e8e6680e705a4039817c833b07940d5407586ba3664296807502f9030e2e1807780d2088403581f9031616fc01b80fd018606640cb819d00f6100c0f3856503de0fac0e584d5141201dc0e38059030a00ae04e8e67005607960f28194833b01a4110803700d603f413880c3032e06640c5875d0366361417085e1098e06740bb834109aa0322061cc4b0bc606cc3ae40018002030a118c0010cc503be00080ee818f0004063422f80023e0a116c00104a1035600080d48457000413d4227800209120b0c00102c103b600080ec809f000402741e9800207a20e7c001039d06c600081b0836700040d940c580020312100c0010401077600081dc831300040c441ff800207fa112c0011c15078600081e0844700043e2421b80020b0210cc0010901084e00086f4800f000400342118002)) (q (ReplayFast.packedGroup 6 0x392008c5c10021005e2e4808c8023000c0038011038e231a008c4a10092027c02880171c59001e0098007004a04cc0198044800f004c09980070006012c62a8043002200b40204025802600fc07e401185f6004200ec0e10001001e00980fd0266000c0078007035e0844218856f0f021e0c094852d002e0e6c6298cff013d001e07e81330456007426c8031004a001a018c003066a00f433a8c4b000e14cc0b1808508c2042427a401d8266003c1ae852d0079004e0148003802604e40098003003a38ac097401d8062004c001801d015a14dc0884031802604e200ec003015e004c056801d0062044200ec0030026003c013825d0cea06bc00e81ea806337bc0974013800600ec0568c570076000c27480ad000200e406e8013001e01947448e13006205a41d78593026208f201dc003000200e405a867f007639d470980a9012a0264007858d0b26301c34680468077003c07c400380b60174007803b000608ba026c0851ce101260408e70807702a401d8000808b14dc68b403f801e1bbc0d7403d98a6150433a4033810a0002009c18b031e0192007c5990882110c0078d85002600cc01f803d0096010417d8043817a0702020c0bd03bd00f622180130b320004027841f087a00fc02d80d71ab600f201fc5990886003c000804f1c56036c09c4033801e00b673a8000801f1654007402981b6000200ec0dd0001004e2218013003a02ca009c5990052004c02d4029887a110c2cc80ab00860e940618087000100762cc801d0dca000200ec04501be04e2009c599002302ac070801280170a9c779800a801b03dc6fd82970bf2029c104400b8aae3aac0f9829509aa00cc1ee80cb064d00160bc804e800700a41af400180060074000804106a2127c0f88011016a19fc04a809909e20a2c08280c88003013c00e8003009a08ec005818b007e384c25080a900c2037c02f8005047a10d4783800d02d60002006c01d009e000c03080df00be002c0c580051c2602a401f804d0476128411e84351e0e0254219825901a600dc04f811d02b201241b88dd9001a03c40dc81a3022600b402b4049831601fc256804880c30074001800b1c2602a4250803f031608ec027803700c205140de8029047a10d404a8f070696017c03182fd0a22012c0b884c1009201fa030c23b0116024c074834b04ee1c0405a858d127a03b2005c01d000630fc0054005829e001428881a480170194005403d826e00f2005c003006e007413b805f0cbe130c0258f350015013600e804d00c2017c24b85c11e6a002c034804a80c300740308002809b0074001804d00c3170413b404d80060074744805f097e1024001805f04b23a3400e84a11c2600fc0c5844d009e08ec23280d302f205cc03880ad00c208f402482e300ee007c43c810301ee14440c840498b2603d411481fb0c05002e037821300160bf40eb816e803b00740274031884a02a410b401d802a000c0098049020203bc02680af003a12641a7862b1f2601b200ec015002603bc024804b003a00c2026c013002a000c28b80448093004c00a8037098e03ba022c0150362076c71580d08027004c00a810d0006037c53581388027000c02280df002a138c024804d00060b4402280ad07320e6c1a4801d004e01ac00980b6809b026c05a809704390126001803f025d011600180df1b2200da018c16101f6005200ec49b00063e4c00a850d003a02c40c98097017e141c2af855d09110076001801d0062037c022811f02a1011600a81db00063e4c103803703760074018804d037e030401680490089013600a84e309c2000c04b80230112157c08840318006037c0a2401d802a007428b80f0803b000c025801503b6002c53581008027004c136808e801706fc17e80d080070074001800b002a13840188781000e0134243809d00060054270800b012206cc38c404d888606ba018c003002a138c044401d8016000c00a804f004a006e2e080c48017000c00a813301fa013c625800b00360e4c181810d1a66071a00dc00301fa005402780e51abe0402005c003026619d4054803101fa00540278c5518a610fc772800b07360ffc1be80e5003a0402005c00302663154629843f000e3d6402d80018002014404f4003803601340018079147a01e4025801b0016035408b82ff017501e600d8003009e0e6402684a11afa002c06380d48017002c034c4c7006d002e001801b009e002c06c822e8017158c02780e3001605cc01a400b8036013403c859900160624625810f0a6e073c43c400b81c6000c00d804d00f2128402784bf0b7201ec03484ef099e17040058d8b013d01a600d8003009e01e42cc839b0686001c1de806880f7132c27f838f1af901e6001801b009e13c41cd8343000e121c034c1cf0e49000e00d804d0142000c33a806900f6314a034c0030036028402684c71895000e00d80a100d2013c07580e5009a039c03e804b0d8e1c6c03c808f035a1c8c6c5800280fb013c034801b01ce012c05085c101d601f42638593009a06242dc8121002e027a034c06909e1039e113811705fa02ee07f81d9017501a60508a470036089c08580e7009601a417e8117838207640df40e782160284523801b044e013408b81890676157c0e7892f01ce14441134117898e0282085c01b009a19d462a833b1b09028600d80d50a32) (q (ReplayFast.packedGroup 4 0x5c044843b0632003200ec1f3052a088c0db400f800e00840138089000e00840078025000e16f400e40218042004a008c011006d008602a8006803b019c00380730c6622da00dc01d0027001c00d8012803b001c00e802700a9002e2de800680132ca4003c001001201dc00380368013002408e8021013e324432585ed07fa008403a81351e12052c43c80a70016014c00180231e2e137402d401380260052008c011009d009e1cd804e804b0e54027401d82e6013a00cc0db009d005e225816c801700840054013800613c2008c0850095002e0088075001600bc009800300b1004e091815300ee101408385b90a96008c1978089002636ac1498db5019e314432484570095004e22884050b72008c1978089087e15ec1d48d0505b20004027804905c6310c013401180ea002c0178011004633fc03b8f230b7201ca008c165001611542c080590af601d40518077013e341c1498037080614f42a58723003238c417184d50271002e03a83bf026a115404784550016048c6e680770fc60294678400f80960e7402740078102013a001c04f000600b400380130229000e00180290022003c06680068023001c2508011009a0002008c003003a004400b85c1006a00aa00bc04b000e1284167804918a608c2008c007094200442e480170092) (ReplayFast.packedGroup 2 0x3e000404180068003004c0038027000a003c001800100460064270801500120dfc00840098006051c6e98226800b001c007800500ee0024005801b000e01d40338879004a03dc00680b901e5003600388b7000e03dc00d8075026a01cc63485691956014c017801d0526))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20150 : (runProg 6 (evenMask 217) (s20150,get4 s20150 0) p20150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h24 h30 h46 h56 h64 h74 h78 h87 h88 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u20 := (R u56 (R u24 (R u22 Z1214 22) 24) 56)
  have u32 := (R u56 (R u24 (R u22 Z1216 22) 24) 56)
  have u8 := (R u56 (R u24 (R u22 Z1217 22) 24) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5056,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1304,Z6334,Z1304,Z1304⟩,⟨(R u107 Z2270 107),Z7834,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3489⟩,⟨⟨Z184,Z5235,Z184,Z184⟩,⟨Z1546,(R (R Z6922 u16 16) u92 92),Z1546,Z1546⟩,(R u113 Z2518 113),Z3882⟩,⟨⟨Z512,(R (R Z5524 u23 23) u87 87),Z512,Z512⟩,⟨Z1856,(R (R Z7261 u30 30) u74 74),Z1856,Z1856⟩,(R (R Z2835 u87 87) u120 120),Z4508⟩,⟨⟨(R Z827 u78 78),(R Z5711 u32 32),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u56 Z2057 56),(R Z7454 u30 30),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3158,(R (R Z4860 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1342,(R Z6537 u92 92),Z1342,Z1342⟩,(R u109 Z2316 109),Z3633⟩,⟨⟨(R u65 Z237 65),(R Z5269 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1604,Z6969,Z1604,Z1604⟩,(R u113 Z2555 113),Z4118⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5545 u23 23) u32 32) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u109 Z1931 109),(R Z7305 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2928 113),Z4692⟩,⟨⟨Z933,(R Z5773 u32 32),Z933,Z933⟩,⟨(R Z2099 u120 120),(R Z7592 u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3204,(R Z4916 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5138 u32 32) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1407 u92 92),Z6694,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2361 109),Z3733⟩,⟨⟨Z330,(R (R (R Z5339 u20 20) u23 23) u87 87),Z330,Z330⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7032,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2664,Z4204⟩,⟨⟨(R u109 Z663 109),(R (R Z5579 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1980,(R Z7351 u16 16),Z1980,Z1980⟩,Z2991,(R (R (R Z4770 u8 8) u23 23) u87 87)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z6018,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2205 u74 74),(R Z7693 u92 92),(R Z2205 u74 74),(R Z2205 u74 74)⟩,(R u128 (R u124 Z3302 124) 128),(R (R (R Z4969 u23 23) u32 32) u87 87)⟩⟩,⟨⟨⟨Z139,(R Z5192 u78 78),Z139,Z139⟩,⟨Z1496,(R Z6851 u30 30),Z1496,Z1496⟩,(R u128 Z2480 128),Z3831⟩,⟨⟨Z397,(R Z5396 u20 20),Z397,Z397⟩,⟨Z1781,(R Z7200 u74 74),Z1781,Z1781⟩,(R u56 (R u22 Z2749 22) 56),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨Z772,Z5652,Z772,Z772⟩,⟨Z1996,(R Z7392 u16 16),Z1996,Z1996⟩,(R u128 (R u124 Z3090 124) 128),(R (R (R Z4820 u8 8) u23 23) u87 87)⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),(R Z6222 u74 74),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨(R u107 Z2232 107),(R Z7760 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3412,(R Z5002 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5063 u32 32) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1309,Z6406,Z1309,Z1309⟩,(R u124 (R u107 Z2274 107) 124),Z3500⟩,⟨⟨Z188,Z5239,Z188,Z188⟩,⟨(R (R Z1566 u78 78) u86 86),Z6935,(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,(R u49 Z2526 49),(R (R Z3980 u8 8) u78 78)⟩,⟨⟨(R u107 Z542 107),(R (R Z5530 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1884,(R Z7283 u74 74),Z1884,Z1884⟩,(R u56 Z2841 56),Z4552⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5731,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u56 Z2066 56),(R Z7459 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z4869 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z6578 u30 30),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,(R u109 Z2321 109),Z3642⟩,⟨⟨(R u22 Z257 22),(R Z5276 u32 32),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨Z1614,Z6990,Z1614,Z1614⟩,(R u49 Z2579 49),(R Z4142 u78 78)⟩,⟨⟨(R Z613 u74 74),(R (R Z5551 u23 23) u87 87),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1953,(R Z7321 u16 16),Z1953,Z1953⟩,(R Z2968 u60 60),(R (R Z4733 u8 8) u78 78)⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z5781 u32 32),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7598 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3234 u64 64),Z4924⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5151 u32 32) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1411 u92 92),(R Z6766 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3758⟩,⟨⟨(R Z347 u87 87),(R (R Z5353 u20 20) u32 32),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7175 u16 16) u74 74),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2677 u120 120),Z4220⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z5588 u32 32),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1984,(R (R Z7358 u16 16) u92 92),Z1984,Z1984⟩,(R u124 (R u107 Z3028 107) 124),(R Z4776 u8 8)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z6066 u30 30),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u43 Z2213 43),Z7723,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3318,(R (R Z4977 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5206 u20 20),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1501,Z6870,Z1501,Z1501⟩,(R u49 Z2496 49),Z3849⟩,⟨⟨(R Z404 u88 88),(R Z5411 u20 20),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u107 Z1815 107),(R Z7222 u74 74),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2777,(R (R Z4404 u23 23) u87 87)⟩,⟨⟨Z776,(R Z5664 u32 32),Z776,Z776⟩,⟨Z2035,(R Z7414 u30 30),Z2035,Z2035⟩,(R u45 Z3108 45),(R Z4827 u8 8)⟩,⟨⟨Z1254,(R Z6244 u16 16),Z1254,Z1254⟩,⟨(R u107 Z2237 107),(R Z7776 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3434,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5077 u20 20) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1316,Z6418,Z1316,Z1316⟩,(R u124 (R u107 Z2278 107) 124),Z3581⟩,⟨⟨(R u1 Z195 1),Z5250,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1571 u78 78) u86 86),Z6942,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,(R u49 Z2530 49),(R (R Z4010 u8 8) u32 32)⟩,⟨⟨(R u107 Z551 107),(R (R Z5534 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1888,(R Z7294 u16 16),Z1888,Z1888⟩,(R u56 (R u24 Z2850 24) 56),(R Z4572 u32 32)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5756 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2080,(R Z7492 u30 30),Z2080,Z2080⟩,Z3193,(R Z4896 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5115 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1361,(R Z6585 u30 30),Z1361,Z1361⟩,(R u109 Z2325 109),Z3680⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5297,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1621,(R Z7001 u30 30),Z1621,Z1621⟩,(R u113 Z2604 113),(R Z4160 u78 78)⟩,⟨⟨(R (R Z617 u74 74) u92 92),(R (R Z5561 u23 23) u87 87),(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,⟨(R Z1967 u46 46),(R Z7326 u16 16),(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R u124 Z2976 124),(R Z4750 u8 8)⟩,⟨⟨Z971,Z5837,Z971,Z971⟩,⟨Z2155,(R Z7602 u30 30),Z2155,Z2155⟩,(R u128 Z3241 128),Z4936⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5158 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R Z6777 u16 16),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,(R u109 (R u107 Z2420 107) 109),Z3762⟩,⟨⟨(R Z352 u87 87),(R (R Z5363 u20 20) u32 32),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1755,(R (R Z7184 u16 16) u74 74),Z1755,Z1755⟩,(R u113 Z2714 113),Z4250⟩,⟨⟨Z724,Z5607,Z724,Z724⟩,⟨Z1988,(R (R Z7365 u16 16) u30 30),Z1988,Z1988⟩,(R u107 Z3037 107),(R (R Z4791 u8 8) u20 20)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6118,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u43 Z2222 43),(R (R Z7733 u30 30) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3328,Z4982⟩⟩,⟨⟨⟨Z173,(R (R (R Z5225 u23 23) u32 32) u87 87),Z173,Z173⟩,⟨Z1509,(R Z6904 u74 74),Z1509,Z1509⟩,(R u113 Z2509 113),Z3873⟩,⟨⟨(R Z455 u74 74),(R (R (R Z5511 u23 23) u32 32) u87 87),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u107 Z1828 107),(R (R Z7239 u30 30) u74 74),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2784 u86 86) u120 120),(R Z4432 u32 32)⟩,⟨⟨Z811,(R Z5670 u32 32),Z811,Z811⟩,⟨Z2046,(R Z7434 u92 92),Z2046,Z2046⟩,(R u109 Z3137 109),(R Z4836 u8 8)⟩,⟨⟨Z1279,(R Z6284 u16 16),Z1279,Z1279⟩,⟨(R u107 Z2241 107),(R Z7782 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3455,(R Z5019 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5086 u20 20) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1323,Z6434,Z1323,Z1323⟩,(R (R u45 Z2312 45) u46 46),Z3595⟩,⟨⟨(R u65 Z227 65),Z5259,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1588,(R Z6962 u30 30),Z1588,Z1588⟩,(R u113 Z2551 113),(R Z4052 u78 78)⟩,⟨⟨(R u107 Z558 107),(R (R Z5541 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u109 Z1918 109),(R Z7300 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 (R u24 Z2859 24) 56),Z4600⟩,⟨⟨Z924,(R Z5766 u32 32),Z924,Z924⟩,⟨Z2088,(R Z7578 u92 92),Z2088,Z2088⟩,(R u128 Z3198 128),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5127 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1371,(R Z6592 u30 30),Z1371,Z1371⟩,(R u109 Z2356 109),Z3710⟩,⟨⟨Z300,(R (R (R Z5329 u20 20) u23 23) u87 87),Z300,Z300⟩,⟨(R u128 Z1655 128),(R Z7005 u30 30),(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R u113 Z2617 113),(R Z4188 u78 78)⟩,⟨⟨(R u45 Z634 45),(R (R Z5571 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1973,(R (R Z7343 u16 16) u92 92),Z1973,Z1973⟩,(R u124 Z2986 124),(R (R Z4757 u8 8) u78 78)⟩,⟨⟨Z1018,(R Z5994 u30 30),Z1018,Z1018⟩,⟨(R Z2180 u46 46),Z7614,(R Z2180 u46 46),(R Z2180 u46 46)⟩,(R u128 (R u124 Z3291 124) 128),(R Z4950 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5173 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1491 u30 30),Z6833,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R (R Z2457 u16 16) u46 46),Z3823⟩,⟨⟨Z388,(R (R Z5380 u20 20) u32 32),Z388,Z388⟩,⟨Z1774,(R Z7191 u74 74),Z1774,Z1774⟩,(R u113 Z2726 113),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R Z749 u16 16),Z5617,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1992,(R Z7373 u16 16),Z1992,Z1992⟩,(R u107 Z3045 107),(R (R (R Z4815 u8 8) u23 23) u87 87)⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),(R Z6182 u74 74),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨(R u107 Z2227 107),(R (R Z7739 u30 30) u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3357,Z4990⟩⟩,⟨⟨⟨Z178,(R (R Z5229 u23 23) u87 87),Z178,Z178⟩,⟨Z1515,(R Z6913 u74 74),Z1515,Z1515⟩,(R u113 Z2513 113),Z3878⟩,⟨⟨Z475,(R (R Z5519 u23 23) u87 87),Z475,Z475⟩,⟨Z1841,(R (R Z7253 u74 74) u92 92),Z1841,Z1841⟩,(R u56 Z2795 56),Z4480⟩,⟨⟨Z821,Z5691,Z821,Z821⟩,⟨Z2051,(R (R Z7444 u30 30) u92 92),Z2051,Z2051⟩,(R u109 Z3145 109),(R (R Z4849 u8 8) u32 32)⟩,⟨⟨Z1286,Z6308,Z1286,Z1286⟩,⟨(R u43 Z2246 43),(R Z7788 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3462,Z5029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5057 u20 20) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1305,Z6342,Z1305,Z1305⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7837,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3495⟩,⟨⟨Z185,Z5236,Z185,Z185⟩,⟨Z1549,(R (R Z6923 u16 16) u30 30),Z1549,Z1549⟩,(R u113 Z2521 113),Z3884⟩,⟨⟨(R u43 Z519 43),(R (R Z5525 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1875,(R (R Z7262 u30 30) u74 74),Z1875,Z1875⟩,(R (R Z2836 u87 87) u120 120),(R Z4514 u32 32)⟩,⟨⟨(R Z829 u78 78),(R Z5715 u32 32),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z2060,(R Z7455 u30 30),Z2060,Z2060⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4861 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5105 u23 23) u32 32) u78 78) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1351,(R Z6554 u92 92),Z1351,Z1351⟩,(R u109 Z2317 109),Z3637⟩,⟨⟨(R u65 Z239 65),(R Z5270 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1608,(R Z6982 u92 92),Z1608,Z1608⟩,(R u113 Z2556 113),Z4120⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5546 u23 23) u32 32) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u109 Z1936 109),(R Z7307 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2942,Z4704⟩,⟨⟨(R Z934 u86 86),(R Z5774 u32 32),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z2100 u120 120),(R Z7593 u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3209,(R Z4919 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5146 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1408 u92 92),(R Z6722 u30 30),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2363 109),Z3735⟩,⟨⟨Z331,(R (R Z5342 u20 20) u32 32),Z331,Z331⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7064 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u124 Z2669 124),Z4206⟩,⟨⟨(R u109 Z664 109),(R (R Z5580 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1981,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1981,Z1981⟩,Z2997,(R Z4771 u8 8)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z6034 u74 74),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2206 u74 74),(R Z7695 u92 92),(R Z2206 u74 74),(R Z2206 u74 74)⟩,(R u128 (R u124 Z3303 124) 128),(R (R Z4972 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5194 u20 20) u23 23) u87 87),Z141,Z141⟩,⟨Z1497,(R Z6852 u30 30),Z1497,Z1497⟩,(R u128 Z2481 128),Z3843⟩,⟨⟨(R Z400 u88 88),(R Z5401 u20 20),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1782,(R Z7216 u74 74),Z1782,Z1782⟩,(R u56 (R u22 Z2750 22) 56),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z773,(R Z5653 u32 32),Z773,Z773⟩,⟨Z2017,(R Z7393 u16 16),Z2017,Z2017⟩,(R u128 (R u124 Z3095 124) 128),(R (R (R Z4821 u8 8) u23 23) u87 87)⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),(R Z6234 u16 16),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u107 Z2233 107),(R Z7763 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3418,Z5003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5071 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1310,(R Z6410 u92 92),Z1310,Z1310⟩,(R u107 Z2275 107),Z3505⟩,⟨⟨Z190,Z5245,Z190,Z190⟩,⟨(R Z1568 u78 78),(R Z6936 u92 92),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R u49 Z2527 49),(R Z3984 u8 8)⟩,⟨⟨(R u107 Z545 107),(R (R Z5531 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1885,(R Z7284 u74 74),Z1885,Z1885⟩,(R u56 Z2843 56),(R Z4556 u32 32)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5746,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2076,Z7468,Z2076,Z2076⟩,(R u128 Z3185 128),(R Z4876 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z6580 u30 30),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,(R u109 Z2322 109),Z3672⟩,⟨⟨(R u22 Z267 22),Z5284,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1617,(R (R Z6992 u30 30) u92 92),Z1617,Z1617⟩,(R u49 Z2588 49),(R Z4144 u78 78)⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R (R Z5558 u23 23) u87 87),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,⟨Z1956,(R (R Z7322 u16 16) u92 92),Z1956,Z1956⟩,(R Z2970 u60 60),(R (R (R Z4737 u8 8) u23 23) u87 87)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5788 u32 32),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7599 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3235 u64 64),Z4926⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5152 u32 32) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1412,(R (R Z6770 u16 16) u30 30),Z1412,Z1412⟩,(R u45 (R u43 Z2395 43) 45),Z3759⟩,⟨⟨(R Z349 u87 87),(R Z5354 u20 20),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1731,(R (R Z7177 u16 16) u74 74),Z1731,Z1731⟩,(R u113 Z2708 113),Z4232⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z5590,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1985,(R (R Z7360 u16 16) u92 92),Z1985,Z1985⟩,(R u124 (R u107 Z3031 107) 124),(R Z4777 u8 8)⟩,⟨⟨Z1088,(R Z6068 u30 30),Z1088,Z1088⟩,⟨(R u43 Z2214 43),Z7724,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3324,(R (R Z4978 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z5222 u23 23) u87 87),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1503,Z6872,Z1503,Z1503⟩,(R u113 Z2506 113),Z3861⟩,⟨⟨(R Z405 u88 88),(R Z5417 u20 20),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u107 Z1818 107),(R Z7223 u74 74),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2781 u120 120),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨Z808,(R Z5665 u32 32),Z808,Z808⟩,⟨Z2041,Z7415,Z2041,Z2041⟩,(R u45 Z3115 45),(R (R Z4828 u8 8) u32 32)⟩,⟨⟨Z1255,(R Z6252 u16 16),Z1255,Z1255⟩,⟨(R u107 Z2238 107),(R Z7777 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3451,(R Z5013 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5078 u20 20) u32 32) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1317,Z6422,Z1317,Z1317⟩,(R u45 Z2309 45),Z3585⟩,⟨⟨(R u65 Z221 65),Z5253,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1572,Z6944,Z1572,Z1572⟩,(R u49 Z2531 49),(R (R Z4012 u8 8) u32 32)⟩,⟨⟨(R u107 Z554 107),(R (R Z5536 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1889,(R Z7296 u16 16),Z1889,Z1889⟩,(R u56 Z2852 56),(R Z4584 u32 32)⟩,⟨⟨Z883,(R Z5759 u32 32),Z883,Z883⟩,⟨Z2082,(R Z7513 u30 30),Z2082,Z2082⟩,(R u128 Z3195 128),(R Z4897 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5122 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1362,(R Z6586 u30 30),Z1362,Z1362⟩,(R u109 Z2326 109),Z3682⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z5305,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1622 u87 87),(R Z7002 u30 30),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2605 113),(R Z4166 u78 78)⟩,⟨⟨Z618,(R (R Z5565 u23 23) u87 87),Z618,Z618⟩,⟨(R Z1968 u46 46),(R Z7327 u16 16),(R Z1968 u46 46),(R Z1968 u46 46)⟩,Z2979,(R (R Z4751 u8 8) u78 78)⟩,⟨⟨(R Z984 u87 87),Z5868,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2175,(R Z7603 u30 30),Z2175,Z2175⟩,(R u128 Z3242 128),(R (R Z4942 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5160 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1466,(R Z6784 u30 30),Z1466,Z1466⟩,(R u109 (R u107 Z2421 107) 109),Z3763⟩,⟨⟨Z381,(R Z5368 u20 20),Z381,Z381⟩,⟨Z1756,(R (R Z7185 u16 16) u74 74),Z1756,Z1756⟩,(R u113 Z2719 113),Z4252⟩,⟨⟨(R Z746 u16 16),(R Z5609 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1989,(R (R Z7366 u16 16) u30 30),Z1989,Z1989⟩,(R u107 Z3041 107),(R (R Z4794 u8 8) u20 20)⟩,⟨⟨(R Z1093 u86 86),(R (R Z6172 u16 16) u74 74),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z2224 43),(R (R Z7735 u30 30) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3351,Z4983⟩⟩,⟨⟨⟨Z175,(R (R Z5226 u23 23) u87 87),Z175,Z175⟩,⟨Z1510,(R Z6906 u74 74),Z1510,Z1510⟩,(R u113 Z2510 113),Z3874⟩,⟨⟨Z466,(R (R Z5514 u23 23) u87 87),Z466,Z466⟩,⟨(R u107 Z1830 107),(R Z7244 u74 74),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2785 u86 86),Z4468⟩,⟨⟨Z812,(R Z5671 u32 32),Z812,Z812⟩,⟨Z2047,(R Z7435 u30 30),Z2047,Z2047⟩,(R u109 Z3139 109),(R Z4837 u8 8)⟩,⟨⟨Z1281,(R Z6288 u16 16),Z1281,Z1281⟩,⟨Z2242,(R Z7783 u30 30),Z2242,Z2242⟩,Z3456,(R Z5020 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5087 u20 20) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1327,Z6438,Z1327,Z1327⟩,(R u109 Z2313 109),Z3613⟩,⟨⟨(R u65 Z231 65),Z5266,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1591,Z6963,Z1591,Z1591⟩,(R u113 Z2552 113),Z4056⟩,⟨⟨Z559,(R (R (R Z5542 u23 23) u32 32) u87 87),Z559,Z559⟩,⟨(R u109 Z1924 109),(R Z7301 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R u56 Z2861 56) u64 64),Z4616⟩,⟨⟨(R Z930 u86 86),(R Z5767 u32 32),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z2090,Z7584,Z2090,Z2090⟩,(R u128 Z3199 128),(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5128 u32 32) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1383,(R Z6594 u30 30),Z1383,Z1383⟩,(R u109 Z2357 109),Z3713⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R (R Z5330 u20 20) u23 23) u32 32) u87 87),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u128 Z1661 128),(R Z7006 u30 30),(R u128 Z1661 128),(R u128 Z1661 128)⟩,Z2628,(R Z4192 u20 20)⟩,⟨⟨(R u109 Z657 109),(R (R Z5572 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1975,(R (R Z7344 u16 16) u30 30),Z1975,Z1975⟩,(R u124 Z2987 124),(R (R Z4761 u8 8) u78 78)⟩,⟨⟨Z1019,(R Z5996 u30 30),Z1019,Z1019⟩,⟨Z2202,Z7625,Z2202,Z2202⟩,(R u128 Z3294 128),(R (R Z4966 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5177 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1493,(R Z6842 u92 92),Z1493,Z1493⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3827⟩,⟨⟨Z390,(R (R Z5381 u20 20) u32 32),Z390,Z390⟩,⟨Z1775,(R (R Z7192 u74 74) u92 92),Z1775,Z1775⟩,Z2731,(R (R (R Z4382 u23 23) u32 32) u87 87)⟩,⟨⟨Z758,Z5630,Z758,Z758⟩,⟨Z1993,(R Z7384 u16 16),Z1993,Z1993⟩,(R u128 (R u124 Z3079 124) 128),(R (R (R (R Z4816 u8 8) u23 23) u32 32) u87 87)⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),(R (R Z6198 u30 30) u74 74),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u107 Z2228 107),(R Z7754 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3359,Z4991⟩⟩,⟨⟨⟨Z179,(R (R Z5230 u23 23) u87 87),Z179,Z179⟩,⟨Z1516,(R Z6915 u74 74),Z1516,Z1516⟩,(R u113 Z2515 113),Z3879⟩,⟨⟨Z478,(R (R Z5520 u23 23) u87 87),Z478,Z478⟩,⟨Z1849,(R (R Z7255 u74 74) u92 92),Z1849,Z1849⟩,Z2827,Z4484⟩,⟨⟨Z822,Z5700,Z822,Z822⟩,⟨(R u56 Z2052 56),(R Z7449 u92 92),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u109 Z3147 109),(R Z4857 u8 8)⟩,⟨⟨Z1287,(R Z6314 u30 30),Z1287,Z1287⟩,⟨(R u43 Z2247 43),(R Z7791 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3465,Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1306,Z6344,Z1306,Z1306⟩,⟨(R u107 Z2272 107),Z7843,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3496⟩,⟨⟨Z186,(R Z5237 u32 32),Z186,Z186⟩,⟨Z1552,(R Z6928 u16 16),Z1552,Z1552⟩,Z2522,Z3885⟩,⟨⟨(R u43 Z522 43),(R (R Z5526 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1876,(R (R Z7263 u30 30) u74 74),Z1876,Z1876⟩,(R (R Z2837 u87 87) u120 120),(R Z4516 u32 32)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5716 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u56 Z2061 56),(R Z7456 u30 30),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z4866 u8 8) u32 32)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5106 u23 23) u78 78) u87 87),Z35,Z35⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z6574 u30 30),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,(R u109 Z2319 109),Z3639⟩,⟨⟨Z244,(R Z5271 u32 32),Z244,Z244⟩,⟨Z1610,(R Z6983 u30 30),Z1610,Z1610⟩,(R u113 Z2557 113),(R Z4124 u78 78)⟩,⟨⟨Z596,(R (R (R Z5549 u23 23) u32 32) u87 87),Z596,Z596⟩,⟨Z1943,(R (R Z7311 u16 16) u30 30),Z1943,Z1943⟩,Z2946,Z4708⟩,⟨⟨Z936,(R Z5777 u32 32),Z936,Z936⟩,⟨(R Z2101 u120 120),(R Z7595 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3211,(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z5147 u78 78),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1409 u92 92),Z6725,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 (R u43 Z2383 43) 45),Z3741⟩,⟨⟨Z333,(R Z5350 u20 20),Z333,Z333⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7141 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2670,Z4208⟩,⟨⟨(R Z665 u78 78),(R (R Z5586 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1982,(R (R Z7355 u16 16) u92 92),Z1982,Z1982⟩,Z2999,(R Z4772 u8 8)⟩,⟨⟨(R Z1039 u92 92),Z6050,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u43 Z2210 43),(R Z7697 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u128 (R u124 Z3309 124) 128),(R (R Z4973 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z5199 u20 20),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1498,(R Z6853 u30 30),Z1498,Z1498⟩,Z2483,Z3847⟩,⟨⟨(R Z402 u88 88),(R Z5407 u20 20),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u43 Z1789 43),(R (R Z7217 u74 74) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u22 Z2754 22),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨Z774,Z5661,Z774,Z774⟩,⟨Z2020,Z7412,Z2020,Z2020⟩,(R u124 (R Z3102 u92 92) 124),(R (R (R Z4824 u8 8) u23 23) u87 87)⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),(R Z6236 u16 16),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨(R u107 Z2234 107),(R Z7764 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3420,Z5004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5074 u20 20) u23 23) u78 78) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1311,(R Z6414 u30 30),Z1311,Z1311⟩,(R u124 (R u107 Z2276 107) 124),Z3553⟩,⟨⟨Z191,Z5246,Z191,Z191⟩,⟨(R (R Z1569 u78 78) u86 86),(R Z6937 u30 30),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,(R u49 Z2528 49),(R (R (R Z3996 u8 8) u23 23) u87 87)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5532 u23 23) u32 32) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1886,(R Z7287 u74 74),Z1886,Z1886⟩,(R u56 (R u24 Z2844 24) 56),(R Z4560 u32 32)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5752,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2077,Z7469,Z2077,Z2077⟩,(R u128 Z3186 128),(R Z4878 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z6582 u30 30),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,(R u109 Z2323 109),Z3675⟩,⟨⟨Z277,Z5290,Z277,Z277⟩,⟨(R Z1619 u87 87),(R Z6997 u92 92),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2602 113),(R (R Z4152 u32 32) u78 78)⟩,⟨⟨(R (R Z615 u74 74) u92 92),(R (R Z5559 u23 23) u87 87),(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨Z1962,(R (R Z7323 u16 16) u30 30),Z1962,Z1962⟩,Z2971,(R (R Z4741 u8 8) u32 32)⟩,⟨⟨(R Z960 u20 20),Z5816,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7600 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3236 u64 64),Z4929⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5155 u32 32) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1416,(R Z6772 u16 16),Z1416,Z1416⟩,(R u109 (R u107 Z2409 107) 109),Z3760⟩,⟨⟨(R Z350 u87 87),(R Z5358 u20 20),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1742,(R (R (R Z7178 u16 16) u74 74) u92 92),Z1742,Z1742⟩,(R u113 Z2712 113),Z4236⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z5596,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1986,(R (R Z7363 u16 16) u30 30),Z1986,Z1986⟩,(R u124 (R u107 Z3033 107) 124),(R Z4783 u8 8)⟩,⟨⟨(R (R Z1089 u86 86) u87 87),Z6086,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u43 Z2217 43),Z7727,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3325,Z4979⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z5223 u23 23) u87 87),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1506,(R (R Z6901 u16 16) u74 74),Z1506,Z1506⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨(R u1 Z414 1),(R (R Z5509 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u107 Z1819 107),(R Z7225 u74 74),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2782 u86 86) u120 120),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨Z809,(R Z5666 u32 32),Z809,Z809⟩,⟨Z2043,Z7419,Z2043,Z2043⟩,(R u45 Z3121 45),(R Z4830 u8 8)⟩,⟨⟨Z1275,(R (R Z6258 u16 16) u30 30),Z1275,Z1275⟩,⟨(R u107 Z2239 107),(R Z7778 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3452,(R Z5014 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5079 u20 20) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1321,Z6426,Z1321,Z1321⟩,(R u45 Z2310 45),Z3589⟩,⟨⟨(R u65 Z225 65),Z5256,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1584,Z6960,Z1584,Z1584⟩,(R u49 Z2532 49),(R Z4032 u8 8)⟩,⟨⟨(R u107 Z556 107),(R (R Z5537 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1890,(R (R Z7297 u16 16) u92 92),Z1890,Z1890⟩,(R u56 (R u24 Z2853 24) 56),(R Z4586 u32 32)⟩,⟨⟨(R Z907 u20 20),(R Z5760 u32 32),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2084,(R Z7533 u30 30),Z2084,Z2084⟩,(R u128 Z3196 128),(R Z4903 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5125 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1365,(R Z6588 u30 30),Z1365,Z1365⟩,(R u109 Z2327 109),Z3684⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5312,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1624 u87 87),(R Z7003 u30 30),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u113 Z2613 113),(R Z4168 u78 78)⟩,⟨⟨(R u45 Z622 45),(R (R Z5567 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1970,(R Z7328 u16 16),Z1970,Z1970⟩,(R u124 Z2984 124),(R (R (R (R Z4754 u8 8) u23 23) u78 78) u87 87)⟩,⟨⟨(R Z985 u87 87),(R Z5890 u16 16),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z2177 u46 46),Z7612,(R Z2177 u46 46),(R Z2177 u46 46)⟩,(R u128 Z3246 128),(R Z4943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5164 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1477,(R Z6809 u30 30),Z1477,Z1477⟩,Z2435,Z3764⟩,⟨⟨Z383,(R Z5372 u20 20),Z383,Z383⟩,⟨Z1768,(R (R Z7186 u16 16) u74 74),Z1768,Z1768⟩,(R u113 Z2720 113),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨(R Z747 u16 16),(R Z5612 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1990,(R (R Z7367 u16 16) u30 30),Z1990,Z1990⟩,(R u107 Z3042 107),(R (R (R Z4813 u8 8) u23 23) u87 87)⟩,⟨⟨(R Z1094 u87 87),(R Z6174 u74 74),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z2225 43),(R (R Z7737 u30 30) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3352,Z4986⟩⟩,⟨⟨⟨Z176,(R (R Z5227 u23 23) u87 87),Z176,Z176⟩,⟨Z1513,(R (R Z6907 u74 74) u92 92),Z1513,Z1513⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨Z471,(R (R Z5515 u23 23) u87 87),Z471,Z471⟩,⟨Z1833,(R Z7246 u74 74),Z1833,Z1833⟩,(R (R Z2786 u86 86) u120 120),(R Z4474 u32 32)⟩,⟨⟨Z813,Z5685,Z813,Z813⟩,⟨Z2048,Z7440,Z2048,Z2048⟩,(R u109 Z3141 109),(R (R Z4839 u8 8) u32 32)⟩,⟨⟨Z1283,Z6298,Z1283,Z1283⟩,⟨(R u43 Z2243 43),(R Z7784 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3458,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1338,Z6442,Z1338,Z1338⟩,(R u109 Z2314 109),Z3620⟩,⟨⟨(R u65 Z232 65),Z5267,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1599,Z6964,Z1599,Z1599⟩,(R u113 Z2553 113),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z565,(R (R (R Z5543 u23 23) u32 32) u87 87),Z565,Z565⟩,⟨(R u109 Z1925 109),(R Z7302 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2898 49),Z4620⟩,⟨⟨(R Z931 u86 86),(R Z5769 u32 32),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z2093,Z7586,Z2093,Z2093⟩,(R u128 Z3200 128),(R Z4909 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5130 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1403,(R Z6596 u30 30),Z1403,Z1403⟩,(R u109 Z2358 109),Z3716⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R Z5333 u20 20) u23 23) u87 87),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u128 Z1667 128),(R Z7007 u30 30),(R u128 Z1667 128),(R u128 Z1667 128)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4198 u23 23) u87 87)⟩,⟨⟨(R u109 Z659 109),(R (R Z5575 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1976,(R Z7347 u16 16),Z1976,Z1976⟩,(R u124 Z2988 124),(R (R Z4763 u8 8) u78 78)⟩,⟨⟨Z1025,Z6006,Z1025,Z1025⟩,⟨(R Z2203 u74 74),Z7628,(R Z2203 u74 74),(R Z2203 u74 74)⟩,(R u128 (R u124 Z3296 124) 128),(R (R Z4967 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5185 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1494,(R Z6849 u30 30),Z1494,Z1494⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3829⟩,⟨⟨Z392,(R Z5385 u20 20),Z392,Z392⟩,⟨Z1779,(R (R Z7193 u30 30) u74 74),Z1779,Z1779⟩,Z2734,(R (R (R Z4384 u23 23) u32 32) u87 87)⟩,⟨⟨Z761,Z5631,Z761,Z761⟩,⟨Z1994,(R Z7388 u16 16),Z1994,Z1994⟩,(R u128 (R u124 Z3083 124) 128),(R (R (R Z4817 u8 8) u23 23) u87 87)⟩,⟨⟨(R u22 Z1101 22),(R (R Z6200 u30 30) u74 74),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u107 Z2229 107),(R Z7755 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3382,Z4997⟩⟩,⟨⟨⟨Z181,(R (R Z5233 u23 23) u87 87),Z181,Z181⟩,⟨Z1517,(R Z6917 u16 16),Z1517,Z1517⟩,(R u113 Z2516 113),Z3880⟩,⟨⟨Z483,(R (R Z5521 u23 23) u87 87),Z483,Z483⟩,⟨Z1850,(R (R Z7257 u30 30) u74 74),Z1850,Z1850⟩,Z2830,Z4494⟩,⟨⟨(R Z825 u78 78),Z5701,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z2054,(R Z7451 u92 92),Z2054,Z2054⟩,(R u109 Z3150 109),(R Z4858 u8 8)⟩,⟨⟨Z1293,(R Z6316 u30 30),Z1293,Z1293⟩,⟨(R u43 Z2249 43),(R Z7792 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3467,Z5035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5062 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1307,Z6350,Z1307,Z1307⟩,(R u107 Z2273 107),Z3498⟩,⟨⟨Z187,Z5238,Z187,Z187⟩,⟨Z1558,Z6933,Z1558,Z1558⟩,(R u49 Z2525 49),Z3886⟩,⟨⟨(R u43 Z531 43),(R (R Z5527 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1879,(R Z7280 u74 74),Z1879,Z1879⟩,(R (R Z2838 u87 87) u120 120),Z4550⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5730,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u56 Z2063 56),(R Z7457 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4867 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1355 u92 92),(R Z6576 u30 30),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2320 109),Z3641⟩,⟨⟨Z247,(R Z5275 u32 32),Z247,Z247⟩,⟨Z1611,Z6988,Z1611,Z1611⟩,(R u113 Z2558 113),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R (R Z5550 u23 23) u32 32) u87 87),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨Z1950,(R Z7316 u16 16),Z1950,Z1950⟩,Z2965,Z4732⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z5778 u32 32),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7597 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3232 u64 64),(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5149 u32 32) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1410 u92 92),(R Z6758 u74 74),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 (R u43 Z2393 43) 45),Z3756⟩,⟨⟨Z335,(R Z5351 u20 20),Z335,Z335⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7173 u16 16) u74 74),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u124 Z2674 124),(R Z4216 u32 32)⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5587,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1983,(R (R Z7356 u16 16) u92 92),Z1983,Z1983⟩,(R u43 Z3018 43),(R (R Z4774 u8 8) u32 32)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z6062 u92 92),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u43 Z2212 43),(R Z7703 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 (R Z3314 u120 120) 128),(R (R Z4974 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5203 u20 20),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1500,Z6863,Z1500,Z1500⟩,(R u49 Z2490 49),Z3848⟩,⟨⟨(R Z403 u88 88),(R Z5410 u20 20),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1807,(R (R Z7218 u30 30) u74 74),Z1807,Z1807⟩,Z2768,(R (R Z4402 u23 23) u87 87)⟩,⟨⟨Z775,(R Z5663 u32 32),Z775,Z775⟩,⟨Z2021,(R Z7413 u92 92),Z2021,Z2021⟩,Z3105,(R (R (R Z4825 u8 8) u23 23) u87 87)⟩,⟨⟨(R u22 Z1114 22),(R Z6242 u16 16),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z2236 107),(R Z7772 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3433,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5076 u20 20) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1315,(R Z6416 u30 30),Z1315,Z1315⟩,(R u107 Z2277 107),Z3579⟩,⟨⟨Z194,(R Z5248 u32 32),Z194,Z194⟩,⟨(R (R Z1570 u78 78) u86 86),Z6938,(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,(R u49 Z2529 49),(R Z4004 u8 8)⟩,⟨⟨(R u107 Z548 107),(R (R Z5533 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1887,(R Z7288 u74 74),Z1887,Z1887⟩,(R u56 (R u24 Z2847 24) 56),(R Z4568 u32 32)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5754 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2079,Z7484,Z2079,Z2079⟩,(R u128 Z3188 128),(R Z4882 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1360,(R Z6584 u30 30),Z1360,Z1360⟩,(R u109 Z2324 109),Z3677⟩,⟨⟨Z286,Z5291,Z286,Z286⟩,⟨(R Z1620 u87 87),(R Z6999 u92 92),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u113 Z2603 113),(R Z4156 u78 78)⟩,⟨⟨(R Z616 u92 92),(R (R Z5560 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1964 u46 46),(R Z7325 u16 16),(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R u124 Z2975 124),(R Z4746 u8 8)⟩,⟨⟨Z970,Z5830,Z970,Z970⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7601 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z3239 128),Z4935⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5156 u32 32) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1436 u32 32) u60 60),(R Z6775 u16 16),(R (R Z1436 u32 32) u60 60),(R (R Z1436 u32 32) u60 60)⟩,(R u109 (R u107 Z2419 107) 109),Z3761⟩,⟨⟨(R Z351 u87 87),(R Z5361 u20 20),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1754,(R (R (R Z7179 u16 16) u30 30) u74 74),Z1754,Z1754⟩,(R u113 Z2713 113),Z4248⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z5597,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1987,(R (R Z7364 u16 16) u30 30),Z1987,Z1987⟩,(R u124 (R u107 Z3035 107) 124),(R (R (R Z4789 u8 8) u20 20) u32 32)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z6094,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u43 Z2218 43),Z7728,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3326,(R Z4981 u32 32)⟩⟩,⟨⟨⟨Z172,(R (R Z5224 u23 23) u87 87),Z172,Z172⟩,⟨Z1507,(R Z6902 u74 74),Z1507,Z1507⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨(R u65 Z449 65),(R (R Z5510 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1827 107),(R (R Z7238 u74 74) u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2783 u86 86) u120 120),(R (R Z4420 u23 23) u87 87)⟩,⟨⟨Z810,(R Z5667 u32 32),Z810,Z810⟩,⟨Z2044,Z7421,Z2044,Z2044⟩,(R u109 Z3134 109),(R Z4833 u8 8)⟩,⟨⟨Z1278,(R (R Z6260 u16 16) u30 30),Z1278,Z1278⟩,⟨(R u107 Z2240 107),(R Z7779 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3454,(R Z5015 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5083 u20 20) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1322,Z6430,Z1322,Z1322⟩,(R u45 Z2311 45),Z3591⟩,⟨⟨(R u65 Z226 65),(R Z5258 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1585,(R Z6961 u92 92),Z1585,Z1585⟩,(R u113 Z2549 113),(R Z4048 u8 8)⟩,⟨⟨(R u107 Z557 107),(R (R Z5540 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u45 Z1892 45),(R (R Z7298 u16 16) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 (R u24 Z2856 24) 56),(R Z4588 u32 32)⟩,⟨⟨Z923,(R Z5761 u32 32),Z923,Z923⟩,⟨Z2086,(R Z7535 u30 30),Z2086,Z2086⟩,(R u128 Z3197 128),(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5126 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1367,(R Z6590 u30 30),Z1367,Z1367⟩,(R u109 Z2328 109),Z3708⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z5328 u20 20) u23 23) u87 87),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1654,(R Z7004 u30 30),Z1654,Z1654⟩,(R u113 Z2614 113),(R Z4184 u78 78)⟩,⟨⟨(R u45 Z628 45),(R (R Z5570 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1972,(R Z7330 u16 16),Z1972,Z1972⟩,(R u124 Z2985 124),(R (R Z4755 u8 8) u78 78)⟩,⟨⟨(R Z988 u87 87),Z5978,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z2178 u46 46),Z7613,(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3263,(R Z4946 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5171 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1489 u30 30),Z6812,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R (R Z2456 u46 46) u64 64),Z3800⟩,⟨⟨Z384,(R (R Z5377 u20 20) u32 32),Z384,Z384⟩,⟨Z1771,(R Z7189 u74 74),Z1771,Z1771⟩,(R u113 Z2725 113),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R Z748 u16 16),(R Z5615 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1991,(R Z7371 u16 16),Z1991,Z1991⟩,(R u107 Z3044 107),(R (R (R Z4814 u8 8) u23 23) u87 87)⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),(R Z6176 u74 74),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u107 Z2226 107),(R (R Z7738 u30 30) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3355,Z4989⟩⟩,⟨⟨⟨Z177,(R (R Z5228 u23 23) u87 87),Z177,Z177⟩,⟨Z1514,(R (R Z6908 u30 30) u74 74),Z1514,Z1514⟩,(R u113 Z2512 113),Z3876⟩,⟨⟨Z472,(R (R Z5516 u23 23) u87 87),Z472,Z472⟩,⟨Z1837,(R (R (R Z7248 u30 30) u74 74) u92 92),Z1837,Z1837⟩,Z2787,(R Z4476 u32 32)⟩,⟨⟨Z820,Z5686,Z820,Z820⟩,⟨Z2049,Z7442,Z2049,Z2049⟩,(R u109 Z3143 109),(R Z4844 u8 8)⟩,⟨⟨Z1284,Z6306,Z1284,Z1284⟩,⟨(R u43 Z2244 43),(R Z7787 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3460,Z5028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1340,Z6518,Z1340,Z1340⟩,(R u109 Z2315 109),Z3632⟩,⟨⟨(R u65 Z233 65),(R Z5268 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1601,Z6967,Z1601,Z1601⟩,(R u113 Z2554 113),(R Z4084 u32 32)⟩,⟨⟨Z579,(R (R (R Z5544 u23 23) u32 32) u87 87),Z579,Z579⟩,⟨(R u109 Z1930 109),(R Z7303 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2902 49),Z4648⟩,⟨⟨(R Z932 u86 86),(R Z5772 u32 32),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z2096 u120 120),(R (R Z7588 u30 30) u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3202,(R (R Z4911 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5136 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1404,Z6662,Z1404,Z1404⟩,(R u109 Z2360 109),Z3718⟩,⟨⟨Z328,(R (R (R Z5335 u20 20) u23 23) u87 87),Z328,Z328⟩,⟨(R (R Z1672 u88 88) u92 92),Z7027,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R u124 Z2663 124),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R u109 Z660 109),(R (R Z5576 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1979,(R Z7349 u16 16),Z1979,Z1979⟩,Z2990,(R (R Z4767 u8 8) u78 78)⟩,⟨⟨Z1031,Z6008,Z1031,Z1031⟩,⟨(R Z2204 u74 74),(R (R Z7688 u30 30) u92 92),(R Z2204 u74 74),(R Z2204 u74 74)⟩,(R u128 (R u124 Z3297 124) 128),(R (R Z4968 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5186 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1495,(R Z6850 u30 30),Z1495,Z1495⟩,(R u128 Z2477 128),Z3830⟩,⟨⟨Z394,(R Z5395 u20 20),Z394,Z394⟩,⟨Z1780,(R Z7198 u74 74),Z1780,Z1780⟩,(R u56 Z2748 56),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨Z764,Z5645,Z764,Z764⟩,⟨Z1995,(R Z7389 u16 16),Z1995,Z1995⟩,(R u128 (R u124 Z3089 124) 128),(R (R (R Z4818 u8 8) u23 23) u87 87)⟩,⟨⟨(R u22 Z1102 22),(R Z6218 u74 74),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u107 Z2230 107),(R Z7759 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3388,Z5001⟩⟩,⟨⟨⟨Z182,(R (R Z5234 u23 23) u87 87),Z182,Z182⟩,⟨Z1518,(R Z6919 u16 16),Z1518,Z1518⟩,(R u113 Z2517 113),Z3881⟩,⟨⟨Z484,(R (R (R Z5522 u23 23) u32 32) u87 87),Z484,Z484⟩,⟨Z1853,(R (R Z7259 u30 30) u74 74),Z1853,Z1853⟩,(R Z2834 u120 120),Z4496⟩,⟨⟨(R Z826 u78 78),Z5707,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u56 Z2055 56),(R Z7453 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u109 Z3151 109),(R (R Z4859 u8 8) u32 32)⟩,⟨⟨Z1302,Z6322,Z1302,Z1302⟩,⟨(R u107 Z2269 107),Z7833,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3488,Z5050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20150 ok20150)
