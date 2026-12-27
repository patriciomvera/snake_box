import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s36095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 57349) (lf 57349)) (node (lf 97318121808009) (lf 1144050653250650140) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302214667) (lf 9372081032898448162936) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930661) (lf 936852088397889584) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900812293645844612) (lf 3506557) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040419471) (lf 136350717116456) (lf 16040419471) (lf 16040419471)) (node (lf 16174948553) (lf 7010555456314998652936) (lf 16174948553) (lf 16174948553)) (lf 132507057856721)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (node (lf 11511308769138242388008) (lf 139650057355316) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510321749) (lf 855771900063236116) (lf 6510321749) (lf 6510321749)) (lf 8255266875)) (node (node (lf 123158188531870) (lf 1080956277062172700) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691421873) (lf 7600923351756606799930) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676901) (lf 747687701855387684) (lf 15906676901) (lf 15906676901)) (lf 3440925))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 1116987276192055326) (lf 15772000427) (lf 15772000427)) (node (lf 15906611409) (lf 122606687027238) (lf 15906611409) (lf 15906611409)) (node (lf 139104127590573) (lf 11945836594) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7453250302387237781643) (lf 116559171977244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667154984) (lf 9298167911833444024360) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 729159) (lf 846754804666581004) (lf 729159) (lf 729159)) (lf 16980582643)) (node (node (lf 1302679) (lf 17046683715) (lf 1302679) (lf 1302679)) (node (lf 138001260109995) (lf 9372026952319524274228) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 747687708834709540) (lf 1843423) (lf 1843423)) (lf 208915598770268)) (node (node (lf 95119098552453) (lf 1144013269854748700) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042054213) (lf 9298239979323086733370) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 1044925280483213348) (lf 15503777959) (lf 15503777959)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 7084387480700872769566) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 1540191) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 1071986461069115448) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480967) (lf 864783498371137576) (lf 10671480967) (lf 10671480967)) (node (lf 133603213615283) (lf 16912842876) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023623) (lf 96766418878476) (lf 2023623) (lf 2023623)) (lf 1135043461781422292)) (node (node (lf 3959676955) (lf 1135017070347386952) (lf 3959676955) (lf 3959676955)) (node (lf 139100905971885) (lf 136352327729216) (lf 139100905971885) (lf 139100905971885)) (node (lf 876647) (lf 801737501433020464) (lf 876647) (lf 876647)) (lf 1148555360443547838)) (node (node (lf 11342766215) (lf 1116994970222805020) (lf 11342766215) (lf 11342766215)) (node (lf 15503794375) (lf 9371873836529263165504) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 8560081975002093977638) (lf 128108608430249) (lf 128108608430249)) (lf 3227955))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 9371846796239801221150) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 7010402333927667777544) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 114361960628286) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023082331226124) (lf 1144021519816441908) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 99517816152213) (lf 1144030865128407124) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 6567833601843698991118) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2039929)) (node (node (lf 10551960982613777367054) (lf 864777994168942620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 123159530176596) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 104466222415934) (lf 1990851) (lf 1990851)) (lf 3178765)) (node (node (lf 26940786647049) (lf 1008919572671741980) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 9150512912042392404040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150666052578913616040) (lf 846773498377797674) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 7084306415907579953182) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663115) (lf 122607358967856) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 104465416306736) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 16040583311) (lf 9371783751342576058408) (lf 16040583311) (lf 16040583311)) (node (lf 696403) (lf 1044909887320424456) (lf 696403) (lf 696403)) (lf 1085498367919587504)) (node (node (lf 14295408787) (lf 16107044931) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957843482) (lf 7600923348458071916596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 96766955749396) (lf 6241820701) (lf 6241820701)) (lf 16980598971)) (node (node (lf 417827) (lf 1409052) (lf 417827) (lf 417827)) (node (lf 869299194305052832) (lf 9150449853951027707962) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 8707610890496253411364) (lf 1892455) (lf 1892455)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 8855247890182446678046) (lf 12550758539) (lf 12550758539)) (node (lf 14832672909) (lf 14966669354) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 104465550524466) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094170578948) (lf 138551552344092) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953460905) (lf 927840490828185652) (lf 12953460905) (lf 12953460905)) (node (lf 679959) (lf 81373255860236) (lf 679959) (lf 679959)) (lf 16980533429)) (node (node (lf 10805764245) (lf 1008908582051905594) (lf 10805764245) (lf 10805764245)) (node (lf 9224227824150619963546) (lf 113262180548666) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 103365100175396) (lf 1843297) (lf 1843297)) (lf 1139548160517701820)) (node (node (lf 125906229502117) (lf 13825064988) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295834821) (lf 7600959383852160712768) (lf 14295834821) (lf 14295834821)) (node (lf 66528037642341) (lf 855787294299766820) (lf 66528037642341) (lf 66528037642341)) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 9297996769550045495326) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 14161674320) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 12752224318) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927828394254614662) (lf 102266125443130) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1089970077883973778) (lf 1008908582655885370) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510288981) (lf 1044938477039058956) (lf 6510288981) (lf 6510288981)) (lf 1135040162306883764)) (node (node (lf 12550627475) (lf 1080980471888609364) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429913260) (lf 116561655005256) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892581) (lf 1044931881311469616) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 1384489) (lf 954868679756480540) (lf 1384489) (lf 1384489)) (node (lf 15503777927) (lf 9298113881832055013440) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899593) (lf 936839987327336486) (lf 136904835899593) (lf 136904835899593)) (lf 3178809))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 16040468651) (lf 9372026940224896368670) (lf 16040468651) (lf 16040468651)) (node (lf 7583965263) (lf 10738532360) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 8707908152260916215888) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422724115) (lf 13087752250) (lf 3422724115) (lf 3422724115)) (node (lf 12685058213) (lf 1117024660526923888) (lf 12685058213) (lf 12685058213)) (node (lf 2056413) (lf 7674638246268285353998) (lf 2056413) (lf 2056413)) (lf 13872496543862660726840)) (node (node (lf 105014166282395) (lf 1008893184392282140) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325179) (lf 139652204838996) (lf 17114325179) (lf 17114325179)) (node (lf 7315726437) (lf 1044939577892864062) (lf 7315726437) (lf 7315726437)) (lf 3375377)) (node (node (lf 57727112224777) (lf 1144027563506122780) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 9150666034429723279432) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742763) (lf 12617859114) (lf 7315742763) (lf 7315742763)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 1597573) (lf 1597573)) (node (lf 1044931881915941000) (lf 9297915704756752678942) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15906513099) (lf 122609506451536) (lf 15906513099) (lf 15906513099)) (node (lf 139104127639725) (lf 114361021104176) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731369614) (lf 8265006128515753967656) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728659) (lf 7674701293364533772296) (lf 1728659) (lf 1728659)) (lf 1085497268139327664)) (node (node (lf 14295670933) (lf 16643981379) (lf 14295670933) (lf 14295670933)) (node (lf 105016045559979) (lf 9298023803242437673012) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980386013) (lf 855787293226024980) (lf 16980386013) (lf 16980386013)) (lf 16846315707)) (node (node (lf 1466531) (lf 12080021532) (lf 1466531) (lf 1466531)) (node (lf 106115624206496) (lf 8265042167208377647162) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040927463) (lf 792723698129174564) (lf 16040927463) (lf 16040927463)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511147) (lf 109961766567966) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280788394124) (lf 14161428530) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 69826438324303) (lf 114361826410552) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171471) (lf 900809546275553310) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 12483657786) (lf 132503030833321) (lf 132503030833321)) (node (lf 974871) (lf 10738565132) (lf 974871) (lf 974871)) (lf 16980582581)) (node (node (lf 87970997764232) (lf 927847087293972544) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115557187757) (lf 136351925076026) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585320401457348688) (lf 91270202982438) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544902398014)) (node (node (lf 8412526037914533249156) (lf 16643981340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369674949) (lf 9150485886046581620800) (lf 15369674949) (lf 15369674949)) (node (lf 66527500509225) (lf 104464611000356) (lf 66527500509225) (lf 66527500509225)) (lf 3244331))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 7822284265248361283614) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 720652915320127496) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 1071971073140834384) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288457225) (lf 13087703092) (lf 3288457225) (lf 3288457225)) (node (lf 31339638579237) (lf 954873083708735560) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120967257) (lf 127552744914956) (lf 8120967257) (lf 8120967257)) (lf 8523817079)) (node (node (lf 10478164980977407000588) (lf 1144037463741677664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 138551887888456) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876131) (lf 103366039699506) (lf 1876131) (lf 1876131)) (lf 3252619)) (node (node (lf 57727112241189) (lf 1135012667535654940) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 9298167925027583557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803241) (lf 11140530214) (lf 136905372803241) (lf 136905372803241)) (lf 3309881))) (node (node (node (lf 4899282953) (lf 3539321) (lf 4899282953) (lf 4899282953)) (node (lf 12819243151) (lf 7084360464600666636328) (lf 12819243151) (lf 12819243151)) (node (lf 7584096337) (lf 8560027915313891016712) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510795824) (lf 129756331606096) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 13423108168) (lf 10403111059) (lf 10403111059)) (node (lf 35737953542185) (lf 105565196386356) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826971) (lf 9529917454) (lf 1826971) (lf 1826971)) (lf 2056315)) (node (node (lf 8191210140627843104918) (lf 1144001175226662940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 139653010145376) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1062977066146562152) (lf 7315693605) (lf 7315693605)) (lf 3490065)) (node (node (lf 57728185999369) (lf 1080987063388209180) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 9150666037728258162766) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 846774598292095024) (lf 16040960235) (lf 16040960235)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 1597575) (lf 1597575)) (node (lf 1342130965958639626) (lf 837764099294576670) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15906463885) (lf 950373881590972452) (lf 15906463885) (lf 15906463885)) (node (lf 16980517101) (lf 8781713125362212110384) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 98966985670684) (lf 11476787339) (lf 11476787339)) (node (lf 4362477609) (lf 9371810772940340330536) (lf 4362477609) (lf 4362477609)) (node (lf 12544200348022960848916) (lf 127552476479496) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1990835)) (node (node (lf 2080563219) (lf 16912449603) (lf 2080563219) (lf 2080563219)) (node (lf 138001394393267) (lf 9150512901047276126260) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 107762072190996) (lf 794719) (lf 794719)) (lf 1711436586065690716)) (node (node (lf 10773348921001831055364) (lf 927840484519739420) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1614019) (lf 9371900854828492554298) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 846774597486788644) (lf 16577847527) (lf 16577847527)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 131951999451166) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298741900) (lf 1826872) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132507192090831) (lf 13153894456) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5301854223) (lf 1144003926154002462) (lf 5301854223) (lf 5301854223)) (node (lf 1466419) (lf 14228488276) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 792710503989641228) (lf 1728663) (lf 1728663)) (lf 16980418773)) (node (node (lf 10738630792) (lf 1080969471201927232) (lf 10738630792) (lf 10738630792)) (node (lf 139100906021037) (lf 113262583201856) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709958095008) (lf 103365502828586) (lf 123709958095008) (lf 123709958095008)) (lf 140204578889967)) (node (node (lf 1324114368224616482) (lf 900822184887795740) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 5302198343) (lf 8265069192104676802624) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404873) (lf 129753378816036) (lf 132506789404873) (lf 132506789404873)) (lf 3211569))) (node (node (node (lf 79187223900077411688054791) (lf 3408241) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8707709976289488486564) (lf 7600959365160463040542) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 76974940848136) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 15570796648) (lf 1974385) (lf 1974385))) (node (node (lf 5435924489) (lf 954862087988478004) (lf 5435924489) (lf 5435924489)) (node (lf 1387139475112869924) (lf 954876382243618894) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 761883) (lf 936836692953399310) (lf 761883) (lf 761883)) (lf 16712130791)) (node (node (lf 1302559) (lf 1135043458626453624) (lf 1302559) (lf 1302559)) (node (lf 1432213954964701214) (lf 131955220676686) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1892515) (lf 104464342564920) (lf 1892515) (lf 1892515)) (lf 3514795)) (node (node (lf 31338833174537) (lf 1117002666804314140) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 9372026958916594040896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052579048063144) (lf 12617826342) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522875))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (node (lf 11476983951) (lf 113260972589096) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573321) (lf 8560036922513145774088) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107217) (lf 130857453863016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (node (lf 1405158271937314856) (lf 123157382692916) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 2056395) (lf 104463134605326) (lf 2056395) (lf 2056395)) (lf 8389615675)) (node (node (lf 12953329823) (lf 900812289282998300) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028280) (lf 138555109113976) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 15839002732) (lf 15638241477) (lf 15638241477)) (lf 3293461)) (node (node (lf 128104447402149) (lf 1117024657037197340) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044945627757707400) (lf 9372081013107238862932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 936845484885475376) (lf 16040943787) (lf 16040943787)) (lf 3375433))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 128104984289445) (lf 1144052852273938460) (lf 128104984289445) (lf 128104984289445)) (node (lf 12175328513094792527882) (lf 122606285062156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639371844329750628) (lf 1044938479454978096) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 12819161231) (lf 138549740404776) (lf 12819161231) (lf 12819161231)) (node (lf 16175079633) (lf 8560081958509419560968) (lf 16175079633) (lf 16175079633)) (lf 132507057856689)) (node (node (lf 10182836931262867980292) (lf 15033983072) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 10738630676) (lf 8389402717) (lf 8389402717)) (lf 17114833147)) (node (node (lf 303139) (lf 1116985074618007580) (lf 303139) (lf 303139)) (node (lf 106115691421857) (lf 7822284280641524072506) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876165) (lf 846768000416923684) (lf 1876165) (lf 1876165)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 102815948431499) (lf 1144008873956327454) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832771213) (lf 950373881725190182) (lf 14832771213) (lf 14832771213)) (node (lf 15906676909) (lf 855787295239290930) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 116561319460892) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 12081004596) (lf 11879686313) (lf 11879686313)) (node (lf 974937) (lf 7010402336126691033100) (lf 974937) (lf 974937)) (lf 16712098005)) (node (node (lf 1237127) (lf 17047249022) (lf 1237127) (lf 1237127)) (node (lf 7010609527555859234970) (lf 9298276004821570879540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 792723705108496420) (lf 1827023) (lf 1827023)) (lf 16980598973)) (node (node (lf 125905692598437) (lf 12482723868) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 9372026955618059157562) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 1062939679261130788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 8264979101420431556638) (lf 103915728511141) (lf 103915728511141)) (node (lf 100948774286038799349235726) (lf 1827004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 15838576696) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124955783) (lf 1409059) (lf 113810124955783) (lf 113810124955783)) (node (lf 133602810945683) (lf 17047060606) (lf 133602810945683) (lf 133602810945683)) (node (lf 1630359) (lf 936825693676175372) (lf 1630359) (lf 1630359)) (lf 1135043461781422260)) (node (node (lf 10671579283) (lf 1144024269602144328) (lf 10671579283) (lf 10671579283)) (node (lf 864795044787683500) (lf 138551351017536) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 942183) (lf 96767761121328) (lf 942183) (lf 942183)) (lf 1148555359906676926)) (node (node (lf 15503532199) (lf 1135009369000722460) (lf 15503532199) (lf 15503532199)) (node (lf 13490512007) (lf 8265096213702441074752) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803301) (lf 96768163708966) (lf 136905372803301) (lf 136905372803301)) (lf 3309875))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 11879669927) (lf 9371900839435329765406) (lf 11879669927) (lf 11879669927)) (node (lf 5436465225) (lf 78074452492296) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 129755123646526) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1225023082331226120) (lf 12482723875) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12148170917) (lf 1080987067414872160) (lf 12148170917) (lf 12148170917)) (node (lf 1827037) (lf 792711603501269006) (lf 1827037) (lf 1827037)) (lf 1693419988264484952)) (node (node (lf 86441664369572064459407374) (lf 900806791724777500) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 131955623329876) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 114361827065936) (lf 1990819) (lf 1990819)) (lf 3195149)) (node (node (lf 57727649128485) (lf 1080977167783411740) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 9371873840927309676616) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 96768432144426) (lf 7449976939) (lf 7449976939)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 1044931881915957412) (lf 7379454321087469649950) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893197963) (lf 116011228725310) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 8560226095687728234544) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (node (lf 855780697633505422) (lf 7379562412976084877352) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1745107) (lf 9127264264) (lf 1745107) (lf 1745107)) (lf 8892402629997261095088)) (node (node (lf 117110136283283) (lf 16107724912) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104749883086422042) (lf 8265006135112823734324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369885) (lf 97866467393556) (lf 8389369885) (lf 8389369885)) (lf 17114816755)) (node (node (lf 1351843) (lf 116559775957020) (lf 1351843) (lf 1351843)) (node (lf 106115624304816) (lf 9298023806540972556346) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449944167) (lf 8781397866791225835556) (lf 7449944167) (lf 7449944167)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 15772115115) (lf 9371756724247253647390) (lf 15772115115) (lf 15772115115)) (node (lf 15906414733) (lf 116010288349232) (lf 15906414733) (lf 15906414733)) (node (lf 69826572574827) (lf 127555295051826) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11610988683) (lf 810737553727979550) (lf 11610988683) (lf 11610988683)) (node (lf 16174686377) (lf 1080962878159061044) (lf 16174686377) (lf 16174686377)) (node (lf 778263) (lf 792721504743063564) (lf 778263) (lf 778263)) (lf 16309199029)) (node (node (lf 10134659209) (lf 1144016570873266234) (lf 10134659209) (lf 10134659209)) (node (lf 9224218816401005428890) (lf 116560715481146) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 855774099891798052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089087)) (node (node (lf 6641602578041397330052) (lf 14227767324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369576645) (lf 7822320312737077985344) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642313) (lf 936852087592583204) (lf 66528037642313) (lf 66528037642313)) (lf 3522857))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 130304812916909) (lf 9371783745845017919518) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967751) (lf 14966980688) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718443) (lf 13154877508) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739465) (lf 116559776604244) (lf 1006739465) (lf 1006739465)) (node (lf 8929061900174174208146) (lf 1080966176693944378) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973385289) (lf 12617613324) (lf 5973385289) (lf 5973385289)) (lf 1135043460841767092)) (node (node (lf 12550627467) (lf 1080987068958376032) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898681516) (lf 123158724870216) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925349) (lf 1062946279820984368) (lf 1925349) (lf 1925349)) (lf 3187075)) (node (node (lf 26940786663461) (lf 1008911876090232860) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 9371900858127027437632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 1044926379994841126) (lf 136904835899561) (lf 136904835899561)) (lf 3211577))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819243175) (lf 9298275992726942973982) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192777) (lf 6125057697579801018376) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 8781695128555888640080) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (node (lf 12685058197) (lf 1144046258291196016) (lf 12685058197) (lf 12685058197)) (node (lf 1810587) (lf 96766553096206) (lf 1810587) (lf 1810587)) (lf 1693419987324829752)) (node (node (lf 105014166282391) (lf 1080950779503951900) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 131956428636256) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047258181) (lf 1062953976402378814) (lf 7047258181) (lf 7047258181)) (lf 3408145)) (node (node (lf 31339370061833) (lf 1008922871206674460) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147913) (lf 9372026963314640552008) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960523) (lf 104465013653546) (lf 7449960523) (lf 7449960523)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 9371702681051725103134) (lf 1400875) (lf 1400875)) (node (lf 14027415693) (lf 1004393987374891044) (lf 14027415693) (lf 14027415693)) (node (lf 15906726061) (lf 8707908134668730171440) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 107212987154460) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731336846) (lf 8855301938875533361192) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1744981) (lf 104462731952136) (lf 1744981) (lf 1744981)) (lf 7986896947)) (node (node (lf 117110136283269) (lf 16644595832) (lf 117110136283269) (lf 117110136283269)) (node (lf 105016045559963) (lf 9371810779537410097204) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810645) (lf 936852086518841364) (lf 1810645) (lf 1810645)) (lf 16846250171)) (node (node (lf 1351717) (lf 837768490630152220) (lf 1351717) (lf 1351717)) (node (lf 106115489988768) (lf 9150512904345811009594) (lf 106115489988768) (lf 106115489988768)) (node (lf 16577798375) (lf 7674638258362913259556) (lf 16577798375) (lf 16577798375)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 113260301500446) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963874826322060) (lf 14966734898) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13503584177088541573222) (lf 127555966140472) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080497675) (lf 900827138461597726) (lf 2080497675) (lf 2080497675)) (node (lf 132504104607917) (lf 12886310976) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038938879508502) (lf 90169349013516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16711983317)) (node (node (lf 10738647188) (lf 954868685058244672) (lf 10738647188) (lf 10738647188)) (node (lf 139101174472891) (lf 138550948364346) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585320401457315920) (lf 103365234393126) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884496544365527102)) (node (node (lf 8412526040113556504708) (lf 16912449564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295801989) (lf 9298059838636526469184) (lf 14295801989) (lf 14295801989)) (node (lf 108807751488355205487820840) (lf 107763145932836) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309867))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 8855301933377975222302) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 6493884492663606050824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 13960183888) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435940873) (lf 837768497676632116) (lf 5435940873) (lf 5435940873)) (node (lf 31339638579221) (lf 1080973873275338824) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901705) (lf 129751768203276) (lf 8120901705) (lf 8120901705)) (lf 8121147495)) (node (node (lf 1279072873654468628) (lf 1117024662070427760) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 69823350956063) (lf 139651399532616) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 855781796473192498) (lf 1925351) (lf 1925351)) (lf 3293443)) (node (node (lf 31339370061863) (lf 1144019866924613660) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 9371954901322555981888) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789159081) (lf 882808892198256678) (lf 132506789159081) (lf 132506789159081)) (lf 3359035))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583345) (lf 102265856147496) (lf 16040583345) (lf 16040583345)) (node (lf 14027448521) (lf 90169080578056) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488242360368) (lf 130855843250256) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013723795) (lf 13423370312) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 109963242962996) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728715) (lf 936852086116188174) (lf 1728715) (lf 1728715)) (lf 8523849851)) (node (node (lf 8191210140627843104910) (lf 11274616860) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356228145) (lf 136355548954736) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 1071984265401319528) (lf 6778560549) (lf 6778560549)) (lf 3522833)) (node (node (lf 89464347826477860678565896) (lf 1117015860944044060) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035209) (lf 9371954912317672259668) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 7674647272159237783600) (lf 15906726059) (lf 15906726059)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 864785697058848798) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832771269) (lf 14161313828) (lf 14832771269) (lf 14832771269)) (node (lf 139104396091565) (lf 129754184122416) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 286748) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446953) (lf 9371846801737359360040) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832803989) (lf 720654015100207116) (lf 14832803989) (lf 14832803989)) (lf 16846348531)) (node (node (lf 2080563207) (lf 16913031292) (lf 2080563207) (lf 2080563207)) (node (lf 138001528610995) (lf 9371873829932193398836) (lf 138001528610995) (lf 138001528610995)) (node (lf 778319) (lf 114359142055956) (lf 778319) (lf 778319)) (lf 208915598884972)) (node (node (lf 88255274414891845003001860) (lf 1008905279020367900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 9150593969139103825978) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 97867541135396) (lf 16040911047) (lf 16040911047)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 136350046027806) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 116011228954686) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1062963868517138488) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480971) (lf 1144021518340046878) (lf 10671480971) (lf 10671480971)) (node (lf 11289668610479358230546) (lf 15033794656) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1827015) (lf 846773496364531724) (lf 1827015) (lf 1827015)) (lf 16980418741)) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 106115557138605) (lf 116561118134336) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709957996704) (lf 855777398426681386) (lf 123709957996704) (lf 123709957996704)) (lf 140204578889919)) (node (node (lf 10847144904496058220550) (lf 927843783054671900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4899528711) (lf 8855365002464456196160) (lf 4899528711) (lf 4899528711)) (node (lf 132506789404841) (lf 792724797640802342) (lf 132506789404841) (lf 132506789404841)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 8707655931444491223180) (lf 8855337962174994251806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 720654014831771656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1071986466303623276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5436219405) (lf 1008905283517022260) (lf 5436219405) (lf 5436219405)) (node (lf 1387139475112869908) (lf 1117005968829251662) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1007691) (lf 10738581518) (lf 1007691) (lf 1007691)) (lf 17114783987)) (node (node (lf 10551960965571011592206) (lf 756691601501437980) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575611) (lf 136353267253326) (lf 12953575611) (lf 12953575611)) (node (lf 1990891) (lf 114359947362360) (lf 1990891) (lf 1990891)) (lf 3424519)) (node (node (lf 57728185999399) (lf 1135017065582231580) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 9298276011418640646208) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 114360350015526) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244351))) (node (node (node (lf 11342520453) (lf 3416479) (lf 11342520453) (lf 11342520453)) (node (lf 16040419495) (lf 116559507521576) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595529) (lf 91268592222216) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107185) (lf 130857722298476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46731190509587) (lf 14228676692) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405189058732695604) (lf 131953475846196) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1663131) (lf 127552879132686) (lf 1663131) (lf 1663131)) (lf 8523833451)) (node (node (lf 15100813471) (lf 927833887449874460) (lf 15100813471) (lf 15100813471)) (node (lf 175926223028272) (lf 139654620758136) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 15973220462) (lf 15638241445) (lf 15638241445)) (lf 3293463)) (node (node (lf 97318121824393) (lf 1135039055815114780) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044949476249747592) (lf 9150666047623862812768) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846250155) (lf 1044931877552980016) (lf 16846250155) (lf 16846250155)) (lf 3408201))))) (node (node (node (node (node (lf 90119) (lf 3342667) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 92369580261406) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695947) (lf 122606285078542) (lf 1695947) (lf 1695947)) (node (lf 1639378441399517284) (lf 1071960077219250224) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 16040583335) (lf 139649252048936) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353737) (lf 96766150443016) (lf 132506252353737) (lf 132506252353737)) (lf 132506789224625)) (node (node (lf 10182981059645083369476) (lf 16107044899) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576115755) (lf 9371783757939645825076) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 90169885884436) (lf 6510321693) (lf 6510321693)) (lf 16980599027)) (node (node (lf 319523) (lf 1134999473395925020) (lf 319523) (lf 319523)) (node (lf 106115691323553) (lf 8265006138411358617658) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876133) (lf 7674593222366639472676) (lf 1876133) (lf 1876133)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 98966650126366) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906513037) (lf 14161330214) (lf 15906513037) (lf 15906513037)) (node (lf 16980484269) (lf 1044938479589195826) (lf 16980484269) (lf 16980484269))) (node (node (lf 1946263563) (lf 123158389325852) (lf 1946263563) (lf 1946263563)) (node (lf 12953460909) (lf 837768498280611892) (lf 12953460909) (lf 12953460909)) (node (lf 729111) (lf 7674485122781442850828) (lf 729111) (lf 729111)) (lf 16712097973)) (node (node (lf 10671546515) (lf 864793393975787578) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029098) (lf 105565599039546) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2089183) (lf 801730904363253796) (lf 2089183) (lf 2089183)) (lf 16980484285)) (node (node (lf 99517145063557) (lf 12885426204) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 9372062984415078187066) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 1071946878650089508) (lf 1908841) (lf 1908841)) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 8855274911780210950174) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 14966833214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114734831) (lf 15972810808) (lf 17114734831) (lf 17114734831))) (node (node (lf 13892706439) (lf 1409187) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 900822191598796858) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023575) (lf 9395699724) (lf 2023575) (lf 2023575)) (lf 1135043461781291188)) (node (node (lf 10671579275) (lf 1008922877850550356) (lf 10671579275) (lf 10671579275)) (node (lf 1135012671898730676) (lf 139650862661696) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 942187) (lf 103365905481776) (lf 942187) (lf 942187)) (lf 1148553160883421374)) (node (node (lf 15503515783) (lf 1144016568389681180) (lf 15503515783) (lf 15503515783)) (node (lf 15503843527) (lf 8855392024062220468288) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388489) (lf 846774597621006374) (lf 132506789388489) (lf 132506789388489)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 12819243179) (lf 9150666011339979096094) (lf 12819243179) (lf 12819243179)) (node (lf 62128917192783) (lf 792721504474628104) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 127556503011396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1225023082331209736) (lf 12483584058) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12148170901) (lf 1117015864433901664) (lf 12148170901) (lf 12148170901)) (node (lf 1810643) (lf 846773496498749454) (lf 1810643) (lf 1810643)) (lf 1693419988264484920)) (node (node (lf 88521357615255) (lf 927828389891653660) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200686117023) (lf 136353669906516) (lf 140200686117023) (lf 140200686117023)) (node (lf 1597603) (lf 127555966599272) (lf 1597603) (lf 1597603)) (lf 3244301)) (node (node (lf 31338833158153) (lf 1117005965339246620) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 8855392028460266979400) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255283307) (lf 97867943788586) (lf 8255283307) (lf 8255283307)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 8855193846986918133790) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772246155) (lf 122608298491966) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 8707800048277673082928) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033517067) (lf 3473791) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176731369638) (lf 7600923341861002149928) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728707) (lf 936852085713534984) (lf 1728707) (lf 1728707)) (lf 1085498367919390896)) (node (node (lf 12147925125) (lf 16643981347) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124557991190806554) (lf 8855301945472603127860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305045) (lf 103364025581588) (lf 15101305045) (lf 15101305045)) (lf 17114816747)) (node (node (lf 1368227) (lf 131952938975260) (lf 1368227) (lf 1368227)) (node (lf 106115624304800) (lf 9371810782835944980538) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 102265185058846) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906611341) (lf 122607358115888) (lf 15906611341) (lf 15906611341)) (node (lf 62129856929871) (lf 130853829984306) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11610988677) (lf 10940039198) (lf 11610988677) (lf 11610988677)) (node (lf 16174817457) (lf 1116991675178090548) (lf 16174817457) (lf 16174817457)) (node (lf 974919) (lf 103364831576076) (lf 974919) (lf 974919)) (lf 16980582629)) (node (node (lf 10805764233) (lf 1144021520219095098) (lf 10805764233) (lf 10805764233)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 1044925284241702948) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 69827243663423)) (node (node (lf 8412526040113757855906) (lf 15033171996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490495621) (lf 8265042170506912530496) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642281) (lf 1044938478649671716) (lf 66528037642281) (lf 66528037642281)) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 7379562407478526738462) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 15973736558) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 1044949475376562256) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288457229) (lf 139651064365182) (lf 3288457229) (lf 3288457229)) (node (lf 1089973376418857106) (lf 1116994973712973882) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120901717) (lf 7674701295563557027852) (lf 8120901717) (lf 8120901717)) (lf 2023543)) (node (node (lf 837756402512576650) (lf 1117015865977405536) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 131954818023496) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1071953479075741744) (lf 1990885) (lf 1990885)) (lf 3195139)) (node (node (lf 31338833174565) (lf 1080969471201902620) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 8855446067257749012544) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 1062940778772758566) (lf 128108474212521) (lf 128108474212521)) (lf 3227961))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 11879637135) (lf 11544100904) (lf 11879637135) (lf 11879637135)) (node (lf 6510223433) (lf 6493992579054663139336) (lf 6510223433) (lf 6510223433)) (node (lf 62129454063665) (lf 127557308317776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 12886237248) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 1144050656337707128) (lf 12148056213) (lf 12148056213)) (node (lf 1827019) (lf 855761998687174670) (lf 1827019) (lf 1827019)) (lf 16712130793)) (node (node (lf 105014166282383) (lf 1116979577059786780) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 136354475212896) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 12751994942) (lf 7047258149) (lf 7047258149)) (lf 3440913)) (node (node (lf 57728186064937) (lf 1135023662652096540) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035269) (lf 9150593980134220103758) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 114360618450986) (lf 7449960491) (lf 7449960491)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 1342104577679573002) (lf 810742501530304542) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15906463941) (lf 1004399484933111844) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 8781695110963702595632) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 92369915805724) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176328683662) (lf 9150449844055423057960) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12544200349672429731908) (lf 8560226073697495678984) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2023667)) (node (node (lf 954862087049461892) (lf 16912449571) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399648939) (lf 9371846808334429126708) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353237) (lf 12617678868) (lf 16980353237) (lf 16980353237)) (lf 9372081034555501134010)) (node (node (lf 10773132748219717271556) (lf 864790088797028380) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 565315) (lf 9371873833230728282170) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 8560081973902582349860) (lf 15638257863) (lf 15638257863)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 116558836432926) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472298791052) (lf 116012436029496) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 13503521126143666995278) (lf 1540152) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080497671) (lf 1080971123556745246) (lf 2080497671) (lf 2080497671)) (node (lf 132504104607913) (lf 13423181896) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728711) (lf 91268860657676) (lf 1728711) (lf 1728711)) (lf 16711983285)) (node (node (lf 10067542152) (lf 1080969471201902627) (lf 10067542152) (lf 10067542152)) (node (lf 103916399665325) (lf 139650460008506) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709958095056) (lf 1044926383753330726) (lf 123709958095056) (lf 123709958095056)) (lf 14093884494345342271550)) (node (node (lf 1368103) (lf 17046683676) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 9371846814931498893376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 114360215797796) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326251))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 9298023791147809767454) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 846753704886501384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 1062977068025610344) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219407) (lf 864790095440904244) (lf 5436219407) (lf 5436219407)) (node (lf 29140480991253) (lf 1117002670294368328) (lf 29140480991253) (lf 29140480991253)) (node (lf 761931) (lf 792721504877281294) (lf 761931) (lf 761931)) (lf 16712130803)) (node (node (lf 1279072873654468620) (lf 1135039060579942512) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 69823216705567) (lf 116562057658446) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 11946688562) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 26940786663433) (lf 1008916274136809500) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 9150666030031676768320) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 936852087726800934) (lf 136904835670185) (lf 136904835670185)) (lf 3391803))) (node (node (node (lf 11342520455) (lf 3219847) (lf 11342520455) (lf 11342520455)) (node (lf 16040468623) (lf 105564391079976) (lf 16040468623) (lf 16040468623)) (node (lf 15101206735) (lf 6494001586253917896712) (lf 15101206735) (lf 15101206735)) (node (lf 13577312604388730732592) (lf 8781713156148537688168) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 13825761358) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 113261777895476) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056403) (lf 12617629710) (lf 2056403) (lf 2056403)) (lf 8389615731)) (node (node (lf 8191210140627843072142) (lf 837761893560287260) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047669808) (lf 138554572243056) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 15570567272) (lf 15906709733) (lf 15906709733)) (lf 3227925)) (node (node (lf 97318121824421) (lf 1135030259721961500) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044949476249747652) (lf 9298239993616737894484) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846282987) (lf 97868346441776) (lf 16846282987) (lf 16846282987)) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 954857689606422558) (lf 12550774955) (lf 12550774955)) (node (lf 15906513093) (lf 14966620196) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 130853695766576) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476885643) (lf 1335324) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 8855446054063609479208) (lf 7583703081) (lf 7583703081)) (node (lf 14295802005) (lf 6493893502061884063756) (lf 14295802005) (lf 14295802005)) (lf 16577880243)) (node (node (lf 1252017190627065862) (lf 17046683683) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015911211163) (lf 9371954894725486215220) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040479) (lf 127553281785876) (lf 1040479) (lf 1040479)) (lf 208915598884956)) (node (node (lf 10773348927598900822020) (lf 1080962874132037660) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 9371954898024021098554) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 103365099323428) (lf 16040911015) (lf 16040911015)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059277) (lf 138549069316126) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028331806735) (lf 1540179) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735783) (lf 13959299128) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124955787) (lf 11275624488) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920812058490978322) (lf 16107536496) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023647) (lf 7010555458514021908492) (lf 2023647) (lf 2023647)) (lf 16980287669)) (node (node (lf 2080612379) (lf 1144019869408149568) (lf 2080612379) (lf 2080612379)) (node (lf 139101174472885) (lf 123158187999296) (lf 139101174472885) (lf 139101174472885)) (node (lf 843877) (lf 936842191719497770) (lf 843877) (lf 843877)) (lf 140204578824383)) (node (node (lf 10847144904496058220550) (lf 1008908577555300380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6912860231) (lf 9150512907644345892928) (lf 6912860231) (lf 6912860231)) (node (lf 136904835915977) (lf 846773498109362214) (lf 136904835915977) (lf 136904835915977)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 9150485867354883948574) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 6493893499862860808200) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 15839232108) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5436219401) (lf 1008913530995081268) (lf 5436219401) (lf 5436219401)) (node (lf 103915996995733) (lf 1080980470345105492) (lf 103915996995733) (lf 103915996995733)) (node (lf 614427) (lf 6493992582353198022670) (lf 614427) (lf 614427)) (lf 17114783975)) (node (node (lf 10551960982613777399830) (lf 10603446300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405471) (lf 138552290541646) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925315) (lf 127554087092280) (lf 1925315) (lf 1925315)) (lf 3457287)) (node (node (lf 57727112241161) (lf 1144024264971190300) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754491495030974873608) (lf 9372062987713613070400) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9150634525732254580904) (lf 127554489745446) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309887))) (node (node (node (lf 13490004101) (lf 3441021) (lf 13490004101) (lf 13490004101)) (node (lf 12819193999) (lf 123156577386536) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353743) (lf 792708304966385672) (lf 132506252353743) (lf 132506252353743)) (lf 132507192074449)) (node (node (lf 46731190509573) (lf 15033172003) (lf 46731190509573) (lf 46731190509573)) (node (lf 1405189058262892584) (lf 136351522422836) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 2056347) (lf 129751902421006) (lf 2056347) (lf 2056347)) (lf 8523833403)) (node (node (lf 123708011454623) (lf 954855485616750620) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047669808) (lf 139654889193596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1941733) (lf 6494001601647080685604) (lf 1941733) (lf 1941733)) (lf 3375389)) (node (node (lf 128104984289447) (lf 1144046255204073500) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044949476249731208) (lf 9372026976508780085344) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 1062946276330897456) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424585))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 6862945487022662680606) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925323) (lf 14966489108) (lf 1925323) (lf 1925323)) (node (lf 1639378441600868452) (lf 12617908272) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 16040386703) (lf 7084387486198430908456) (lf 16040386703) (lf 16040386703)) (node (lf 1080987069898670280) (lf 103363220275208) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085498367919587536)) (node (node (lf 12147925139) (lf 16107462768) (lf 12147925139) (lf 12147925139)) (node (lf 11585104751532957909018) (lf 7379562419573154644020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369941) (lf 93468420816916) (lf 8389369941) (lf 8389369941)) (lf 16980599019)) (node (node (lf 352291) (lf 1144006672784883740) (lf 352291) (lf 352291)) (node (lf 106115557105825) (lf 8855301948771138011194) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369543845) (lf 8560036937906308562980) (lf 15369543845) (lf 15369543845)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 129204227498123) (lf 6862999530218191224862) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906611397) (lf 14161362986) (lf 15906611397) (lf 15906611397)) (node (lf 9298240007368016167084) (lf 12617924658) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946263557) (lf 131952334995484) (lf 1946263557) (lf 1946263557)) (node (lf 16174686381) (lf 900818893063913524) (lf 16174686381) (lf 16174686381)) (node (lf 974931) (lf 78074720927756) (lf 974931) (lf 974931)) (lf 16980533461)) (node (node (lf 10671546503) (lf 878307492936286266) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 109963645616186) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826975) (lf 90170691354660) (lf 1826975) (lf 1826975)) (lf 16980353213)) (node (node (lf 99517413499013) (lf 13422362652) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 9372080998813587701818) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642343) (lf 11006312484) (lf 66528037642343) (lf 66528037642343)) (lf 3260711))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 9150422816960100646942) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 1044951125986181200) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 936853188714823742) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892837519) (lf 1597612) (lf 13892837519) (lf 13892837519)) (node (lf 1089973376486105250) (lf 954865387127341114) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1108007568218308758) (lf 936852085981970444) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1117025763797401780)) (node (node (lf 12550660251) (lf 1080980469741125716) (lf 12550660251) (lf 12550660251)) (node (lf 1135012671898730668) (lf 113263120072776) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 106994141370981130044981282) (lf 936845490254381104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9408965512754617893054)) (node (node (lf 1035920284480454790) (lf 927847081589604380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893165191) (lf 9150539929242110165056) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388457) (lf 103365233541158) (lf 132506789388457) (lf 132506789388457)) (lf 3522869))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 11879669903) (lf 9298239963929923944478) (lf 11879669903) (lf 11879669903)) (node (lf 6510223439) (lf 936836692550746120) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 129755526299716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812111379) (lf 12482797626) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 1144037462198173792) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 7010555459613533536270) (lf 1810635) (lf 1810635)) (lf 1693419988264353848)) (node (node (lf 88521357615247) (lf 954849988058529820) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325087) (lf 138552693194836) (lf 12819325087) (lf 12819325087)) (node (lf 8929278100447367282850) (lf 1540256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293453)) (node (node (lf 57728185999397) (lf 1135020364117164060) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 9371954905720602493000) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742795) (lf 11408965674) (lf 7315742795) (lf 7315742795)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957384) (lf 9150341752166807830558) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14027415749) (lf 116012436684880) (lf 14027415749) (lf 14027415749)) (node (lf 16980484331) (lf 8781587024572645507120) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 1071953479747289230) (lf 7822284270745919422504) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1990867) (lf 12617580552) (lf 1990867) (lf 1990867)) (lf 1085498367650955440)) (node (node (lf 14295408773) (lf 16644333688) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559987) (lf 9150449850652492824628) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843421) (lf 9932570644) (lf 1843421) (lf 1843421)) (lf 17114816699)) (node (node (lf 1400995) (lf 139649520484380) (lf 1400995) (lf 1400995)) (node (lf 869299194305052832) (lf 7600959380553625829434) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7449927719) (lf 93469494558756) (lf 7449927719) (lf 7449927719)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 105563719991326) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472298791108) (lf 14966718512) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 69826572574799) (lf 104466221613112) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 94567463469188) (lf 13087522846) (lf 94567463469188) (lf 94567463469188)) (node (lf 106114751766697) (lf 1144013272942362676) (lf 106114751766697) (lf 106114751766697)) (node (lf 581655) (lf 936836692819181580) (lf 581655) (lf 581655)) (lf 16980582613)) (node (node (lf 10805747849) (lf 900825483422728227) (lf 10805747849) (lf 10805747849)) (node (lf 106115557187765) (lf 131953878499386) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585320401457348696) (lf 11007164452) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902529118)) (node (node (lf 8412490009117514285188) (lf 16107044892) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 8855337980866691924032) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 12617809956) (lf 62129453998121) (lf 62129453998121)) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 7600923336363444011038) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 5239505895649074839560) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 1062963873886077008) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435940877) (lf 12080930868) (lf 5435940877) (lf 5435940877)) (node (lf 1482805) (lf 1144016571477246010) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 104463000387596) (lf 6510288969) (lf 6510288969)) (lf 8121147507)) (node (node (lf 1279038238836817932) (lf 1135030264486920288) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 136352864600136) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 11812470832) (lf 1876163) (lf 1876163)) (lf 3227907)) (node (node (lf 22542605918217) (lf 1116998268757737500) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 9150593972437638709312) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 1071947978161717286) (lf 136905372803273) (lf 136905372803273)) (lf 3277113))) (node (node (node (lf 4899020807) (lf 3506553) (lf 4899020807) (lf 4899020807)) (node (lf 16040468647) (lf 98967321215016) (lf 16040468647) (lf 16040468647)) (node (lf 7583965257) (lf 738665109437841416) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510992464) (lf 8781713142954398154832) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 102266661453876) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056415) (lf 936826793187803150) (lf 2056415) (lf 2056415)) (lf 16712122600)) (node (node (lf 8191075032088930599054) (lf 1134993975837704220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1144019871287689374) (lf 138553498501216) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315693637) (lf 1071971071261786192) (lf 7315693637) (lf 7315693637)) (lf 3457297)) (node (node (lf 57727649128457) (lf 1144030862041055260) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 9371954909019137376334) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181262891) (lf 127554758180906) (lf 7181262891) (lf 7181262891)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 1342130966965346338) (lf 11544018974) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 13624713357) (lf 122606552809508) (lf 13624713357) (lf 13624713357)) (node (lf 132507057823917) (lf 127555160834096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403045515) (lf 107213658325020) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 9298023796645367906344) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731860) (lf 114358336749576) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2056435)) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 8855364995867386429492) (lf 103916399648923) (lf 103916399648923)) (node (lf 2072797) (lf 104463537258516) (lf 2072797) (lf 2072797)) (lf 2072701)) (node (node (lf 10773348927599102173218) (lf 900818886352863260) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 614467) (lf 8265096210403906191418) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 96768029491236) (lf 15638257831) (lf 15638257831)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3260771) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 123155906297886) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970471896088716) (lf 1728568) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140203907735787) (lf 12751192120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5301723143) (lf 1135014319085289502) (lf 5301723143) (lf 5301723143)) (node (lf 1080969475564863656) (lf 13825835086) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023635) (lf 93467883945996) (lf 2023635) (lf 2023635)) (lf 16711852213)) (node (node (lf 10738647176) (lf 1080969474624847936) (lf 10738647176) (lf 10738647176)) (node (lf 139100906021045) (lf 109964048269376) (lf 139100906021045) (lf 139100906021045)) (node (lf 1013431976714698912) (lf 11141382182) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 115457101795695841518534718)) (node (node (lf 1324080283297005574) (lf 864793387331960860) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1630279) (lf 7822347334334842257472) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 127554355527716) (lf 136905372803303) (lf 136905372803303)) (lf 3178801))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 6936768500368374268044) (lf 9371810767442782191646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 7010393326728413020168) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 1071984267280367720) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288440841) (lf 927840490224205876) (lf 3288440841) (lf 3288440841)) (node (lf 31339638464533) (lf 1144024268058640456) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 855771899660582926) (lf 1007709) (lf 1007709)) (lf 17114800375)) (node (node (lf 1279072873654419468) (lf 1144046259834699888) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1432213955031851066) (lf 123159127523406) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1892547) (lf 12617777208) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 57727649128487) (lf 1080973869248479260) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 9298239982621621616704) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579048063176) (lf 1044938478783889446) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506491))) (node (node (node (lf 13490004103) (lf 3375485) (lf 13490004103) (lf 13490004103)) (node (lf 12819194023) (lf 109962437656616) (lf 12819194023) (lf 12819194023)) (node (lf 16174948559) (lf 747672308692598792) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107241) (lf 129757942218856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 116560312827956) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728667) (lf 7674701296663068655630) (lf 1728667) (lf 1728667)) (lf 8389615723)) (node (node (lf 8191210140077751713934) (lf 864783491727163420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047669808) (lf 139654083887216) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1908965) (lf 1071986464424575084) (lf 1908965) (lf 1908965)) (lf 3277077)) (node (node (lf 92919941079177) (lf 1144037459110920220) (lf 92919941079177) (lf 92919941079177)) (node (lf 936859236700815496) (lf 9372026969911710318676) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 103365904629808) (lf 16040943819) (lf 16040943819)) (lf 3342661)))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1080958479173025822) (lf 11611234443) (lf 11611234443)) (node (lf 14027366541) (lf 1004399485067329574) (lf 14027366541) (lf 14027366541)) (node (lf 16980484325) (lf 103366038847538) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 1597468) (lf 13624500363) (lf 13624500363)) (node (lf 7583834161) (lf 9150593959243499175976) (lf 7583834161) (lf 7583834161)) (node (lf 990909030104334484) (lf 639588116658765836) (lf 990909030104334484) (lf 990909030104334484)) (lf 16846315699)) (node (node (lf 1237139) (lf 17046986878) (lf 1237139) (lf 1237139)) (node (lf 138001528610987) (lf 9150666023434607001652) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 129752305074196) (lf 778271) (lf 778271)) (lf 1711436586065690716)) (node (node (lf 99517413531813) (lf 1135006070465789980) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 9150666026733141884986) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 936838887815708708) (lf 16577781927) (lf 16577781927)) (lf 3326245))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884139) (lf 139648580960286) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028197556239) (lf 1728700) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058063) (lf 15570108472) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13892706443) (lf 13087604776) (lf 13892706443) (lf 13892706443)) (node (lf 102816485367955) (lf 16644407416) (lf 102816485367955) (lf 102816485367955)) (node (lf 1826967) (lf 7674638245168773726220) (lf 1826967) (lf 1826967)) (lf 15369674933)) (node (node (lf 3959660571) (lf 1144021520621748288) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472877) (lf 131954281152576) (lf 139101174472877) (lf 139101174472877)) (node (lf 876645) (lf 11409817642) (lf 876645) (lf 876645)) (lf 1148555360443678942)) (node (node (lf 1324114368157466630) (lf 1080966172666970140) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13893181639) (lf 9298086860234290741312) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915945) (lf 7674638259462424887334) (lf 136904835915945) (lf 136904835915945)) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 9298059819944828796958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 846754804398145544) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 15973449838) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1225023080049508360) (lf 1144013272338382900) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12685058227) (lf 1117009267364134996) (lf 12685058227) (lf 12685058227)) (node (lf 1007643) (lf 7010510423617259749390) (lf 1007643) (lf 1007643)) (lf 1144050661371822310)) (node (node (lf 10551960982613777399822) (lf 837756396002066460) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117051) (lf 139651802185806) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925283) (lf 1310776) (lf 1925283) (lf 1925283)) (lf 3326217)) (node (node (lf 31339370061861) (lf 954876376337989660) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877768) (lf 9372081002112122585152) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579047833768) (lf 129753513033766) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3350935))) (node (node (node (lf 13490266249) (lf 3473789) (lf 13490266249) (lf 13490266249)) (node (lf 16040583339) (lf 131952670539816) (lf 16040583339) (lf 16040583339)) (node (lf 15101206729) (lf 846773496096096264) (lf 15101206729) (lf 15101206729)) (lf 132507192074417)) (node (node (lf 46732801187861) (lf 15033720928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405189058732695592) (lf 138550545711156) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 9224371956932425629850) (lf 103364831641620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8255332411)) (node (node (lf 15101075617) (lf 1008898681950502940) (lf 15101075617) (lf 15101075617)) (node (lf 175926222979120) (lf 7379562422871689527354) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906676933) (lf 6567788577942053109796) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 128104447402121) (lf 1135043453861691420) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9372081019704308629600) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 11811618864) (lf 1941613) (lf 1941613)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p36095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ba7fdc7311f5a14ba743c52706d63a1a7fcc4d30b561ba2295c4cf08d614aa7fbc5970bb53fd604a80249fe712b41ef4ff18a1e3fbe2418534906f1f3c2a38853106d06b62bd81ac86bb149c1ae4fed899e11b4296435d86ba3a1a7e0c7e10fd2221c419878910623f040ae47938fda1e4a7f5c6d90daa159a7f4c7e10fd2221c41987891062057426c852e9ea73d4c0ae4f4f9e9e22121bbc7e106ed3f9e2938fe586ce3d227f1c52506ca05c427e87409f6b3ed43c44fe18e1a1c2c2b34fdf8a4a1c3c1b587469fbb10142184fdb8a0614643f0882910ee0dec298866b0e3d3f6605181549faf20cc4184fd5827e054a7e9c34d06f53f46292836d1f9f19143a24fcd824e0f0c2634fcb8a4a0db43a04f678b863d9a7e4c7891f8f221c7e2c7e106f53c762c885751e393f0e31486729f8312942974fbf9c4e36bc1688e349f7b1a8c3598fbb8c9619442b34fb98d4a1ad42b34fb78c8a1cfa7b8c4891ee118f637c871c8c6f18dc31e85669ef314747bc4fb5910e20a27bcc52f1052221c3c488851ef13e6628e8f989ef7142c7bd4f9f8a423e7a7d9c3791f6320c441987e89f5f173c3774fad90523eae44388849f53032c0a84fa78e123e9628b86190e513e8e07f8f829f4308ac2b34f7b86a63dea7c4c1531f121e127cfc50d0a713e763988885110e1f841bc4f9b86a6147c7ccc5031e9a3df443c84a310f620ac2974f978a423d6a7cac3bf07f53e4e43d88789f23147c1a7814102b93e3e43e8817092d3e364158e809f17206c7c4c83311021c727c3c71d1f0b3ab4740481790d6205a7c1c5091eff12247bf4f81868e1ac41a14f7f8992125c7598e809efb14743798f4d0e6221e443d88889ef714743798f4d10f221ec3c588891ef3057425887309eef0da43a04f758e1e1b5c7b9c52506be1d027b8c497102e21ac3c081529edf05e47b6c12102653dae2c8873e9ed31c742978ead9d5a21e27b3c6d70a4a16dc2b3870d0c6e1cfa7b2c0b901c53d8e24586b30bee159a7b0c6a10d5a159a3c8c8330f213d7e75781529ebb21ec3bf4f5b8a2214e27acc06d01c53d5e3738f55906220cc4374f5386f23d463c48f4f910e1f827a6c6f30e393d2e3c488870ef93d260908e86833300e40cc4f478a260ea424f45a18b42167c2634f1b831a168478d4f458ab6157c07a82ca9e8708741a54f418f7e1e5279fc583093a1b2a79ec5750bb13c962bb85d88f43060c1828efc8be717cc0498241045906e60c8869d1e4a071a0cdc1830f921f3c43988530f421e6c0dc81b70a7a00040cd4f3583223cd279dc5830d853ce62f68f329e6f01842634f3581de0b9477147cb8f2e21d43e54f3381160862319c58f0c650e9e1ca83a69e6310e43ca47f5904e1fd2797cf010f293cb621484fe9e5717a43024f2987860092793c08701513c9600a82cc9e470d3c5124e7f832239fa790c5770bb53c7e025849d02290f8e1f185da9e3b19dc2ed4f1b80d2071a778c7b70cd20a823d6cef10f5920fe431883e9e33052c0a480249e2f0d6c191476390ea1d8a78ac64d0acd3c4e3d887a503751d263a480069e2306142c781b89e1f0524193474d8e9a001a786c86310913c2e213841509fd1efe43987be9e1313e421a4f0780ca131a782c069098d3c0e2c885da8f8316442ec4751810e08643d887510f820af23a5c5e9030e1d2a76dc7ad10e61fba3a5c0870e9521360c58eda8e97180c422874b0f5a08623abc75710993c0643987a09dff062c026858703611e963a887a488a30e6c03284510b360f2a77ec5e9042d3bee1508ef98f4221cc3db4ef78d321b0a77ac08704293bce3d187af90ea1eba15dc0e905753bc643987c89ddf10e43b04eed873201342c383b48ef306140dc4755820a1d543bc443990e61eb2219c43909ce10ca775c40908693ba630280a910961d9e41387669dcf1d94772c8630fe53b8e34c82ca9dc3062c0268587035d3b7e424879990c61e6276ec571006a067276dc5850d320b2c00681b29db31d843f780a901fe0e9a76bc6031dab1eb443988448377061c02b81ba9da7038c0af87691da3221c3c44ecf8af2175a766c69905c61b1a75ac0551d693b2e10782090af6175a04fc09f09fd3b2634c85770d81299604b809b09fd283e36886e914170df4434886b0fc917862f08a0b14ba16b452d4a0d90da1ffe42f87fe8bc3178450785ab141917862d785b114c9177e2f085490bbd3b1e2908ec58916131a761c1d7039631c2760c5210a713afe2908475080a11521f1c3e3098d3af62fb86569d771c4c38885669d733a440bb8eb7828a009275ac58d037917de2fb85f509fd3ace415881590f62052758c50502a214b4757c77f1d5b21ec415480f8816116a39dc525098e1cec27f47598eb2203a755c111026912ae25884ab0e613aa629183bf080a11cc22a4ea7843a0a8c1484ea58e12087419c83289d470efc22c4ea18e1e1d0a74fc52108fe143c29a4e9d880a10ba74dc28106513a6663a8c7d03b6320a74bc51f02821bf40af8e958e621e44419888e864b04fc1834323864a13f41914e938b1617b431a4e91824a050c0bb4e8f8aee175a746c2f306f1183e3078e8b8c3e159a744c6110c42159a743c14702e13a162608e8380fe0fe272ac6610cba3952740c5190992140429740958122025427f4e7f81de0b2273ec1830331) (ReplayFast.packedGroup 6 0x2b74442829b1f8d1fae28c8aab155e0a6c37e83510d260dec25187eb0e621fb444848318e0e1c142b347fd956614a4242837714da1ff456f8aa51fde2bac14d837f0fd220cc4188e8115c12a9629487fd15be2b2c14d837f0fd220cc4188e810d5e2b1a3fec51909a23ff441888330fd221bc3fe8fef06fe0a6c57547fd95962b3c2d686d10dd11d4643587fc890b1d4484b8ad1090a1d44559837714da1ac47698aa515753b4e7698a6c954b1ac41a1903d15492b863578ae0954b2a941788e349fdf0d447f74ad194da0ddc5598ad120ea2aea568cab1209e0bc4568869315852b4626484cf15a21af4553504f956240f681e8fef158540f61a88ac29fdf1bf434984a31f392bb68448374958b20d47ea87878fda1e1a3a8cab306ee29b43a88ac515da121455d4aed957e14643818525209d2b165628a6c9443191c5104ac5958a12162888484958b2b1456fcae5159a2bb437e83510d26128c2648f9d15be0bc435e8aac958b0bdc5628ac920362b9a562c2f720a11d4656285251fde29b41bb8ab30ea22aea56bc7031f6d2b561758132958b29b41bb8ab30ea240f456a8ad7158a0bdc80dc51d203540f65368377156640f483a907c9fdf14447f7501b8dfa406a81ecacd159e40f417b85b109a60d4c14c8a0ea0fb2b9457385b109a60bdc36886fd06a21ba4432906f910e14744428730a07b2b2429c8a188ea314643a885250e0640f456a904f85ee3ff441888330fd2413c1bc503d8a32133c3bf86cd157e0bdc7fe85b121313ede292864520f91dfe2928fb68ea31d4456a8ad7158a134434947518a32133c84d869315da0bdc81e4693827e141428c86fd06a214bc414882b1062221c43d88330fa622143bf87e9060e0c2439887331faa0554837818901d21a4c2f68750a137133c28c8acd159e0bdc7fe85b10da242667aa86e8a12f1c0c84ac5250dae3eda849c5050dfa424609f83551ef33de474ac4a509463a52847c1431d6d41ee038907aa11b134437e83551ef141f61b68742a093149c275836d02e13a8e07081eb01bd288629380c71d4514e6293851102f614e21bbcab320922884536907d0d620ddc7698a6d0e12423429085110a6a0a641ba813d0a3e1f84443878902be02e423a8ab6a11b0d348238ac286ef29b4559904920fa1ac45108377056e0a646ff8ed385e22a8a554c07119090dde1a985110a4214d422e86b1027a147c242847d05320ddc1788aa7155201c405c8ed286ef04f428f8377110e1e240af80b9156d406628f9018a117147c1be87e10fca221c435878910d2057425886e8a1133d743f1508790ae19ca842c5f12011420e17b829906f941f655f90490a42144429a907d056e29b4559908185320bdc6ff4ad394da0bdc14c85df20fe2b4c2d88dfaa0ff16b470b507d8906412283dd05720f3038c3fe886b0ed941de2d78e16a0eb14442908feea0cf0ee41ef50499576419c5108ab3209229b2839c6ef0b2a131a824d04920e61c245618369208d41ce282813d0a3e0d4c7e0906ea0e303fc0a94f7181fe3dc23a9c007104e1d4a834c70920d1419e8338abea0df0bc41bc506d829641ae20484fea0cf288455981590302419a834c369207d413e1a6904ea0cf29b417b8d5ea0cb07c46394497891203e424b506390f61dfc0aa5061866e359a56cc86910d64132510cad91fca285a40dc8331035286e5108a1b0a4229b429a82990906287c15b85ad1c2e3a7c2ef47738fda1dca403c887100d417e17b8abea0a7164432b4fe58a4205ec7f24ad995b2285a81fc525209d2b6681f833720a62a8c56c8abaa0bb137c26b8152a0b712042194ad99566141428c8a6d05e2051c293812106ce05dc063829906fe1fa441988310a623a04357846715b1416624484cd01fe142424b4f4789163d1a82bc5b109a601c41dc846307bd415628c8ffd1f623a32829d03f066e2a8c5598a6d05e22aec5368adb8a32141456d90518a3240f2827c6450e85412e339885d90be217281fd03f2096285a803c519200d41363f2837ea0971c241b581470652051c1b58525024205dc1408ea0a08f149436b8740a07f2b0c81f8ab3208e285a56dc29906fe1fa441988310a623a047f6845d08e2119c56f8ad515d22b6c28a83a90c323a72823c367157629b455f904705e241263588aa29eb33d6409a5047828e149c28e8a6d024205dc0638505156e0a6423390410a613a666e081f11d31411628b8728a07f2b0c81f8ab2a0870a645365041906220cc3f4837ea07f29b417b851d157640f67fe883110661fa481dc29906fd401e8038ffc9ea7147c7a950399f261f8a81bc3551d2b147474a5035a0221b9a7cec51d1f39044e379900c8217044c0858024a06716ac1ef5031855a0e2a817c40509fd40b627d8436a0571a9c2b34ffb8a32140c3798ffaa05303fc813c5091ee140963c288331101408e7f986e29d2b3a540ae50018a4a4002810c4e909d60c9a80fc489092d40761e38080a0371b441a88f9ca03305747a8cf5106f93d3e7a7837aa02f03341bd501581f2054a809c87b0efe054a808c81510cd403e3688f7ca01b146426885031ed11f5643d87d4a017192c804481f877212ce443881f0965402636d86dd0acd401e7d8837c890b14842428534a00b1fb43f55003911a203642f880ca0031c0c3a04fff853e0dfa7fec4d10a0a)) (q (ReplayFast.packedGroup 6 0x1bba3a4c749107616ca88bc1c100d5445638191138dae1cfa888c4c30269443e2e585669f8702c40688fc308b542de3a887df216d443676482eea21720344175109824204da883c4af088544162d286e2a20718bc880c447088a12bc87fc4dd02b543f67d588070de618bc39784ad088d43ee1a686290e8d43e6328864b1ec143de260845aa1eb02e442a50f38c521cba878c69f1cfd43be3228746a1db13140b84e97877202e474b875107bd43ae3a883daa1d313e421b50e7816205da7e5c7031f95439637990d58da24352871c36d21c31c3c3a050df901a1e3a86ec83109fd436e379872ea1b33a4401250d789621b9a86ac62f0e5d434e26086eea1a3010401d8432a19f10bc02383b4a06b40d482c50cd89b61cba865c4df0e6108a61148328a193178c2b485b50c06208c41e50c78de64316368872ea187051c0bb50c18aee3a3c2aa86c09d2f1e344058e96a17f17fc33850bd8dfa42ee36887309ff71b447fd50b98772110a85bc5ab204542d620384fea167191c22b50b18a023a047598494a15f1414297813d105242b6768815aa1573d2c0ad50a99f5a14ba853c815105614ba3acc75910c142368468746a14b049401250a38da242863798730a13f13ec22d509da0ba1c7284dc36d208d42363148446a0f7404424a503d880a114a365c3b9088d1b16365854d0d893ff626e84429fdb14b4759901e9fd3049407b4fcd8ada3f063cc8e7c9f0f142c31e4f7f8dc612b41ec4f639da220a42994f338e061cfa77ec41109fd3bd61df83f49dbb00f4020849e9db3017c2634ec38a1a14d275cc5ff0e313ad63518f629d630e5476c4e978a3640f2443c46320f521ee2818f8690eb14647f448738a323f02435c5271d7121a628c8eb090c70504846485f8a023dfa42ac3551d2d214e28c8fec833315cc0cc484f8a323ff2423c5271f99210e0c28f329073075476142bb83120aea419c1dd1d69209e0c38ef4904b061c77e47ed83063b720afc51f02bd06de0c281b68a67146429942bd83120af20dfc185037d08660c38218842b061c10a4217830e085a10dc18704350e8e1ca83a2874b0e541d241978306065a0cec1830339110e28d8442892b122424a449989121262298c5190a611cc628e873082c7147c0b1415b8a3e056a0b0c51f02c11cce28e87328e5f147439747378a3a1cda224c51b0891111e28d84468883146c22044458a3611120cac18303291f663f687d88f571fb43d547c78fda1f1a270c83309c11dc641987708f0b20cc3c2480190662002003c863000d1dd643187748f9b218c3e6474d90ea1d323f8c8750fe11e5e43a8796904721d4423405990be01623b7c85f0edd1d3e435874e8fbf21ac434475d90f61d723e2c87b0f891dee443877a8fa7221c3e9475b8fbe1d6a410c7df10a920163ef88428fef1f7c3fb411d904e04723e7c8530f9d1dde42987768e9321cc3a4480390e6213a2a3c8390a8d138641284e08ef72084270475d90461382201c80308051d6e4028402823b1dec08e40598eba01623a7c75b00b1001e3a78006a06f1bf40a09036a12f16340dec185037914ae28c852a82bb147c0ae452d8a3214b283ec69901e60b2283ac12102e11cd628e87349ed714947b54a2188f6288282fc703207d06e62cf81b89e73061c79c4ecd8b0a3b32771c1911dc52136171884c9d431494750480f8a46203a0d9c18b036506c60c581b0876b0e641da40f7892203da0d7c18b035d06ae0c581aa838f06340e345378a4214da29ac5210a69127e245849e88ab148c22a453b8a4214ea1e5c39b079508b60c7822c88af148c22b44538a46114a22cc52308b1116e291845a8e8f14943a3473f8a4a1cfa3a1c5250e850b2e0c882ca859b064416642c983220b22163c191058d05d6293817482df149c0b741718a4e05c20b9c52702e51d0629287408e8b14943a250478e06411a2f9c18f0be53a462938e90a0a3047c09841778a4e05da7e7c525069a3f3a827c3c1098d40f60ad84dd08853fc620284349fdf15542ec48798a061bcc36888789ed71b747b54fc78a460efc2634f8f87d6131a7c0c5210a1e11fc29b4f77853a19ca786c6030fe73c343f94f718a163f5256fc4890a162b7a7b4c81b11013d6e2908ff09e9304f40a94ed38af6176a743c6d715a52bae3798ae38a161c72570c5191ed12b7e38e80ff1f1d2b6e36b86ef0d4a3d9a569c5250e1e3dda568c47f159f0ff41fb85770b2a1762566c50b1ee12b2e0908e868a5f1464297487989a221e2564c6f920192b1e2028aaf8a1e11d42174aa58a4205ec7a44a1b8da21bcc2858878910b1b44379850b099a21e637388670ffb21ec43c871c8f13219c371469388be419a242c46b0ce506b60c581ac86ef1a4c3818789208e149436b873f04e62acc53683771f02121414d8e06890b121455e4789956629b482f8ab3154a04fc34987fd0a4a29b4442829b157614447ad817b14360d3c1ba87e1110e1e247c884a5157e16b48454885956612143fe8ae9110a2b8a552c377156612143fe8acd1592221615b8e9f15a51ff6536905f15b51a4e349848515660ddc5368885157614e414c82b715860d443fe488594da2b2c5678ac9053614e450c82b706a61ff61b78e088fd703e40994693956612141bb8a6d0ffa0bc455887eb0d7a2b0c28c86fd06a21a4c25184c90e62) (q (ReplayFast.packedGroup 6 0x402c1c582a5118d31c66f88da11b0e07646384df19be207340f28c789be332240e78dca9b8b02e44434d9990ba20ba63ac8c5031e062c15a8dc520021b7482382af05663c9463a4d7f879a175a63ac2b51d1631d40c7818b1b320a5c6bf8a6d1b8b189412c4d7f831606340c881e303ae35fa6ccc2b51d1606440c58df11b8a36626f8c2b503223a2c53682a51be1371663a818d032207446e24c7583223892636cc6d03c6075c0f78c6a98db31b40f481d118e931b684c8c6ca0171c0c15a900b0a2e187c394500ba0021c0c8054e8b8e060ad4842924f057240043a192491d161ca481086bb2496192c92388e511d24022745c7030e86492415a82b920021b7436d838b04d20c8c92388e511d23a2a925c18f0bf2492c11652538b0206ba928c2af0715493e15a924d854a0e2a925c01f20113fb62648feca4930ad47245247860a37a291ac7731069421628b9084a2df05e40b850858e061d0c8428269056a0e2a842c2b9056a0c8c80087030e861ca42f8904722de1ae491a84b7098a14949239085003e0e7427f814d02f20e3c13a8174a48f0ad438187290c4a2312922c4750a6946c60bf8f96a10b0ad480087030e86411c8b787290d72421215ac2b5067e46c40bf8abaa48704fc81451b1867e411c55f833f131213448d885050a5e20ac40a9059067e231c4629219157146c619f91b0a4830c1469f523f85a234ba91bc07f090d0ad6199833f056a2ac284cc1dd1af90ad691f833f20023e5c3818743067a48dc55d84d1131204fc28288c5118e2a8c36d86cd056a29b417a9013157a18dc35c90291571404e26885ad213214ba15ac989027e0e442688505056a2af4238852d1abe20ac1699012a47f0cfc8238abea47b35641688d2a835708040d5523b8036045291cc0951d6e02ba91bc333067a1a746aa52358042008c8044157808604520a7c14f09b2055a919c5930dbd48c6268852ea45f1114061c4d50a5902f606180bd004948b60688cdaa4570124026849ea4530d343148ea0a44f120430c8690a44b10e410b52238a0614b2910c4db08812bce7c08af2a43f15f4361521d9d121ca234ec2c70d3e1a743a0521b89d213ac1945219a0021c0c3a1864b0d72402290bcf47090d102e2058024a42b116422b84c309f605da878c5a50dd13ade0218047093d05ce19490f10645049e902817502e6049c75b5213a0121d12908cfe1241f1d04805d00b0e853dce3878f72a41b1bf48ea520b89f210ba904c14702e5481e26183f8a40b050c0928170a14f140485352038c9e0e8a7f4c1431fd1480610e825c9d1717c474551ff8a2e47f63128728a3f7189421b5035899a40d28fcc61b0e5147de2669028a3eb087419151f382920b228b7d0010e061b6c8b78728a3e31a7c16450a5824e42928f7c6d1136943b676084eb09d20d9487683650e8146e62d291b8a39b0d840ba51b98bfe46e240fc51b103d471e28791c696432c842d58b14a33f0cc48e64163a33e058a8f6c3630e893e2e7c5901ea3d71e643b251e98aaa1b1a8f3c5850365479630d8258a3c7135c29751e18c4a09828efc3e7098d47762ca8593098d47668ec8454a3b7140480f51d98512114a8ebc187033147568db852ca3a73da47a651d18dce3d5429651cf8da22dc28e6c35b2397087419451c9855e09828e3c4830a6d471609f850b02a9326e64d8c5b01ae33528e1c4710a6121a626888689e9314147a451a18a0a468442751c18e821d0c36d86bb0c6d46fe3ab8602a37b180c76a8218a37704fc0aa4e9d8c323a728dcc6290d1146de83788289d673acc82c4f8d9eba3e323e3c5170c3210ba16dd01f103a1f1c16d51b58b9e0fd28d9c50923423a028d8c33d154546be05c90aca35b011405751ab813200928d4c0c708b5469e3da8218a34b113c24351a38de62b7a8d0c82b1eba3d2223ec47d0c8e1a3a8cfd0df088d46761979188a3370b042b35199873a13fa8cbc5850d8146563228744a3270d7c8c8c6451d41463e03880e2a31b0ee405c8446a31720d43b980e2a3130ab41ad838aa30f140429651858c86114a8c1c405086d46061b186550e8945fe2c88fe0a2fb1d043a286ef0e1a1c2c8bdc5910aee159a8bcc14106aa1bf47bc5177808a06ca8bac6d10dcd45ce2e085cd0acd45c60e08208a2df15f4363516d86c61d022a3c5470fea0e8a8b5c40504ea114a8b4c6f30da21c64371865b0e5d43fe05c90ff0889459e2ea86eea2cb08ac19451638172056a8b0c2a90715457e7c9915d8a0e1c728adc1af0b2e00240e3515983c237fa327c7f70f3d192632786490acd453e39f87410c520d348a78446a2af18bc3798fab21fa1ccc058834d02e9455609e815ca2a70f2c263515190ee1c62808d0110dc5453e408879302bd441e883815aa29b0f1c0628ebea29715dc74791498aaa1b0a3ecc3070fb2220a8a3c4cd204d45162048436a2873d24757ceaf0a5d45067eb852ea27f1a5c361513d8246020289dc08f015d44e63ef86e6a26f1c3c3a35135877e114a899c075024604c284ecf5d1f264272898c513093e0e7c7bf512f8fbe1d447bf512d8caa203a895c075024604d2894d121224f1314099512589f610d2891c0b902bd44862e886eea14f429c80f511f82ee447605d80c1004942ce23b840521653a7623b8e9ca237179c3bd502380e216c481151198dae) (ReplayFast.packedGroup 6 0x1bcc37c8b8ca6df15d42eb536d86a62dc29b5c34f16594b962be92e4a3f31aec3548fba973b1c0c8fc4b858e521a9c74445638ac62e141a98b9c8ac70d3c1aa8bd28aa315442b186c2a293011499b4e1f8a924522686cd9d1c3e0b5468647d98fb218f29b4c54f0ac21b0a9b3c5a1038d4d962a785570bb11b7e2ab85610dbe4c1296ac5610aba0e7496a53638a9e155c2eb5361a3ba175a9afc5510ab217629aec20125694d6e03f820ea6b3152c2a985d8a6af01240d8430d87e6177a0c4c18703120c3299ec04926794d5634a86c30a921b7a9a9c3c31d894d460c5818f04ad4d2e108917326954d3e596835516e14d360cf8256a697084410485971d1d39060cf91c89c77133480f4dfd9bfa39043328e3aa69316040d853478caa44da916cc69245a353a9a2c6970e294d0e05c84428e331bcc38c52b58b0a091495a53418382083a38cc71921454cfe34c9314a67b16040d9533b84460ca299cc5ff04b94cde2c281b0a66b0f1c22d53338e061ca2998c21d05194cbe0628024a65b0d7c75052eda5da4652995c2b307154ca60d38260a64f18342b3532583da07c4071532386c64652990c35521794c7e1b1838aa63b0d7c1c5531b8da22dda98cc9071216009298bc15b0162116a98ac5850d854c4e0c582eea53b3b74098528b869e2cd2525d28b253a292a81cc3791ea61f8c26f87fc9f2b40e41bd447988f23e52507c353203212945075311853629b2987c3531ea6137c7ce50198da20d4c1be90190fc2137c837530d9da23eac0af84df21754c2e0a09309869e4bc2983c6d116894c161cd848d098d41460849050a0f7133483d5303857e03de08f80f6a603048c03552ff8786445a94ec34f2539228e02d803b0101228645088a300494bf644f889d00491b9637284a30dd541ee83d86eaa5f70bbc34c82cc901f02fc40752f9915a22bc012520986ce482297bc6db05914af61a889b48abf15640c6818f0abe195c146529d86a228fa928c18d2539491619d92509fdb14047f650b1899242c2201c39708051d6e1cb875a9ef704f47bd4e478a4a391a8b7c583257943b62879244835704848b74199807e06aa0c1c18303310d76090835c82fb05f487652f58dfa0d4485d52f3899a4b8a8d9c0ff23654b4637983531ef11f5e18387d70faa1e4444492d0a5e33f240af440b88b2115c1e3840aa5df05fc7cf435d82f20d72976c6dd0db63f8431b8742a5d7117c1dc8440a5d33b4428f86f91f220504254877aa5cf017c1f283caa5cb0bbc34c86c0a5c72b3426f8adea5c3051c293870925bf145c27f4e47891a0e6c36b84c69c63391c1b98e30a5bb0d8c15a471991123e4c38c4aaf87320e7455752db86760e4a96cc50f1d814b5e1cc85610a9e127c08886c2a5ab1c5427f4e6b8256131a734ce691c16197c735520d8da24832962c201035d31b627e8728907331b496288391b0e078463c52d387320e6c1fc52d182824b3e1aa92cd8e624b2e258815c863b0c7427f4e8387320e6c2e98e82a2470d5489147c788ee1f1a964c45d0f8f0e641ce87c6a58f0e641ce85170c3210da8c2c39d07364612962cc6d190636540e78dc0a36b0e641cd91b4a587080c95b447b88f63bd2960c335043a09641718322a57f143424f52bd893a0ed2887c5bf221d4aee2c885f50acd1c8636b917c8e371c6c26b8720a573424c55d4fb58a623ed40af48338c8218ec2b344ed89da138c1f983f108610b861708326830b06144195253808a494a95bc57b256b01140d752b38a4212fc29392b1830204ca957d0411d014a0e94187b0a55b17b410b52ab8eea1ec2954c57b040a00fc0d7529983fe4a62953c683056d4a9627884ef23954a8e2ce81c6a5430fcc2ed529f87e6020294ec557038a009294dc597038d4a2602e805b051d305e60b8c42988b3a241108258982f0cec19a8c17251214942938c2d945e30865a28c1f86aa2c9260bc3350676311260ac7990fd9304e6098c2d182a073460f4c13982e304c0ef8c20982f074c0e58c168e9715bc3a552998b2e4a5e02e81c6a52b17a410c52938ea2419a948c5e30c053d067a082baa51f070c1054bab899e2eaa946c50322f14a26293928925170d4c1a88a2ca51314942938b35069e28fa943c50122f1311662285250a4e0dba942c2a10f764a0e3d28778a123142c37c9090a5030154935527f8116086293ec055037949ee2918527011e495a93cc5ed043149de7988194a4eb015c935527380ae06da938c057037948962f492250f2949be3ca926d9e0206da935c58f037949a63098566a4cf023c064526580ae425a931c13d0a0a0542930c829230d497e37785b71f7149761708134a30f13248c3525b8a42149c0c05259900a1ea292bc05b019149567988218a49f00ac73e524b8ae2488c924cedf0c05488e0188e7c8a7b14f42a08602a217021c10c4f638172119c7b1815ea1bb0ee422f844297d313442678be8a1331a641644d039a0634bc16b8d5e9a37346c6da82d71c7918fe31f9085878a114a810c513080a11dc30a83b1085d402e28b90dc9f670fc42bc804107693a2e267845f0a59025e07680970049389626792229be3133c2994d7789a616ac8974d7388ca18bc6b9872f094612b4296910b088135ce446888f101a3f5c22084a10a5935362828fb30a5d31d66bb8d4d0cd235ca15ac2b518ea)))) (q (q (ReplayFast.packedGroup 6 0x512e1e284c69d673acc7405449a3ba17628a1c0f9228508a678c82290049511e31789c6a88b1c0c7d254438c5240243a35441850e083aa1fc341156543ee36690faa87b1f54184543ba266127c1d98024a873012408a54379ed63a3aa1ac36922df0ce48fa404b809645baa19c87306f550c623585329df33be40db542f90421ea2242c5ab090950b607c8fd4a85745043f45429869e0d4c4e254278fc60dfaa12cc691a5e073c69b5303820e4c0aa11d3a715f11d562688754a8430bcc4c8404f821e013a3aac7e10fd23eac7eb8754a83f45e44da541d85e62be2945c3532515283e14d85ad141d36666cc8672a83721cc1bc4f53827a3d4aa0cc3411acd505e0d38256a82b0754940541386e63512a08c5ad053619caa07c191031e0c8aa06c7ff105d502e2748740a8131f2417c540789a24f0ca02c82b1eba3d22a01c29100c7018c0e3540181f23d22408c8110f26056a9ffc06d20cd4ff60cf821d066a09629fdd0250e3d4fe64098494a7ef16ac2d88a92a76b0bd49da53f591023f5c9dc4f3780ca3cda9f9c05b00494e9626686e6a1130dec8448154a28f3d3c97a4755a3c642ea375c755228e1bac395837102b20d4c6b6836f27c22b02981c1492605451e9d287550dd6451c1a7814106f61f843f18ed11eba3e4408b8133136603e408881530a122d9a9f8c2f71505451e8a38755238e0a7c5ba53ef822e3f229f6c07b021a04e29d2d1470eaa2df49f687550dd62b049d28ec0a7db1d545995147a28e4eb63aa8b6ea28f1d545be93ad02820d3c8a3850527cf213c439882910560dec7688f5d27bf057c9e6c0cd02a94eb63aa914716662b4c9b5d3dd224d451e3aa89b2a25b0d3c6a64755a5b21d54851888f1fae4ee44d690a311224014447879111123d741a993de8faf05043eb4755a5b21d545b8875525b21bac896813d26d603e4088914716c14dae96c8755225a4eb49b553afa75e0de29b5d36b165a4f9c7c3887711063b4480293dea25b1d5496c89ac8eab1bac5648755166a38ee6b3833515851d5671d91a101f244b215dc2bb01d21d5271dc6eb09a24f0c41588150a0644b407c81111c7626aa896d3ad22594e961b493a8a25b2b244d191a101f22394474813d09a24f0c4148ed1274a0bdc09c813314e6045c261811f024601ec0ad8025016202e48968b28a74b2b2428184d1278620ac41a90051f264b641bc834d279a4e9438e53a9866a4ea29f5d3c310563e4c281863ca70b4e1441553e98546353a9f3c78711063e1a9f2d00506f54f8e1a7829f06f54f8619a8d668f870da41d747558eaa1f0a891c14122454f7e09e850b02aa405e80b815ea7b73e1c05188810f0a4712985c0b9053e4c2a984c29f01724c2289cc34f27ad3b7626d871c875f0cd48fa404f875e3b7475b922b009d3f267e4815c8dd744e457f91390dd64b64851888f1fae2be49dcc4d127854db62838e3a8dd71bac89c93db163a140c9dc89a0a2734db41799138a6db1bac9b68b7ca76b16c4372536d8dd60dc496c82f31ace4e5c1a2834b26da13449e1900d105620b441a86f71f261f7c802871b0dca0dfc2b486690c06211421c821727694db69b6903887fb0ea41fe53d3881e13fa9e3c5070c791bae9e38aff278e1bac9ed939d15f2134428193c3105220ac7688f5d27a626429eec0f923414f6e3708f9f0d894f669ea8af4a7af1be47cacf950e394f5614f80b925e14f4e09e815d02a64dee08b87eaa0d73c6483546eb8dd60da46b6518d88ea14da375c6eb278e2be4268850327862b4c4158f5d201a449c26f80f902a62642579c80b23191bae1a693c715e6134c287919115f616ac37583730a6e117423a8af5077202e43ac8629226e131436681370dc601b49bd886c8dd7464457d86eb10e240147ff4af3a78e2bca875d0eb10594f462b3860b279f101c11585fca7971b1427c84e9227e0ec49e553cd8d9a2cb42688f5727854f2e2be842ea7931bc480653c785e6357a9e2c4db09aa1c729e1c5030a5d474626891d0a7831f943ef86e48eb319cc3ac8446a77f401440e503985e60de43f287df21ae40e426c8f52a1af129486b53afa75e3d4a826d37f053e41329ddc37127754ef61a78b329e773cec24f53bb868a359a9dcc13d15f24b4458053b7a04a05529dac21d1a7d4ece6a78c6903c234ba9d8c21d04b54ebe3f2938d894a4e329d6d12715a54dfe2d584d326fd4eae14d837ea74f13349d353a9843a486a9d3c13d20514e963788740a7470bcc57b501385ee404a9d0c34f1d194e7e3689012a73b0d3c5774a8b8b5a16ac5454a0b86a6282a9a9c12326a540666608c85019633aa505c6d1203212945054a9d85322a729cdc0b916ad4c3e17b8a7c9eff134c7bf513986a61b449878379094a44e43f24e299c52345c16a8db0a7331aec3548566a72f0bcc0a0834f272e12947a95397869e05041798e8d1ea64e343f253958da20d5437e90bb11161f7c371539385e6406a7a8cf5102bd3dfe24a8819102a1ffc4338f7ea72316b43724a0b94161b9a9c7cebb09fd428e1a990a2a71b1f7c86b538b8cea4e1442c538984260c228c8c36923214e1e0d482589e530e6c79453859f261c6a9c1c76901c52e164188b84a70309c43a1537f8fbe1baa9bec5ab0ce94dee3b780e2a6f3191c345537785462aca9bac6490e7d4dce2e9868aa6e3) (ReplayFast.packedGroup 6 0x1d4c3d9554986a6529c7e25547897204d230ac6150acd3a2e26783b91d15504e05580ad0049151e1ca8546a4ff3584a098d569e270a843dd87a524e9335e7898842981b1b5c3a247a18bd249fa16ac2d50fda17a43ca84390f4208640458cd69817303460584c6aa8b021c2f4821a80cf3c6c0e38067098d550e1ad83aeaa730fc4a9c55418026002c040553f8cbe4a42a9ec65d2521346601a80391a311ea63d487b52a7706f400282188703359c6b683811a9d54e62bc85dcaa6f3ca4012807707ed54d61b282b4aa67050c0b7524182fe3b0289ec133227a04e2710cd6d24823552685cd0b05ae0b547104d0b9a1e0b446855531839e07846e1552f9b5e345416a8e26aa5b323c1ea8e4aaa570b9473f55298aee1bb436155278cc619a473d552581da0532a60c35b2981548e41490ab8c5e53fa757ceaf094a42aa931c18b031a0822855c13d2156498aa90cf5d105614c2a02c4d12809547e26890ae9f6b04f47da523586620e4a6a1d23501c1348e6a18d228a873c043df927d0a860af27aac4d10b5614ac7aa86e2aa3b22047eb91869fc705e409086d71fc5546e0b89519826e04cc02d803d012d545e01f95158af606c2a89c49109160452a88c3610721543ea878e170cc23842a87c6650cc639b28e6c12102f2473294ec10f2539543634c82c6aa17400c223502b8d7240aa9abc2ed26ad0f5e2b4858d07ae199c2da55098ad60614a83c3a32a0b1fc43d1550388ce533a74dc787029d304625284af07bd0b9e0a3870f1d363f7a170c2e705c1303e6078c1109fd5406a808fad25e941be3798353027a3f241bd84b120dd54062688532a9ff201c7d58444a9fb142ca7dcf930c7953e62898f3aa9ef3a04756cead1f0d53d636c8f60a9e7127c36454f183c6488a6c8cd911b42075c6c04d239a46349c0f68d2c9a87350c0f181df1ab9350e6a481e71a8553be2d09152a9db0a9ca75c8330d1153061528331071148be4038ed1245d3bd62398ef4a97b3aa4058829f29814336245848f0d9120462ea807f08f111162238445095a433239bc46729a620a4a5e881082c305840af84af0962137426f844920061cdaa26c829289953a6090817b02e93ac62b78eb0a9cf0f541d14bada9022eb42378bcca9cb04f47e454e38dae4482a70c29f2082470aa6fc4cb15bd53762518f7ca9b7141429754d982820d3c0af54b186a652c298bc11709864c5aa6bc0c52669469e03e84868b9317242de8fe09d2b050437e8e950a651d6e3ad91a6a9633eac76894b0972b2e541aa834f17812e565c083531729535624085cf0c321a1aa26c16102be1294a2654d3900e3b44a2b54d18532463a875c78f21d620342508446902314c429984d51021533e2818530a20302e47688807291e0d343a286292201533623390dfa91e20a486f52ff80f24bfa525d28b14953e9e1998fa6a07f0d8c81f51db8992476aa3ac4c928e944c626991309f87034c7e15239891648e2811c4d3204542de26590b69d6300cc75852d18a064b42897c4d3225d4c8e36b9322a1ef195487b87448187133c23680b90185532e31d8fb8a993101c2fe54c785c6531634c86c8a1e70a742d780e307be02c41db84ad21e6116a967c1411f563b4437e92cea9870da482354c181c2028c85f526188ce52cc93054bf86a62da286fc0b908ce52bc29984d909aa12840af90df268520462528810a97b136429848118172204422254bb873e17fca3f54b98caa52aa87fc0b908ce52bc298834d10521d1c76888070c5243fa9f2d3e5106941e683c83de81870ee406154b780e2419aa5ac0410b060ed2a59c467291d52c60af816109be12aa6f8c46d1be152be2338531291e20a2a56c65308b552ae1b49136a9531ff43f1506fa0de1f82a53ced11f561ccc39a84df2595478e2c286c890eb0d4c3f087e910ea3eac7eb91e30955529636c86eea947033c29854a1905214c2a4fc3b50865527638491fca937443c10854998b7a1bbaa4bc57d0d9152561ce8399086d33a6379871e994b329406b8ce8a927124424782c8a9233aa413a9450a66b101499a548f900e3b4405c8ffd82c2057c2578ffc9f6311c47d8520780fe481a7d8cfb10a65481e9038134a91b032c649548ba21a0842a44c0b121b9521e20480a0a33312348cc420f825e083aa42c2f72721465e8cb82eea90711c42994ba988ce2ea2a40c46d08e22eba337c5ab0cdd51fe21b8433080a121aa3ec5031e99416e30c905aa8f7123c363531383224c4aa3cc077026951de2028456a8eb140424a54738922123c1665471853e2af2a37c47108ce2d62a36c1c1260151ae05c8b38a8d30bcc3735467880a11dc21a546580fe04d2a31c06d02695186240868aa8bf11dc810839b207940862458523080a11dc31f9020a05f148c817545d88ce02e4883c8071da2137c26d910687670ecc24f545585664c72881c0b922054cbe05f932e80d7130403550ffa8aa43faa2dc7f11079516632a8b54a1ff119c87f54578172440285fc40508e6514421a8629217d51562578446a8a71954a28c40508e644d2a27c369241d030e3c78ed1101a20a40618442a71f01c42d883dea04340849c7544d89b214b2917c0b9220d43ae3c78ed1101a20a49174e8b88be43ac74554058a0a5014296543da87a2222757c5051d5e498a808d011203d3fd625c81231fe9)) (q (ReplayFast.packedGroup 6 0x513c53f81a30b9a01fc1064649935e13845b5850500b2048409f8c2b2a9e20a44158835100e3d748028fd502aa03e4324837f28ca028c06680d706da324c20280c721ed324e5b58b4d08da26bc2828b59090e3a2c1dc90dd088e0e7c1ff8629086213a43a14649935e13845b58505027e30acaa7882b1eba055402c864906e60db406680db01ae33e47308c93018e48daaa7c9af09c22dac282884f10a62dcc5a686d722cd192661589af09c22dac282882b105a3d747c987511faa03e455e864916e60bcc57d82a31c0e0d044108b748c9313845b5805902421494483890b0dae1bbc09a91670b4a15dc2df806d169a3f84267846d20ce444c1ef8b59076e553c3244c2b935e13845b58a7f053241045b98c2b05e22bec35886b716ea2d8c7c2cf85278d30ae4d784e116d629fc14c904116e61b5c377850500b20484292890712160dfc3f187e91eba3f5c7ea885301f22d3409a85c907d6444c3a084c704e630aa820c84f05ee4102acfcd430a61405e0518abd0c4a10cc1cf94749db302c40668fd302ed20867c389ae89c3412402c43cf8df212242708881278d01661e78b6b2b4a0f3c5b580592b4518ce32a951a80b326bcacf8b3f202e2cbc51c8ed9079e2dac09e872b12122414ad380a7014a11fc23a8b4d16b20ee405c948f29b21df43c5878f0faa203422393430bd6136c26a8309060e3f5410c80e90f621ed4003882100de046c3198058ab4f26bcacf8b3f202e2cbc51c8ed9079e2dac09e847516b202e4a4794d90efa1e3c0aa814f101a135428480f908862d8c7a383b91699568623a8b58a02f28e4acf8b3f079e405c5b54e3188c61f7c3a8905709a629fca3482a315f60cd47188e00a02f1c3cad08b5906d2405aad0d5a12b4b1174ad1c50f0a695686387890712163a1c5b98ad3289e0da436687430c52534c43287f9157a188c74f8b4d20ae134c53f946905464ff457d559f879e56665b5936b82fe4b6280bc6550e850f3e51c83cf26d6405aa03c11723b94f9e08b8132a6d726bc1b182b516ea242c48390f916e64ee44158f930a0a4dac3a386f10e394dae31486550e6e2d6287cc36322f9405e1e78a39167e405c9b580f9135e141409e8907121646840a98b730efa3d74768882b22aa12949e18b7521f21c0c4d78505027a444c9f38b72a7bb43e488a5017879e28e49ee89af0a0a2cfc09e8e8110563d740aa88291da220d480289af027a4dac80b53dd967e26bc1e78a390a0a14a409e852516c6122c0c0936b10e652bc1bd8b590532195409c813314fe395c261811f00f6203c98c536b935e14141a68ed9226e1c3cacc50a783021baa1e7c52914721b5c5b983cf16c6429c0c0936aa14f1b5c5b986db135e04f485393dd0d7a2dd49dc882d0ea21f7c4158f931eba26bc282815501462af47a3833b169a1c6c23690230bfe390453f53dda7ba4b745ba53dd8e2e53e2853c6d716e626bc07c92dd280e2dd23e8d3dd135d12ce179813502222bea1e7c4c50dae2dcc26889af147214a4acf8b75214e03e436693b9105a1f7c9d28135224e1b8c09e8acd15f653dc59793030e1e1d4441480fb216200dc244851f121224141b4818106e20cbcad08b4d08da408c1e78a7f05f212cc03a807b0fa2046c98c80830ea5568626281352606241c485956b1579567e2948a392b3e4b740c0559f8dae2dcc9b5d36b135d5676aa98abcab37546c5ac4f8b8a0e132c7c55599a1fe19545ac5597a8a20a2475453758dae1bbc35a86a50b924dd2acac11f026547ee28b91faa6af16149ab832324360b8c34c8eff29e553a609094e8a89315eca2455938b0a4d5aa05c6d728163b02a73c56b29cd56460a3870f06d60ca2a9dc58f0bda54ea2a0cf01087206ec2a08842ab1f12ec26184b523ba081c1f585daa4b306f492c85b2ab1b1b4439a558b8c365532ac4c513075210baac3c36d018e1d1c27c84fd08b6130c0bb55858de63d3c85d558380fe04daac0c11f020e04caabfc257156555f688e827d24093dde2d68f76aaf70d3c59852558bd2542c0439254aaf300c4abbc5e9010e02a4abaceef043155ce0c8818f06590b2e24782ca941b283482b4ff5824205ba773c03b026132ae65580cb18c93b661a78b2e9cb73b9c0544e5782463b6202fc3e900be0f2a72ac11f1fe9394614f8e108eab1d541bd4e4f9ca23954726865b1c9d39467288e570cce396a7b4cf871ed24db2ab8ce351b5e07346ec556f828a05ba6eac1e503b2360a6d5cdd5039a36aa0d6c203035955b61af82b4aad701dc03e9569804a3c6499d41638772118c05c8162aacf15dc37750718a1241c2ab2c46929a5558e36b81210a4e05ec76084e509d213ac263911308a205ba0ccc2430331542e2b89222a1cb18bca8590e4aac31b447aa5161865e0d6c8b0548b80f6522aaafc07503824c04149859b1d95522e08681a529154636287918caabb1524364555b82f204840d59559aa3205d2192c6f90649554e0a395529ff713447fd542ba8560dea8a0c4a32281555e0cf910f0415283e17b8a0ea09305ec09090491d81555685a8566aaa70d9c752551b88ea51daa74c17b2a3653a27b3cf670e16444aaa8c21304b5553e24784c6a7570bc49d547d98df21f62865d4ff105142a626890a925e921d63f0887510e63eac25190ca9d2b3a549678828aa9b1c2419c8728aa97) (q (ReplayFast.packedGroup 6 0x26bc2058fa315f519263a48371147206044d7813d0e9201645bb835308162bec32487e10efa3a348388b73120b1abc5b14649935e04f43a4805916ee0d4c48244e19da24552259c77d1eba3eac4158731094614ba205c9af0e92102c597805916ee1bf41a8813f120e242c27084b316ea142c3248a3902425604099813701f204347ea911d0efa3d740b787d31f561f8c0a283090e660dec98c82130c520a5c94444b389c212cc53fcf9716d513862598b6b02f628e432484e116e919263a489af00b23dec5bb44e18e920dc402c840b09662dac0bd836f165e2ddc3248351228e39241a094708817102c3a484e1052e0a64a38821d14fe0cd40cf93fd084a095a270c4b316d6102c3a4805916ee26bc2708a3906a641bc5ba8b4d017256825a6c9af027a11740af878f0f262034448847f08ea1ac45a68b5916e60ee49a184db217513862598fe516d512ce2708b2f00b22ddc205845d0e9226bc2828531105212cc05894b1147214a406380c1017638c424344e180b22ddc205845d0e9226bc2828531105220d4802882b1eba1f4c09f83510dfa0c24657837b02aa2af4109829706821382718c05916ee102c22e8749135e14142988829096602c4a588a3902424c0c98c810d00fa04d2259c4b3195f01645bb89af16ea1414205845d192714c4615c82b0f973e4c7a644b380b22ddc3a4840b08ba12cc59795010c931ac45b944b3896628e429dc12106ce430a259c05916ee1d244d785050816117429888291da214a41b8815906a604f40ae818125a2045c5ba86bd16c61fac7c189ae88171d241b8805916ee26bc483890b0a762dac28284b3147206041a9813d212652bc9688b2f16b22dd498186bd16c63a04414882b1da252c4a53881502ba02c43149017022e19242058caf021a3b9a259c53b16d61f2c06384b30c9319242368b4c8f9714ec5b5946f096701645bb87490a762dac4d785050a6220d4802882b1eba20a47d587d309661b8416787cb069a0d9c597813f0dfa0c24399837906f605542f680871823086414c87b10f9a0bf23e5c05916ee1d243e58b2f06a239823e5c7490a762dac4d785050a6220d43b98121120e242c98190c301624474086813500da01ec61580e2896704844d787490a762dac02c8b770a0a2dcc42790a9105220ac5978fab102a051c25990c72b1a2dd41a686bd02ee2d8c05880c72aa6405ca3794712b3d12ce4d7853b16d6141402c8b770e922dcc8548b2f028e4c0c090890712161f2c5ac946f06ce05dc058911d021a30445a69465096630ae14c8a7e982326bc282805916ee1d248548b2f06ce213c416931b1c622af23e5c629135e14ec5b5850500b22ddc3a48b7321522cbc0638367242914ee3a4805916ee26bc29d817b14720d4c09e87cb120b3b44a53815f0c5202c405c959a8f9726bc09e874900b22ddc1a987e10efa0dec14b829928e229fc0cf87cb1ef62dd23e5c9af0d7a18941a08b6304c214247ec4197832e1f2c17e4749967e05f4acc420da76e3d320becb3f02fa1d247ae89af0a0a08344828154921301ec09a490592122414597490980b22ddc48491cd1471242684989ae920b26bc55e80a30a0a1d247c9805916ee0cc4152821d04ba13842ff8ce916e9208615292008fa340547a34749935e14144158853169a14c4324cea928dd08364d7813d027e28e41ae8b2e82fb26bc59f805916ee05f459789071216424c51c812102f20d84a8c81aa82fb2cfc058835d06b628e40be820d0e922dd43e8864901462af4198821d26ae095a324c05916ee1bcc4d78eaf01f219249e190af105220d408b84b11f561dcc09a872f00da18a406f846d28de51445a647d1854a2af23a4c35b0e120ccc1c5826706460ca435886cb82924262106c35b055208345ba833307150836154835d147202c44d7850500b22ddc379820d01f23abc0518abd043a0cc412e8f490bfe4fea106c9af0c924f0c857820d105a045c3a8813500da01fc5a6846d1821192626784c9169a3d1c5b1420d80b22ddc37981c90dc226bc4848905278642bc414882d106a045c25784b10232046c7d587510ee604d4397806d00fe162c5a6846d07b6037c019856b014a1d220bec9af167e0d7451c80b10a0a01645bb8b7309a214bca8f882b106a045c7ae877302fa08345a6846d0fa219240898b748c930aa436580b106661922365c21d15791926270946301bd13860518abd0c4a0972106c9af0162547c08b807f280204d20bec9af06ba28e426880b12a3e1414297882d0ea212bc53f817d041a2d34236938e841b0bd457d9303135e141426880590a5e20d43b9882d0fbe4c6c37180b10b4a07c40f680e308ba51bc1df80c5017e3bd41fd8041263105f64d7835d14721344058951f0a0a14bc9c6882c80b301641068b3f06ba54d40be8fe3165e2dd45b58b7327ea2082106c059024226bc2708b6b0c922cbc0a3836b21c605dc75086d7016218a45b9884f1052201c1068b4d08da031c3658b58896726bc42788350ee64014415881509a21414071806d06fe3d6425980f9203e2d8a106c9af09c22dac02c8649165e438c36b8b73185608348208a7e841b01643248b2f21c604841b5814702ee3a841438907121601fc387944f04ea173410685871d0930ae02c81210c922cbc1b5814702ee3a84143870f120e242c14b829928e2) (ReplayFast.packedGroup 6 0x33b449188f325f20d5406151b591ee253c66f890308ce2284008855d0046007c2ab801902fa56bc97c8fe302f2048449186572b0618bc2438d6e99bf4b548da8ced0aae006445f81c719bd33b60bc925899bf253c48188f70022008c00f801901924be466f83552646248a66fc0b908ce33b466f94b303b2074c9c151b5a5aa253c47b80110046007c00c834d1206119c8da84c502423ebc97c80c311e546d696a894f12060d3447b801100324b4c040848123694b4e23380110046007c00c813702f24be406188f30b9e4b4a96ac94f1206228447b80110046007c00c92d502fa22fc234829d2b5e4be47f18179024244240ba892300da02c431794ff270556be86f873706aa18a46068922a5ab0d3447b80110046007c00c817d08d222a686f836125f1229696a88a50a16142445452d58a0656c28dbc2730e813a560a0813f1125253e450936b11dd25061b081aa91433a544508521128256cc1a78371060623dc00f80191236144486380c90e06253a74ac8a1128256cc1a783030022008c00f8019029a4bf474a8e47022e4554a7e878a9d2b1c5c2908303091a143c96a49559dde4a52450c8a1120525064a08351128b4b2449149419142240c964817b1f2e149c09093050d9a0044011801f0032248c48d92fd0a163df2450c9450022008c00f801925f225148db89411246391c08b8f911da220a474095af0a0a22824a0c34f11ee25148db8e9522f211944a0850112a946de37c8503236e56cc1a781411ef2248aad9c0110046007c00c92f8a36f391c08b80110046007c00c92f90a063e44a7d878a928b4b2447b91b70df2149c09093052a0620a47d58944a36f46dc48d55b18a0a140445055af91ee119c29851b78a4e048498286cd0d5e248c47d86fd06a246dc74052c98242391a4a0c8f708be117496491b5128125564a486af12a956b637e862f0e65253e05c836f19f12516366892306a21cc2454c94f0d5e2512450c0110046007c00c88a10d5e22a27e8c6d71fa156ae0088023003e006497e55a98e12466629381472331569e28692d69c830cec7205517840a545aad2c4cb1599568627a84ef098d138e27184e523b91a4e26786929a87350c2964c6d89d631b2873c15501be04ec87347db800e1f6a5d1c34f17454c9e91595148c2f185c993559d8a2214d2a63c585298d566e13e838aab3308bc773558d8bd2442aaa7c0cd19e95476281951d0c7954d60888f46aa57132c2d586e298a303346285231822204ca7d6c6fd21763eb4918551fa786128c8504eb99d721a22a88c1df1b85540628b902ea9eb11943178b4ca9df1d6429c8ac08eb32b048d88a1715821d649c0cf5b00b11d664c48ab3053e53bc288853508ba2afc14f865921da3a7c55b8ab5077202e49fa85ab15861d6438192210c5233ec9c08e16a9df04f455986af15721ac455190711eba1f8c1bd834d208e50daa73c3692431421e3179086a86f0d4c56152218e0650da862c3b908c218bc91090c4a94f031c8595063819a418aa26c1cd1bf51f5e37e87d6a8671bf47a7430b84260c2aa05c29f280304347ac53fb8a5e12947c853f588d24fd2797cf2f250148f691e8d52a7eb0d4c0b0538f86a2451a9c6c29f26af0dec9a1c34d29d105863178445017205827a7cf4f0e654c6e1a8837a9e5f3cbc92752d19f022ad274bc4631d2d479e91591e6a58b06340c5820a9e0b3c14a77527d82fe0d8ca054f4b827a3d247a5815ca1f344842e882ab29ea182431d86889d3b145c74e4dc98a0e43e269ac6992a55348669a81e71a41030e05c80c3296651326cfc6d90b6e1bba6c2cd851bf237240e58d9e9b0b49f46c981d31b0949f60e681df1b7d496615695109f433e84148521588da3fb2900c02d29cd172636b85c90ddd45fe6e581e31b7543e6265901ea1ef056c41484a50a59438636b8c0d22fe1d027b3c6d71ece1bba865c6d721f140862899020a18f007c011814d2331409609e8acca02f15542ee4e618aea19dc31341bf80ae06fa1ebc3d71cc220ea7fec03b22753fde780927c8a8703a42a14fc58b1a015c92c4f8383fa3fda77ac58d24b13b9e01f92c49d5f1b541644e858ab61b22730cf01030938c62b88ed51e55353688e886a995f04f4282943291230a8c12b479386a6529a222c79311221e3c40680b90c5e1112255c8890f161bf42558f90901320243c58ffc96ef0d446a643a58ae60e94327c64f03052dd60c0812121852dce85284c696d70d4c9678fc496c705047e44b598772118c2234b4da196461a597c13d1f920dec25887e10fc63eac7ae905d0e612bee28b86252a992af62828fd494ff1b5c8704a39873e0f6a4d7c4632171241e36b90e28e932b1429646498a2a13fa02cc05916ee1d243248b75120e2dac4d78b2f06a23e624d7c9af00b22ddc3a4864916ea241c5b5890b147204842858a7f2186031c5ac8aa59856540a53fc9af00b22ddc3a4864916ea241c5b5890b06ce28e2485c13d25a1241e4838b631f3e19245ba874900b22ddc4d7817b1ef628e2483c05916ee19245ba86f30e9226bc285840b15f62b7c2518f7b1efa28e41a68351154a2cba482d02515d519263248a7f120e2d8c35786490e92102c57d805916ee2dcc9c98d67165e0ce455e46498e92102c57d805916ee19244828b732726567459749058c9205ec5b58905120f))))) (q (q (q (ReplayFast.packedGroup 6 0x79c6e04d7d9b0235f40f68d869d2b072c0e8944c9d0b322c0e78da69ae3152c7424d4b8ae2493a63acc751a93352432f86631ae135266a5865b1a912bde3d281b691ef0f341e547338a9a3fba2f5c5051f69129e15193fc8877141409f843b146a0d3c8bc887316d223dc1bd882910563b447ae93cd29b110ee09f850508762da437e83510966129c5aa84670a6220a441a87d31f5640141848af70bda1cca253c50508762da437e83510966031c1a886fd027e141428c8ea91692133c2368df123aa20a441a84a70fa63eac802877b15ee17ac399443b8876252c5aa49578caa561a47bc505109e14c45b2847111ee016221dc4670a0a14c441a9005027e20ac7ae815512ae033405c8a3506da028c7ea80f9105e21747c98ab9087614a447c88fb02423b6427584fb09fa3a5402c8eb90bfe188c30994430ce13ae621b8435090e0fbc09a49578a0a119c298882b1eba3f5407c8f9310523b44a6c8a350242255c02c8e9595ae31b67c38b6695ef04fc37e83511faa0554183830906f200bc07480a505a60864955810492af119c29888350ee60a7c7ac494b8caa04841b680c72b0e05dc260909e91ef23e447d86d729c62b6c53d8af705e23f3c1bc48cd9fae37c23acc05908ca2d5236fc1792211155e3be9070888b142405380fd02a1102e0cf82088187030c36f85570816252c477852902b2429a205c0c30dc2155c9b4840b2b561d6448185050dbe255c0ac88f7003e006406488b5295e0d3415688cc881731b43ac86df2b5604f42ab80c311ee240c20589231236119c2224c6d92961b7c4ab88f7265a18a439b494b8eb2240a466c6291199223e7368e710cb639ca3acc5610aae153c06186e1111d111605c90e5088a12bc8b1455792ae155c3ac88ef118e0ccc384861b18da467a3acc55712ae1c5c36f815912961d644a8c5112b15252e36f88f71296240c491835312a21364a5749519296240c06186df11ee248c1a984d11ec5252e4ab90690aaf155c36f815911ee007c00c80c90172336a2abc71712ae155c481855d95f653ba2abc5570a521b7c0ac81808aaf1b7c06188f706e2155c268855d08ce14cc4148ed1100e3a522aec9572ada248a2abc55d0aae255cab6865712963ae48d88950929746c44a54eb992ae23dc31783331cbd3a56233910302f9202e2d58cfa8e5b202c44590c48dbf56cc4ab872d0a4e030c37086de91271454ad4472d9126231a061c72d2b663ae42878e95018623ba74ad2411d71030e75c80c311ee0044011801f003223a47ad93191d2a4fd4491416188d2058286fc13d02bd419e23484448e5b1cb44818fd982f64b6275cc72d12053a56743891299bf53fca5040df906a1dcc06f495996ea48224a2c1c70519229687e88288e5b244c4ab8529128a337c74a892319be14a44a2895712b206044528019003e032447b8fd91f4e1cdc31484670aae006486f8531069a1cb4415891b1f260ab414981c70ba23ae27ecc8f70e6e18bc02c4e959eea060266fc94511ee0044011801f0032337c05c92f899bf006400f89450192336a4acc019003e2514008802325f125164ab88f7073a1234970891b12b225121dec3bd0a8d25662338529114a14c44158f930022008c00f801915d64bf24abc0c311d1250e2d79066919b0a4410e88c6916f144c24f48b58a0a04f423380b921d6534c87b48938e1e46641b581470ac2008c9d4821d05920cb2061c0c31285117e1b09244818756ac06192d51125030e06192dd11ee224c22f850509a2119429688291f5622d4466882b1eba04fc28b86251fb2525245ac6fd21a9117e22f80589127240c9b580c290c703e43c8445f88be240c06188f7116a227c449834d10c60ad496a48638a0a56cc43189229127119c2688303112614142968829291e22dc66f920d1175224e74a84d11ec6224a45bcac9116d0d961b281aa916b33b4061445f818605fc8e3437d853e0df2061c9430186117cad5813f109e141445a445f92b2240a061c45f11de030c47b89571206016414f8469073200441ce839b003e143c23f843107ea0fdc21780af26ca081c12a8e0092af250c22f89572b561414427882b1eba3f5407c8f4711f5255e4a180110046007c00c92fd0a0204fc42788b5959220ac7ae815501460e641ce891b23f6231a3c8c50b1ee21e1c441863c88bf1e4422f88b50a2e0e64008839d003e121c8da49438186244a45ac5610a9e030c360851301864b5a3c8c0c30f220c0c2b0854f23da223ead386c08f23030c22f88ef11ee250c4a9895725ea223c3c89147224622d24a1c0c31286244a8a3c5210dbd250e47788f71286451c74a93091175250e477845f01864d8c1818539228e250c2d58e59068e0a7c2878e1704960924a4a514786a20a7c8a3445f92b2117a741c71729dd25661cc8011073a007c741445f91e623dc061890308be133cad5813f0a0a14cc4158f5d1f26055405192c72b5e18f44ac55afa58e4b56564891aa5a7144c96b525989021874ac446df82421b7a3c4c71d1f261e228f6c5250a221c0c29c90c6a36b10c42178625015d3a0e2878483085e10c430e80ae99bf1c0c2928517218d253e0388c9691530d8c92648a18dae47b2061c8a111de253c061834d11ee0044011801f0032240c23388a88187337c4a788f70022008c00f80191206119c8da94e31d06) (ReplayFast.packedGroup 6 0x50c453a8dcb21be55c29b1c4cf27d5437eac99362a02b0d246868365060a40541828b9b069a23b44778720a02b53f43c584e9288628bc86f90ed28d52b362648acc97370d246868365060a2bc4285870b0e0613a45a0863d25e622043c28f7101f23cec59d4a43860a2bc21b2ca4317360d9402c4b9b97361c3c27492411659303638683630c8a450c9094b9b9a1a1c3c378900d26462cc21b2ca4309d249041a48d0d0a161c3c1b28929269620ac8e1436586ca1b5c5cd918101852e6e865836494870c145214365860a0d94521c70f16490d961b2870f15dd0d9668683490a161c2c381870f09fa1bc42748c0d06ca49045cd8a43027a1c744408785103641645cb90151e75303638793c916610d2638789a328be513c6868349114251c21a4c73d28be1c3c38582c7181a1c0c1c8838d069208c47104c0da89e3434606947193622b244d64c0d8e161c0c27491190aee1b24a369471113a3032a38c36328bd513ea27945f860a2692a2dc2a31c0d450e2be85770d1130363858c0d223243ac95d4d0d8e0626cc27e8d0d06ca517a686c7031a1a0c145a1870309d249045b74d0d8e0628f48a18d0d28be0d8c606870328b63d7441594db09a22de2a2dcc0d0e161c0c274813d1e9241c407c8f3b16cd450ea2f870b0e0613f427485252286446487585910d92516ca3689171d6951b61cc8e470252127aa2dc73d0e061c3c1c8838d054a0d228a1c73d28be13f40d5945b1a1a1c2c38184e916de141451e8b79027a13448148b6722863ceaa2fc3050e062d0aa2dc3050e062d0ca27c4e924814b662388058a2af00340404d0d8e062bfa182c7031a1a2bfc68692d902421c3c38582c70e060dc41a284fd1c4e513c1b68e4902ee2bbc1828de900b2099c8ab544f9a1a4b64274944315f21bc47e8944da01a2bf2a21c17b1d8150c688786eea5b31c3c6868a270e060dc41a292d9286250ee0c08d66a86334344c89381027a4e769ea90ed15e94b666868a249e474d2c4154a279e464e745135157853e381a686c7030e1e0dc41a2915725b234329b4c2d31a294b6636b870b0e1e13d429282c725b204a43778e4723ba15dc7f0818b1f7d4b66387870b058e1b5c386870309d21bbc2bb94f3073254bc0c593689a1b4b6468689b10e061bc4285871d11021e14362870b0e061c3c2748f3b01f23dc4598542f8b360f2a9fec95b02f625fa9f9c0ff0f214da68878efe82e304840bd8170a6cb220c38e534b8a161bc43fe53279f761d126d0d4a91ffd3436381870f264e34349de8da0a64f1c2c38782c69a1b4d2c36b87031a1a1bbc48b8a830e161c34381891b221d34369a586d70e1e1c0c1b883450e1613f427c84f509d207241788d571c5e1bbc2bb86c9264e34346ce812f0252321c39d81cf1e36371a9b1ceff0b0a53ca9abc0492a294d2e3818b7925b31c0c3878371068a4d2a6d0c7031b4228f2867c7e306f536861b6870f22ae433c3818371068a4b6438184fd024205ec0bb80b116de1414090894b16ba119c9a58b791fa201648e1829f105620d47ae87731b414d2e1798e34a5b31c3c3818b32a2af1c3c38193baa19f1c0c4d950878fa61f82165c491059511f623e8e8725b253bc0bd8989142e2ac4285834f27ae410ca71947088fb2b0c8438a6d29de11f44c48aeb1ef6220c8029471118a231c9ab8a169efb11d420290cf1fe111f62e8912105561b3423e80c3131253bc2858f7b1efa23149a18a16a10f072482194ef210e41bc4c45087942e04840bd92d1079a558c561938125a253bc2d7846f0a1e14dc23a8ab722ae421a965d2cb2141450650b829f20dd3e761b3911e8ea71bf41a883791f3a45043f440b7810a1d9c05480b701f61d4a98cc16d0301474628091d0a4cb075c932517b8f9e1e9a246c48f091a45ea984c33515652bde57b87b0a5ab123c24584b70b0a0ba437786c690831fd442588410a7a16d2963d45b0b694b0e245849109724aae08a8134a4a7122c2489438a41b15b40e8858d0b69451e2ba86810bb50f561ea9146a4130d9c19652038086544a8fdc03b091a124404793f2a12f163c93a942f0c691d8e41d883d1e021d8c84b8001015147b617b8a04a3ab06a412f51b5827a4bc28ccc5770d8d3bce0db8ef3104946162f692811de6086218ec31f063945fe1e88d9090eb0d4c43a517d8e1e513a173c36b05cd451e01695089b2300e46c851038a1633a287bc07528d90e9601c83a4a1d71b5cab350e58ae23caa74cc5171d310e9e2b983a69cc317c473050a78d2a54a2375c7170dd5427e12292c2a023094c9295003a30a030a557caaf01851f1e3e380c29fdf526c9a54fcf8a2650ea7dac46922053ec6289945e9ec713348084e998666527274ac4cf2861307e1a98c1e874f00e41d34e458e5e400c5ac4dfb86c61b5c60686550186233c8be4dcb8db2165c3774dc18db216fc3774dbb9abe353c0f58dbb253231a26ddcd4f1abe074c69b4da19faa03e47ac4b63869e2d8a6cac29f1f920dec2528fb09b2315cc90181829b0f15c473e4d8185be0c5c07a8ee2991336840ee8d808767144c1d94c83a5b2121a63ec65d1c8931e663e8c831d3207b40f58c78990731f463b8dbb03de372a63ecc8318fa07540eb8c8898fb320c63e81dd1bf5320e0e981db03b2320a6becd7d1d2a36440e981db1b2935f66be917f03be)) (q (ReplayFast.packedGroup 6 0x51c9818335281e447c0868e53234e04d25dbc7590a0a2edca91958bab222aca5fad3290a5228d47f3836716ea02c40638b3b2b861d641b38121028e149c28295d10a6220a455c8807043a2fd436b946b2956524c31484c7076e111c5aa4bf58eb2141429888350ee620ac7ae812116aa2fd414f8f5901f241740a984dd1ae62da25facbf72b9a2fd2a91cbc51796548c29853298a52562c9818a351fce0d9c5ba8ab90c2b0a9c06380c306ce0cd4994940f2239182e3058614ab17562cae986c4abaf506c56055d5883e1a2a994c3350c3a02b499455d3946a5746aa98ab8ab9f554c559558b8a52562c51a8fe706ce2dd40638e8716d22d9c5aa95cd88ce533cae5c82b2b933e4ca3e558b8a2e1c2430c87c72b161ab43508a35028e0d9cab98833279e3fac8908376ab8f0bcc1bf55c38a0a01645b293a329c136560be81590a522cec6ca95c316ca2d9cae2c1810dd5570e57d8ab89b2b365474394c396d2242c5b34d95a986570ca5f813d1b2a0162ae1c5172b162ae2ae0c0ad1e314e1e7ae8f9302aa1c7c99cc0a3267105f60be93872b81466e36e84a70f86188c309919aab832da41af8ab9282f0cc4926537389024dca9c3d38716ce044c5b2538786b645bc55c417d9eea05f45b44e998ace188c9c34821815a505a0bec35d146a570474c83710a0a04f40be8b670de611c4a67882b1eba3e4c0aa871f1572028c41055c1a3120cc455c4e999d322ae2adfc33b265556f623294feab77184c110825cab7320aca6d55b78c3a1a228b7c3330c4a45bc152821d2b6b3b3412c48218bfe0cc441055b38c3a129aad8c41f04c1564619a821d2b211b2e10e835b06461b2c75247eb8fd63dc29a1d3431e9d31de0e88c76ab5f05ec09081308c9f143c81743a78c9e0e9aad4c2d1119d3c5e0c781911e2d2266ad48898ab570114a8a55a991aa236c46988df0a0a1d4a80bc54d202d561e8ac8a6ca6d34da471355678e120caaab1c1f90b2e018aa88d4f305194566ab19159253254446ff81cb1ba154460e69510aac7369c6cb81eb03a631cc94c8d8caab745646d38d9703d631ca8acd1591916077c642515983ca4562aacc39b073a114c0614f0f857e3c3aaa8d34f146d54a60c794f2aa131a342c88690a9e7191c06188328c7f13e431f88308c93122c32454eb801e008408a544d9b3e3d82735d5131cd5002600a80090229049e88e8126a5730d847b786df007a48148fec6af0229479e202863e9b3714548f34d0b9a16366c6824d5d867e35748fe944d236205e456192b9142d48ee03f85d5042147f6199833f1561002e005923a9a5b0b2c6964e2382f225726aec33f131134c635086ad0ba253aa696cd8109fd349e14b80dd01a23292078c01501e2454a36ec6510dba52aa690cd271a4234c2693cd271aba07346964d2783a2076c6934da988e219d2694c70b0d2a1d1a67fccff1a523cd47114d299b5233fe6ab8d5105a20b4c694959319fd47c627e84eb23f938be19191f10651388e6ab8d2905ae33fa6d4cee3001a4322688ce2f1b52388c16b8f351a21388e7178da905a2388aa69c2bd150552a636b83490e8151e60919478a9431c2419b8228a823189428b947ea7933dbc07c8f8d1ee14516aad834d09663dc2192c1212ab241d215eca05057a29f48a28a80857b0af44b98a7d14e6424454286d7064a1adca7b8a7aa2db0cec4544acd8dae0c961a4916c857b504456686e112e629f445f88bd14e629d4285813d0df20d3c8bc8a8527922b6c02c8fdb1da21f4c974815d064a0c240468119057950465378acd859e25cc53e8a7314ea142c09e8acd087645e454283492226195406188bd1f79451626893eb14e543ee2899144a00f213c417885d0a0a0bdc14d9013282243ec803511b8dee446c38f549d9e8e525607c909ca30f038c1bd80b1069a21aa06fc0df230d51c609a813902420602a35c70f06591fa61bd87e10fd23eac7eb951ea8bf15bc62d87f30c09513eabd8a3a958b14145628e80a89b0e0c15a543192e60bdc4d8461f8c3e10daa0dc367098a430c05886d70d9a051c4a580c30e1e55cc1ae8ab3156e2afc233950309a220b441a87df0ee651a45519303223a04347ac89092085423636684ad21194f260a0834f28354a4625b85f71fd54276285909c9edb05ec7b650c985c64cda632c65b2521316e2b7803307451efe32d90c88a8b151406a80dd18b5151663280d319a90af617e87c908721efc15e8545043129865f180b914c14ede2b681e91cf94c9e04381cf2309491e28b8434a423144c81750cb8af6080c2ed50158af6080c2ec4f238186484432b4dfb8a0a54840a74dcb8e161c3480493269a1b04fc28593b71f0d30362c68cd6973739249238e26948706340c7828c89c31df425284e086cb028caa843499a1a0c141a483650de240345cd9323121e290a5cdd3231225290e1568c0c86cb0c141a484e92482240c274924111fe2aec1598c0c86930c14521834909d2490447f890321950d26686834906ca0c145cd8a4309d2490438587031b96218c79d4dcb96c203fc7b48b6c9487343452183489b37369c1698d9a948701642388a4297370c14274924115f20c146fd8d0d0de25132521c50b1e4614c2182d01514862e6c36b87030e1e0d141a48d0d06ca04fc182870b0e1a13a44768b3d11de2b3459d86b30ace) (q (ReplayFast.packedGroup 6 0x21743f18fff150203940708dd503e202e478d8fc316b5475619a821d06d2503c8ea917ca4d3188c9344acb82f62b2a909c46f08d22d3ca298b5a928f4e6c182894706e22db40c093e123f32cc42f58a3a95cb500c9984947a7365644284830515ca2db4264852f10563d744a580c306da048459891bb1faa028c07c890f16f2145c4a386251d72101c35d91f924254e6e1828abe95cb0c14572850916da1324297882b29f62cc298bced91eb1465614f8058a2a739241b98e3495cb0c14569959128362b92484c10d121144f61ff84050ef6146c5ad50e79d12129a801ce9105913e561b58ea08ca30dac0a3832c860b19447ad83049ea30bc4502445b827a3a72182c65106e2116c1824ce18826108c27f48d784b256ac12e477f802a047c8a9468584b2452412e445b91ae1ac436b8e8706e2538c3778faf02b21dfc27c845b0d0a2b6a66ec18122791a1647f88e529ee245a22dc39b0022030c801864303021a04342919508b644f413e82eb05da0964ac348d79fa222bc4568ada860b0c1484a465180b219447ca8e8721ce41242928371060a144486394a90dae1cfc14482730caa4f74456813d0316064414f94a9069a138446b80b91ea23384ad48cdca1cf3a1c7ca8371068a0a7ca5486d7060a1cfc1398e069f93477c78244e1827a41c427090289f2b3a1c14f86a50dae1bbc87586b1209214247ca86d71f92245c66a874522260d3448d84f5027a14947f093ef23b93f26292913911ca23a466a90e122260d3427a8fe1280e53927cac29f21d628f436b88ad19aa1d14889834d0de23e5266ac65501863eea328c65100b119c67f091128ca333541b88671030219441b883050dae14247e48747069a2eda7e4c6290caa217c07f8af50e6e2892328c6510a122edc1a684c90a5e20a4768882b1eba1b5c7e4813d1e9217ac07c95db02661d1c08b84f922c64c5c5944fc98a121324297882b1f261ac451e863d1459194636b94ab0caa030ca4186508ce333547e48371060a048426485090a5e20bc42e88350ee620ac40a8f5d0dae0db43a38629053e11c433885ff10be51d407c839f1eb204d4058806d02ee439c27584fb014610da7e4ccd50d624b2409084c90a1214bc41a877310563e4c7ae86d706da576414f84711f921d1c27e95a102ee019405880bb01c601b409a80f9020e04347ea88e500493f26aed86510c7a245a66ac0591f92574ca2c837103020a7c9f99047222a1954144827319aa4e6c51b54598dae52ac32a8629146e04f457c945916ad574e84d95d327e72dbc59693f315f1574e36b8371060a0db43a38525028e2564140832d26b60a1c13a81212926131c22881212ba634d409a55d380fa0fac8648d7d14f94d6e13a82870242524c26384510baa4d6a9bdd50b1dbf3b7c8724fc986e257840c086b12ba60a7c51b8b2d16de04f41a7879126f63f22af0c6b12bb24b2409086d70a12252c1b68b2d11fe2dbc5ab829f0df211a4328874709fa05dc058871d0f22220407c87711eb1577e0e18fb8abb30dac38781472ae61b5c7ef92c90dba5762aeed07115f1576e47488e50ca31944aecc64b1f71574e36b94ab0caa030c32586dd11fe3ee2550c2bd1541573615e8a10ab872dbc8d98afeaa4728dc7d18a24a90706443e188c4a8b341c4ab2877c9b2b1c5c5a4c95129dd29ee02c88fb96ca36549ba948311f63f9451a8a7b05ee283c2d68b69027a3ffc3f087e51da21f7c5a486cd096252ac8b1945896933fe43748b49094a514c8b18b5491f73654a41937511f63f9451a48fb853e23ec5b494bf27ea4e8e5aa813d1573552497886290162546a47dcab911f64e8a800c36923f23a8255cc369053e0dfc3f287df11f61b148008e9f0d9a3fe45a448fb91f623e455c54839b2a4dd4595829f29064e3c51a8b6906da252c06188f929d1520e09e829f16560d3c9c793d525e22da45aa80b10c65502e8828210a7f70dac4ac53e5aaa653ba55cd19b15712fd65958bf516c14dd686a8b3aa65308745595323824604da95cc33f1acd3c563298f14a29f1b543644e9d81720ee4231914e8c7f11dc74e85830c7d157638b855ca28b13e427d919ea1ab4dac6ca43859c0e0e147244e458c5e39126cacd9516c1421e71a8ee326d136560be89aa86cb17fc1b24bf9a59e20a4a4184a5094640da5fbd087060d2f96902911d02e92526110900890e714148e1475980fe51c20bec17d0eb22fd22f5c13f0a0a0d3c439837b1292055406d80cd0bd525263be8f5d1da220ac9fd4947868251123acc17d17ee365486a850525ba2fe42978531099e2b342388759128e25249ba8be4a1ab4c8c6cad2dd16ca2fe44274c6d869240fa5fcc82b1f2631b25fbc17d17ee2fe49f28b6902f2048437e850516ca3eb44278059069a20a40ba8fab018e43545aa4bf9a81605f25fbd40b257236542829329146a3dbc07c914517ee2fe423895211ee145167b780f90a0a23e447d914516cd4ae69f281790d624ae2a05d32919da28d29f2ca352653424c5b451a7816221aa6cac6fd0df22fe25fac43b167505f60be89aa976f0a7c9f291c282fb05f45954b758bfa08841a14add8692444a465d1591af905f60be8d950a0a14a49948bf5146a3f9c1b38b750162031c3ac8bb70a6220d43b980c306ce04840a39303234e232c56e940b223d469e06183670242) (ReplayFast.packedGroup 6 0x2cbc55d8ac11d0220d43b9882b1f26030c88185ff2086231429d9303024244748a0810d08ba434409a4b2f8a7603041b393030242149c19a83af054e08748e5940f058213d488e9367165e15f4a884e6386ce0cd415391cb281e1bc488e871f0bfe2cba30ad3030a7618545614e31a606051c09085d112120aac9628f9c9bd71bcca6f4d73864e3d0c1964aed95da3f525f2c81d01463a6a597c21d066a069c12c44dd8b363af204dc05901361c5c18284dd0a72157414f837106de292ca778e091c920924121824b0462333c6d88e631c6237aa26ec30523aa2cbc7528be50a122edc5258509176e0d441a68e8110563d74090850915de03fc838905d027613740bb8d73018e2ca2752cbe5053e3a925fbc13f0dfa0d445fb4ea5965a04fc1a8902506f52f965b88e8110563d748424b2fa3aa026c1828be525262cbc740882b1eba4be42848bb7069a0d4c7528a25027641c297cc509176e0d4c50b4b2f853e2cba949c29f0a120484aa9853b0162031c55d8e8108e220ac41a8f5d0ee6038c036813501f2054c82e84dd1ae62ada5f2c75b17c94756358809a9c6302947189294965f28dc5978af8a10b2cd409f9071160140963f18f5d2bb92f9651f8b0123662dc23f5c71727c91d6eaa98ac285fb22247ae87ea8137026c02c40b582f6463204dc09b016a1d6a0cdc19b05f91d6e182850909120a7c599813f16fa14741a886fd286642241bd862b0c5e02943f087d30ef61d6c18440b5813602d45f286fb053e41bc3798a2d11d223940bd918d165218bc9a146fb853e142437d4be5813602d41828be5053e142452593d716692f9614f850902f64eec0bd8f6d01f204340908b351faa3d743f1837b069a247c4918be48137026c02c4de1811e0a3a597c35301fe2cba04dc305016a026c5be8fe51bc13df62878f7c9bc328f46d5d3f51a2743b45ae4859833e125e24b82ee908711d481e447d90860a6417894268137026c02c421785464d3204dc0b5013611f47f2829f20de1bcc2848a252346210c6d084a309962224178872f14622814317821688fb3f94981829f20de11f4a2b87e310b222241bd834d075e0b046d58d13146536ae28788af115a11d4202914d1b563fc49348653210936ae05680ab25f1344e234862f0ce6436c448c5a50d9a1bba408c33528b51e0e23784691462085e4088a32813702d4182809b1fca28fc09e8b01204a210cad284a50f161f8c5a9916327562d7c4088a84813702d41828fe5042e28fc542847d066a1e0c07c90ed053e04f42848b5f08d202e48ea8e351c0e055428780a311222d4c23f947919e60324136809b1b56091c21a489188d2132c03894d10b5e4a4c3b64783843a0cd414f8923123e04f4981850902a61e0c7ae91d50ede21743f18b5f06f60d349d4889108de2d4c7549491017e031441080249123463423a94bd1a262d4c097894e842f0c142848a3f0a3e04f410b815508fa028c3e4c335033e0874448421783920b3c14f83030a1212243be8f5d0f0e1f8c4418fff22360bf43e4843908fa085c19a821d0546378298dc50f04be10dc21a847f1dd924660639476908703fc84e40b5860a02d44218059060a2dbc7408835200a2df4599829f2635210e02c8919108538ee1a88aee92333a044158f9315d63a044158f930a12245631e8b34908714245b8829f165a1bee1a893d6816b01641828e3b2802142405a8b6f1d0220ac7ae8aff01fe46cc838905d2a4614ec26e80c71ae62d7205ad401060a38ec1b88509053e2dbc740882910563b447ae94950302353c48a8919147a04f41a98f79296245542228d6d0df602d4059811904d609940038d371a7e1ec442154959d0220d43b98471053e245ca4a51cb828e0d9c8e5549592364502a03c0c70a7550061828e3b16f945069818121028e14ec7ce80b1280138ee71d805922820a7ca03906f2a45501e09094071f463a0423888290a7602c406390fd15e9501e57c836701fe4b8c861909d0946031c44490db0c5e2d5a8a0c371280e06046b383352281501e14f940729073a04a2cc82b28af3e4c575541b84ce37a2a03c12126060d9c48188ff2186447405880c7021a2d5c09a846921fa01b49c14e3b80b238ec9f9cb711f462c0271dce3b06e20604090850916e23a0441588350ee60a7c5db8471069a256405894951eb14fbe59993e1947a424c5b751d38af2176a790cf210ddd372628494dd23452b2e8e9901e928f2c0457c890b2b850c161828acb27de251cabd84e0928f4f844a3853927e5251e182894709261b12565d3ef27c20c146e4959d08ba2b2c09e90710efa3b4440383691d4218a432a945716b54fce1828a3a9b932b2c9f7813d20e21e0440b877d1da203fc1828b79205237242528b4f28a6458c5ad4acb860a4f845658a3aa7df0c144a38afca7c3251c182939b95fa3e8c5b651d58efa1e1c44180b908d2441c38e4bf797ee0dea6eaced129b1251e4a38dd5227b1c0c38b8fc3a9de0d048ff4f1b8b5e0f826eac3051baa2de44a39381060a2cc437c813f128e14242448f1b289e28ec14f93d525e20dec5ad80b10fc244f432a847508ad3c6e487836d1296030ca744dd5a736251c18285091fca28ec070d19100b2484c36e833506d2503c3e182c1122649a48cd829f0e1e087419484fb0276475470380a3048a05543c18f5d0ede)))) (q (q (ReplayFast.packedGroup 6 0x1640368469053e43f49c14a47828e0d9c5a6451d82fa2d82046c0890a3a1abc84d808c8a3b291c28e8b1f17262e7c608cb7d0f224fac07c84cf1e8e2d4a5f2c2a315092e7e523851d163e2cd25c9ca470a3a2dc458fcb1f0a0a1b5c35b834925923f441b6874700b2470c4158f931f7a245c31e88e497233d142fb4b1f8dae1adc1a492c906da1d1c47f8fbc8a3b1474523c089148e1abc58f4b4daae6447a58fc089148e2d34483853b016204840a385270916248c5be891f0d66144c55c8b1916be131c2338b1e96eb16845a44b4d920e2dc25a4c48b0d66144c75d95548c1312043044b238212043c88e4b1f876e2c16282853110522c144154b198db23fac75d90b4960b201c221848b07fe4d2c27f4aeda5223af42cd84c6957340bc3898ebb1fd6512a524c5131d69291e4838b6892b30d4428286fd09663f524a3c3511d5a547ca7e888890c7042407b46fb90c63d1a304c5cf07f917be0c6818f05151476044830489c3030c293818d214a3c12182c37117e9026e08583b2811b05f45f940898136022404685ef09c2182414f83050a3a3d6c5cf43058bde138404683050c120a7c0448f5b163d138604d85ef06a6138437d492989f6087419c8625229a570498d46fb81120c14046809b0bde3dec59194ef12a22c7c14f93f51632026c2f78353027a2ae4044460981360d4c09e8089011a2dacaa492f10c5202c405c951b17250c162f780890df653bc49486090682026c1a98159060a0dc41b78e488c131bec304492b91721aec3548f14925317bc044809b0df653bc1a9813d011a124c5bc8951232a55249788629017222e45ad46fb81363dec2f7c08d0bde28ec044817b011a3e5c5bc45ef8bde023451d808902f6026c0468b310df6471c02c48bb86a22cc245cc62528a21fa635d8f7c8e633eac8504609811a2de22f7c089011a3f9451d451d8dfa0d4407f85091faa1df47d587310946490a1bad553157d0226044808d27350afe1a98a3a832f04f409f8a468113026c0468509032e1324740882910563d7404482bf147604f41a987e9296102260cb809b1d0220ac7ae88290fa6132428e82cf011a14242448b31027e1bf41a8875323760c243bd942b011217ba15fc19701363a044158f93011a14241b8891306ce256405880c716b6119c5a68abf0c5e554c1d7805916f20afc7314197811a2db204dc30516f6023604d8f5b011a0dd40cb95230c1202341a98e81105252c4740882b1eba04f426485090fd34f34a154609aa460d4c2708af8832f026c7ad819706ea182404686b127de3dec046419786ea182404681970d624f84524419786ea0c143048a4b011a1c5c0cb95cd05321fa451b419786e21c5c3048375060a0dbc52581811ac20d1c6ac82cf013607242e8819f1ad234ac2b681968c13026c7ad8608913304340d382ee8c13023404d83750c120d4c09e86b10a1222645b784c91d0250ac414882b20c652c244cc90b20de0a6453e95b31575182635886091132520c51e46098d6228f47cc8a36811b0dd404d8305011a3d6c304892b128d0236358809b1eb60c1404d8375117218245258b71027a1424740882910562cd45be8921123a3b443e992e91eba3e4c37c8f9129b20c240468f710e3e046c08c87a101fa552a45cc375060a28fa304c9290e2e2d244948b710c1204f426486b120522c02304c9290d6222e445d8a2b289a03fc30485171fda101c22e843517ca476a4a3cb71128e3e8c5154929947e24a47ad894796e23e8c4a349299eb624a2496cfeb24bd24a65be8a3f0a12124c4948b7109922a144968299195d24b609e93c310563d740aa80a3069a2b0c19a821d054e0ebca638256925314241b88923123e2dc474084c9105220ac7688f5d1f263d2407c92b1022e42bc8aa86b50d4a02c41a6871d0e361bc42ff82ab29e64f3caef829291bb060493f46178db21b5430b4859866a216244cc353146d11f626594b686eb0c1404d847d18221ac429c8509160a24ac1ba84c91f4638ec537829928550dd6495850916ee372444c80ff14fa0a6457683750fc620544948d9f0f8e3d8431d901f29aa132c5c8489986e2226446e944d0e0e182431d837704425322495c37116e213245809243125a24aca2685170c321c1c31d840716ea1ca26e4ca7d05e22be2608c3712aa62c141bb4b7786a22cb2582c5d122420aac96284c10daa1ab487c8615a9e60e748d480c288fb11f40bd86151fce4eea30ac17b1eda0bac6b3447d860a11f430a8b77182213249e1882b2b9213249e1882b1f263e8c284863d16093046740882b1eba2ccc09f907115fd2dde5b78b71165a0d446e48af8965f04fc3ea9389270d185630a851d059e11f404d850909122cbc2648e81105220ac3e98f5d1c622ccc09f86fd06a22ddc8dd875d061250ac05285ef8bde3042718d483165f2dbc2848b2d165e14241a88a7d05324f5a597c905055617449628fd5237603e40518abb0c3a240c597491589ee05da30ac47d060a185448a8b7c965f0a9c09085d11212067c895825b0416087c13c827721b12456284830509924f0c4158f93122918561828b7088fb026c182861527e611f4a418fa315fd11f65b78b2f15f211f453e4b2f8ba2048429d82ab15f24b8c2658b4b00fe2cbc09a82110c3a4cf2597c07f28824dca30ac09b060a1854a0380c31c62) (ReplayFast.packedGroup 6 0x153e2a785610c29026e05d809b22391e0e56b8b7886cb04fc28586f9238a0c241b2871e86eb0dd402c451d853e2daa15dc02f05750dd61ba80510a3a112c282847b057e2eda1bac0510a3a112c282837516f622ec5db43758f0601441ba47838a3a0144225878316f61f645bc47838a3a014422585050a76501c0588b7b16f22d6c23888a523851a761b692188a3b0164028851d0d3a513c2258505176d1a76028851d011229ec34e86bd1296112c2828afd166211c414f91c329c22afc41a82f10f0e2a047ea82a301f20b4c90b950d1be51a7628e808900a229ec1b8878306920d1434e944f0896392428988f91e763d1c24f86db22961cfc72c82731c0e19b43348e53083a397247cc0f911ea28ea34ec05106e20d241a2836d0e861a7414f8e07166209a45cd47838112014453d81110a3a112c5988b791d5a3a547a38b4e8c6f372c907451d8112014453d87830c6e145428e849f07320da444892188a3b042428e909928691e0e02c808900a229ec31b851315a61e0c36d8f3a8f070da4750865501f21e0c22580510a0a28ec5ad8f4908ca5482448c051121d1e0e028878312a60dac09090c30e1e051cab98637011229ec5918ae92aa62b4c441c6db29f11e0e044805114f6501c1b5870f028e55cc09090c301862c8c90b888308e20a7c3c1488380a22fec14f808914f62fec4a6836b0e1e051cab981212186501c5918bed242e11a43c1cf9504ea384231bc36915a63a8436d808900a229ec028890f0d7e335228ec051157d11ee0288b7a889701445b6408d8d661adc351863715b9014623d8f5b08f61474046878300b20144225888327ea1abc68948838d5e2df2225c50d0d6e1b5c35783491d8251b439f89171f79014635b85210e2e112c6b48303053e41bc4918b01123e1acc8768b5f01722b0c351821d11062a141518dc119d6378c5a485671d7649a40a593cf1c36032414380511de6370a441c0b908d2142c17893ab10ff368488387e090873c645a4444b8a1604f435b86d729520d2439f8ec3069a0a7c9ea94e52272045c763844b1d0e2ca2327d14d1e32193a3c1c0590f061abc51e47838d6e289447c8a3f0a161bcc14f8f4d1b4221dc440887f11063d447d5877110ba40143c1837b1496210c39788910ce5210e359829f115e22b4286848b0a4218a43178a33229a546c42180b109863d6455c810f012d23e628686b70dae0d24760946d163e1cfa28ec47b0a3a02340448a3500b223e4a5f829f027a4f549d18b6891f3144429087031d0e431c47c93dc92170d0472447e784ba0ba412d451d88f602340448a350a3a2d9c7bd8b688a3b28d428e813d00b24f548768b548a3b0d341a78a7f1655138619c821d0d0911ee23d80890d5e147223dc08d011213843f38b2f08f60dc40c08dc90a0a05f42f5890b16fa246c48b8b3306a652bc5ae86471f6211dc859903d09865462485c90b123e248c59a8513169a2e4c5af8fb108ee535c81e8f1909864a725c9c5052a0620a4415945d0ff92d363148647116a2d7a597c47b16de37245a6447b946e28d42828dc9147a28fc61588532a0628c451985cf075211ea3f3c089011a13841b881810a3a38ec3f38b2f06e214140c08d67069601645db829f29c20d4c5808d4f05e22f92597c6d70a0a17ac02c829f238653844158f5d1e9203e40998139023e1a8c3599099165e0b5c1698d251aa206646a04b2f965e2bba3f3c08d09c238ec5c984e106921b5c292808d0112147471d813d09160dc40c08b6f0a16016447f829f0a26398c3a394ab069a0d1459694e5236a0dec84493d51a8a1e4408b87e70146033c55d8b57054603e42638131253a217485f901c9cc7240c7de4e3b86e2060451b850500b2359c1a58a2529c20a7c9f48f509c6353cc7d04ae5843a2b926e4c64515b935a61b883451ac30dbc5258e489ab3043c1d94caf9e320094111946a973f0c8c8f9832897272dbc5a6cf7b16e12cbe4678b04963f22b47de44e18d6e1382582ccd5295523d67a48f4b1eba1294adc44e1811a02241b88bf51d0e2d84a618a34811b023429c808d011213843acc17b1f3d13865b38fe51eb641240bd812116d22cac1a8805905fa56b48c68b54860b06445a6408d8112138404686af06090236270808d01121d64282830502421f64599835112b22edc07c813500da01647a388b7294e2d441cf8e8b16b91f664a3850528b2214c8e19503164e01645108b288eb31384044808d060a1adc1b8834516ee2cb45b78af9027e1bf42858abb0eb201641538b2f0fc60de43c882d30fb11d66285829f27ad138604484e10d5e5742270c08d0112147458f88f5122e0224046851d163e23d429d80b1280e030c35b81210a0a0dc45918b5d08ce14c44148835158253fc3b9862f1eb2016414c8a8328e21d6403d84e091eb14ec05886b7280e0d9c0a3852706e2144c5a388f52ae6503c233950309f20d2c5828829077243f4478925900b12d1ea0380c30a7614145918f4715d622047eb88532a062d1a5a6c3af11892c7e28e88ff16de14ec058940701861adc5918b1f169a29f46e4829906fe515c3f14b4da80e030c29d8b2306e251c43ac807b15761386a0380c30a762c8c09081471f3a3fa416282ab0a4e138436c8b4889c314ec05d940706ce122c29384e126b64cc254ec29f15392c7e1b8947116ae)) (q (ReplayFast.packedGroup 6 0x21dc0668dd4915b299c4569049147922b653383f717423d6c8ca88f10112142426688af145a22b4287813f278e343444080a3142e206c24a839f17c228cc23a8fdc97c313349e38881103612541cf93d7069a143c28d83cf07fe10dc31186369743299c4789191232a464404482db144a22bc456805915b228148cd8a16971f16ac2378f7f073e10bc2ff938a91e30afc02888f095b30bdc56c948495ab182c2174a67857e014451f88f1824205ec6b38ad50d89193e56c86e687ef014415f83b085b70afc02882db163e0ec216dc08905e60afc02882db11f63ffc9df905885b7143c04482f3057e01441d884cd0a1203fc82c91f705b6490c40e88170276137c15c900510fa1c74a7783f71eb6193c3848339064e0d345f043f787ee05ec7f291c717410fde7ad8a6687633d6c53d42bf91e24e0409e83f7057e1af41d8834f27390ec615f83f707621af457748f38a7228a2478c3f7057e1af429c8a248c9f510c52243f79d3e0ec43278089270204f41798fff07ee1f843f28ed10fbe0bcc876939721ae458c5c7464f9d3e4e0404482f307ee1d6451846158c5e19cc42b88071f5643121d8c61517ca23c41d882bf0d7a4fd457a86bd11a2233c384848b1ab2193a478c2bf0d7a23c44678b0111a2539a478c08917ca0afc17983f71d3e2d4c47988f129cd1fae2d58e168c2b2f9404482bf0d7a1fac30a4be580b2365415f4be3a5fe35323f5c7eb057d18d62c7863497c33a340444b938ad2319230fc5170c3d221644280888a870b4c2a14b65a08202225aad38f0111153e80d808887370e6c2a746518e1e19425a7c02b276d2d36171933e965f15b4a784b1fa74e0222574d0550111272686a89c895bb213c04440518dc20142540d40f2ad525669318fee92a71554aae4229a81e08a24a6d2632935251e38191c0897f12fc72a454383b2150a255c3550955243e0c7957c8f7f162c3df48f9a342022245dcc9b1956034462842bf857e3e7a3ecc3350fb1224615395b690ff1a6479d483385d63d1a3fdcebb10664f423a9c34b1c69192e1539330857f3d6c15f447b819a318a1d8c35301120bcc7468f530fca12943ef9174857f01640bd83b1057e28f46d58b7c857f02241d88ec308ba05ec3258111257e0a7c3a98f7b057e2cd48768e9f083a11ec17b8ac30f07129c542475388fe142c0448a3f14621b4437985ab09a61e22325cec308ba02243258f7b160243b474f82f308f5192e04486159d3e14341fb8a308a1b0bcc512447b9ef60fdc3a98be287ef413404443b1811205ec37095a707620fdc35f86ab053e11ec51e813d122e4ef49ea92f116ba02c47dd951a88f704440448f47122e1c3c14f8111257e0e7c35586bf0dc2569c5a885ab08de44bc42d86730cea18a42ff8b05279e40221fbc089053e0fdc09e8aff05e6571c3f087e51da211ec5ae945326fe2d4223dc7df21ae458a1fbc17b14790ec6044817b076253f443387fb07ee044414f82bf0df628c42d5846f22610fde04494fd0fc60a7c15f95c714490ec61d880890dc2569c1fb81110d7e4afc1cf8f47053e022459385ab08de44bc3f2837b069a239431b43f787620d2404486e12b4e1434290848b1ab20fdc7a383a908fe04242a895370812025421843f786e20d1404486e1164e16ac8a58e588763022437095a707621afc1b4830522f90ec638780890dc2569c2868521091635641d88f47075211fc084812f07ee15441e1906b1e510ec66ac829f01121b8438795a70a42122c1d880f908f60bcc17b88cf14de193c3c18aa288f70dfc84e87e28763022437095a7257e0ec42a8917c832f19a472c40e18dca19a438d40898112185205ac36d0c6d02260448f5b01c201440cb8b7b1662016445d86fd053e3d3c5b5862f147602d45ad419781123d6c02890ed2092065ca27805916b64f5451d40e1811203847ad864b0e12122c0288d591fca11ec487891300b228ec32793f516b5192e07086b90dba0da48c88ea10caa192c4488f2290a70cd48e540e181c21d6404447d9843a085c21584a681c3014451d805116f23dec5bd850b027a243c04495a709163d6c6ac805924260a7c15f8abf16621c3c1b480e10c9e2bf45ad80b90ea60bc454087d910a603e40a9877d0f0e441c9b24853ab4e143479d813322661a6408f8cae8fb3122cad3870f1ab2193c1b4821d1eb614843ec81090f060ea423f95371a6a052ca3547d9ab4e4afc2c1917c8f070a8c1b486dd0916042409781291d96070478292f7195d1d4e05c850b10fe3ffa259c70f06d251ac7a1832686eb0a9c9d842bf869e53f4867408980a22db4044817d057e014459887830d7a14543ec837510a6127c1cf8ad7294e14140288afd16f62d6c7a383510dfa1d4c4ac84b3169e0b4c8dd8e8b01ae2fda3c1c05116f21e0c4a38c1090a701443c180f912b22dea3c1c8f90fb20dd44a580510f0614140288f470c7a22047eb88532a062f8247cc7d91296141402880f91faa3d74415853108ce2d6a30cc61909022294ac447d9857e01448fc444b899e2d3a1d9ceb72456096a15fc0510fb223e415f861506ea112c51d890f122653345ad88f50c8e4084a6b80f907663c6247cc05116da14143ec940716b6119c298882b157e3e4caa98f4d16f122962048f470752120408495368fb301445bd919106e91856028808916c9) (q (ReplayFast.packedGroup 6 0x50744428fff05fa02240ca8371068a120a442c089032a0db4028888515ae221c09f88ad032a252c06188ff0d3922b653d91f715f1221e0ca8b2c910b0d243a081950d9a1b6c5b787e50fbe1f8c7c98089032a507428593a50c7a142c7c98f5d032a01445cb871d20ba03e4a7c4483a83a38d216dc19509060b6c0ca8089283a3ffc2e6805906ce051c02883710c8a417ca5584b30db639fc433c6452956417c44186c48907120c2e6c19516e10b6e16d819516e2120eac88aba85b714eca0381950112014416d848315760d9c0a3870f2ae65074a0380c30a76554c31b8f9504ea0a1c43381a3041617348a54867953a37fa241c089032a50743f287df0fc62b9c58e8bfd239e554c81a8ff917fe2fcca4e8be685b702240ca941d01620d9c0a382db20be1f8440387e3032a2be42418b6e85b71f943ef87e31f262b9c58e8bef2aa60a9c5ff82db0e3646e43724859a8ca2c9a408cffd011e46b4104480b8a2648e23f5cac901111fa614c8b648fcf01ec43547c3833e082a3c9cadd106a40140448b652b8e29ba3a1c0892b8e2c02255ca7d073e5194a084483832a23fc4818f93102a022482c93c516c2427407c90211e8e2d5c4d78b4a889318bcade437d8682479217ecad700b10b6e3f087e30fca201c7c987df278a112425084ad28d10afe36e8645054e2b920cac37d09060afc0ca871705fa0224a77829f16aa0d4c507872b02b20dc41b78a730546382215fc2db032a1c5c1be82fd0112120c02882bf11f61424a7784cd141e4fd42888625095611d420288b9085e18a41cf879327f112ae2538a7885b7065438b837d05fa02242418051057e53bc50793f505b623444678af514de0a8c10e83390c4a24a4ada956685cb0b945aa437d85fa0654255959d0e06120c1be813d0e2e0b6c23a8fc302b2289c9ec4483832a56742418058895712ac1be81950e2e53bc1b882fd02b20dbc945890b032912ae16d8b0086fb0df425581950d761c2435487428957022425582f7032a1c5c54294ef06fa1f9c0ca44ab832a0df4384871729de12ac35486bb0e870da41828cd50e8512ae17e8089095604f41be8051057e23ec28481952606247c4918337053e133432c8709125618945af84a701722a142d68887211641ec5a9834d073e11fc5408ace86fb0b6c580819505b6233c46885110e2e45f41b486dd0a9a1faca7742fd86fa0bf43e18811053e2d54516437d81120df440881950e2e53bc28691ed0fcf1894253437d832a3a0c3f3880b032a0bf402882bf11f6142404487c310224c0c19b84cd0c4a2abc8ba8871200a0df41a6940f1462144423f88588fcf202c17e82bf0f86204404486d1032a1c5c1e68ff90fbe53bc3968a330c4a1fa217ec7c3102212ac7ad8a45027e1bf41a8808925ea22243ea830904263d7415f805114f6142416d8a29032a0bf45aa91bb052e028c31287e690b31334312917510ce205424a839f085e10cc20480ad2a6d12ae2558058902314e40ca446188c218562d586148f871f0c405913d0329202e0ca853905b628923e1c1950f861c5c7ad8b3529de202c0ca834100b228fc14f808900a205ec6a282a31f02177c6b285ad0b562a6a405c089032a0afc4058509099a144416d88df11c228ac479938d02f61f8c3f285371eba1d4422e8fd501f211fc8c695af16422c549ff8b1a901714e453147c3832a0b6c38487c306d21d0c32a80c310160cdca07900090173f9451247eb86725534a078e888f873f9451f44ab832a254417ece8303290b9604486d10f8612aa0cac19505fa3dec04486d1057e2d9c28482e5166612ac5b587c390aa3d7406691ba85cb065417e8089027a3dec15f8b670a1253bc26682db15fe014419a87eb0f864fc43e484a7033e028c97280f902a21e0440b82e510b11fae14c829f150656cc02c47c39416022217ec2fd1fb228f2367c29915050bf60ca82fd0de6142c04486d1057e1f0c8f68a35099a1b3c575878901f222042d2881b092a0e7c9038a310b564e023e1c88514690bf60ca82bf024205ec7f2850b011204cc07c86cf16560bf497a46cf899a2b2a327c46126f90fde14d8ad8832b193c0ca88ad0d9e0fdc09e93bd25e202c405c863316b91b3e0ca83f70d9e0b6c57f89171236466c56046cf81122a0c8c88ad900b10fde5be8195915a0fdc36781950c9f0a7c9c041958f8622bc04484cd027a409c07e851f05b60afc02888e315de193c5398f5b00b22ac40cf82a31016065423f8b2721821faa405c46908de2ca4a298b26832b381c6c982df032a3d046f947c38112464402c83690e1e133409e902701f20afc02887c30d8a0c145698e9f2b4643b43a184c508ba030c3148135233601b455a8ab7216e2bca3e1c50f0112464402c8ad906d21c3c09e82db00a229bc53683350f8611d423f8e0714f21d0c2ef8a77017209d440547c381122b6445e88bf0a121b741b4870f099a409c07c821d0f860cd419482c109f649a45c7843514ee02b4a3c8f188d9f0fdc45688af166a0fdc4568089099a04f481380f905b60afc02886cf05322c045428ac3066a129c0cf92e48c9f022417b88f10c9d1b3e04482db16023d6c02c8ad9150a2044561464f8112133481380fd0a1212241bf864f0fc21f8c36986cf102a3e4c24a871b223615bc2a348f185ee16c49e0837e915f14249e391391a1a) (ReplayFast.packedGroup 6 0xafc05b8add105a1f7c04484d10f260c141b99174857f02dc3c9830506e60afc19b805926220ce471a43378f260a5c834833715850afe05b8add0f2620b43ef808909a20afc02c829b150a29bc56982d98d9a51a215fc0b706e21e4c18283730ea602dc56e82e50f260c141b9834d11f203e414b813d10560dc415f83cf16020b645be437786e2060437586ce860b2b7441a900501122ba41bc82f714dd0b960448371004e14340ca81811abd02de1bb80b7060a0df47bd819516de2cb435e82e50a122d821bec027032a0dc40c08377016e0c147bd906116dd0dde0448195283a02dc182835306ed0cde30d84e085b34d2c2858f5d0f8a3e4c0aa871b014617fc9d881931dfe0b6424f82b909d635ca05bc0b7066e009c0ca837103020654a0c8aba866f0cdc0ca8089283a0c14596834f06ef04f49d78088866f0ddc013819506e2060405b8195011217344818abb066e0da4a0786a90dba439c9878d5686ef02dc0ca830516e20da457c890311fe2c7c90c8b60860b06540138a36816f02240ca802706e206049d68a36804f02dc1bb837d004e022428290a90da20f6418286bd15ba20b43ef882b102a141404484d111d223945958ab10682067c24b843b833e0a8c1a084d10dc6476c2d280f904164bec0e182c3188a4e621eccadd0112009c41687df0a0a42a426883d915dd0df656e8089004e20ac7c98505215251f459943058fd202240138505215229ca013c37d004e10ec981940701860d9c0a38121060a24247ce443b8fd229b2013c37d26060b3ca0380c306ce051c56e88291f56022428290a90da2048419a8853043a0c143788f9d0e5e009c0d387e91bd236bc93b92ac86fb02241be8add105a1f7c268955301120f64551437d95ba20b43ef808909a20df40448aff07b30bcc8ba437dab962b721bbc0b7032a0ddc5bb808908760f649878abb165a0a8c0cf813f0dfa4bd45aa8889053e1f54a7e805906122dbc109837c87b30ddc0ca83d888770654044941d07b3153c5964377811206541bb83d915760cd471a930f06e6516a1ecc367032a2aec19a8e4886ef14eca0380c301121b440ca941d157623fc57c9553206a2dbc5b08a1b1646134c7a38b4a85b7051c7ce40b7816e0b6a1acc471200d0b26036807d234e038a05bc2c9087602dc56b80590e06252c56e882f10ba20d43b99005105a1d4441588151eba022428284d1024206541b8946f053e401cae383591faa46ec07c80a3090a12cc1bb8ab728ca145c55a83b90b56193ca5d83d88967252c061834126261aec05a448580b20a7c051946f02422a8c28b86251d7213ec98b4359832a0dc45778ab114e61af41a0819f05462fd424b88851c0102de164843b0966252c56e882f10ba20b43a8882b1eba022428284d10242065402880b71faa46ec3f480f901461fac560891716ba2a0c233819f28ca2d441dc88bd0546252c1ac8059090e430414f950f09090d66151894b01860db409086450c3a34a412d86c10b8e082c10881c104f21f9a05bcadd105a1d444158f93102a3d74414880701121414268812102b206541b88b2911c6239c59984670fd229cc3a18bf526da1c7407c80fd09be136ca328155164e437406680b728561f741ac474382420444a328b27077222f2259c36d069212cc57f87eb15dd12ce56e8835200a20b43ef808909a20bcc7ff80590c8a1d1c255c6cd0dcd10ee1648ac309562b744158815011212cc21d905916020d047ae8505166a46ec3f480a3150a0a8c0cf91e0887710ec5cc44b389562b7441a900510563d7428286bd0a2a1d0c14f8b3500b23f548dd861b01f2028c06b849f28ce3d1c1cf8b5f1d162d4a255c089166a0bf65648b7c859304840288371028e501c29d83670186030417e870f2ae60b24aa98ad706ee12ac53d84b326062424a5044b395ba20ac40a808920b22a8a255c367028e1c3cab9940701861a72164cad305925644aeb42c980a20dc456986db028e12cc164800d1cfe1b341b3870f2ae614ec060940701862b7441a8773200a20b43ef808909a2048437382f3026a2bd4036846710ce46548c342fd8eb62b0c17e8add10563e4c282833523961bc438e8b7c8137501c06193030a76030404d42fd85fa0f3e5808fa316d10bf629d80b1280e2b744158f931052201c090852700a2122c9aa84c716be2df41db8467278a110a16dc2db0b9a0bf41b6894b079e2b5c2554885890e34d4a3244ab818604840ca808909562aec47f8b57115e01641a082a3033e0a7c2348e01090e01fca32890922e2041c6a644ab8d7a014453d8509011213340ca87e30fca3d7440a87df165a46ec7ea80a301f22aec02c9485095612521e7c19515760bf445688b90112065444388af033e0a8c5b786f90a16252c5ab851b027e04841b8888510ee22043e9878510021dc440d81551ee203e4a328b4b09a6118c1dc88bd17ea0f3c24a83ff073e22fc02c84871ca122fe05181210c3a096c21b821309d60c2476c83731eb122f6755851300da28e424f48b98112065444388af0546252c5ab836d1ffe0dfc02c8645032a2dbc285813f0112221443b888110fa1874403878510021f7c9b981551696028c06680d701b6134c1dc89af07b60ffc1cf84370dce13a484648afa61e40ec53e48ad8fc63e4c4438885832a3e1c5b744838c3a518217ec089032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ec5d18bd887bf0f7c5ef448594a629a41a88a4488770d4c1aa8b8687bf0d541a98b8a876309bcab8438f9dde49e2182c6690ad23bd2106c5fb0e2905c655f9321142d053e285820c81eb07546c640b7804e29d2028c051157603d40a7817100a202dc5b8838f15f21abc596830521a90e3e5b88b6f02c22cb21bbcd59108503d60288af902e2053c02880b716e20ddc198813d02b21b2c152835b1e2e240c5b7838f01ea43521bbc3312311053e0288abb02e2053c86a8051016e508c5b6414f82e2014405b837715f20f7c19f8b6d239e4d3c5b88e3505ea2cb453e92cf0fae2154157877d05a60ec4066814e87bf2db41d5d34f16e202245b7437782e202dc028837707550ec61c28d4487572dc4198813d06b6087490d832310fe03e45b7850b0de63e221bbc70906620dda1b2cf19004a3aec99d4305827a0d920b8c05102e10586967887715d5014605b83ab23621c5ca778051004e05845788f970a22148409e8027060a1abc5928b3b06cb4b3c2ab4305804e1abc47688ef167603fc1824161804e2bc40288161076204f401391f7168105860138afb183e3d6c02c816107b20f7c0138625166e2ce423f836487bf134c2d5939516490f660138b40879f009c59b43ab816e4dac1d543af8b5644c21d5c02700a23d6c5a1813d004e01641be90ed16710e3e482907086fb419c31791631f6a12c4406888d21b50dee314864a86cb1014ac44359853a0162172c48b16e902de05b82e506b20d9451b4377843a0d6c3538b9e86cb05e455d833f054a0d841c44359816e0b940b84337941a4ed2182c3392a9a30fc68a86210c2204a47f590731ec10b968d8853901c10afe2d584d308de1b44722872d077218543a880d107bd06560138b2482e7009c59f40b7816e2aec05b8ac1004e2acc977924102fe13ac9688941142a288c6f58a1c816f02dc0b88a371ede25048e686df018e030447f803d0186025a07ac21d1ab203d408f81231e3238ba07acd59043a0c8ca49921b254a03d40b98e7f1e321b54263806500d20a2a07acd590d66524c09a8f472132005400d80f501022ae457680c91d4d05c60138b3c816f06540b882a502fe3e7c1c890d5069a0d8451f8a25147a02dc5164171832a03840bd805105361d6415f834d02e213ac76042bf804e2bc40138b25016e2cea14dc027168506560ca82a506b60cc40bf838e832b3f94070c027145d02de8d193c709461cc443b40898a16403a028cb45004f02dc02885eb011202dc56e882b1eba141402891bb014603840138a170fd6067c1518a3d0c4a0d041304089816e01442f580b7004e1fa4502405180a22ac4013819506e2060402880e1016e2b7441687df105620544148ed10112141426882bf027a1bac14d819f054623944748b330d7a0d045fa927f092e0d340ae84b108750a6e0448027032a0dc40c082bf0dd602dc56e829b00a2038441a900514e623944748b3321061c0c1a6894706b2016215fc02700a228b214dc0b7057e0b94849829b15850b9614d805115610a6e15f829b06a60144013819506e20dbc0c08d6c85370a6c15180e1033e02dc56e8829057e01444158f931eba1f4c0138371166a0d3c1b2836f12162df215fc08900a202dc2828027057e42a451642bf804e28fa14dc0b705360b9414d80b700a2022415f82f70bd62a2215fc089004e02dc56e8835200a014414d84d1225a292c8418a728537014405b8505004e022415f82f705350afe50990a9140d0a6e0138051016e2b7441a900514960de2028c195004e0dc41be805115a6060415f4051832a009c070837b069a014414d943706f90a6e1b8833507b1014618280b700a201641bd834d06a60224282829b15a63a8436686290caa404c45a8a7885370a6c542405180a20c1419b9311016e2b7441a90050112009c8f6837e866f009c50f4051860a0dec07080b715ba20b43ef80890a0a009c028834d075e0b0419a940f23da4c0c26883370e1e2b4c75084c10d9a195466a86e9018616942f08a8107560fe219bd1ed00b228149cf8a3e860b0c141bd808906fa0d4c5619069066e02dc56e837d106a40140448027032a0ddc1bf437b816e2b7441a900510563d744148ed10a0a0dec1be813d27bd0df61828027142d0cde17b8a6c860b038419a8027032a0dc4a1d42e5827a2b74414835301124c344158f5d0a0a0c140aa42bf816e449c07c88f885370a6c5b240e1816e0afc17280e1066e17ac5774337816e2b7441a90050112009c0ca837115d22c7c9d0834d14962fd447288e92431038605b8add057e20ac7c980e115de3e1c57f40e1857e02dc56e82e5106a401441687df10563e4c04484d1004e0bcc57495c7069a292c9de834928d2038436690ef00b10afe05b8add10563d7441480890a0a0cdc09e8155057e0d4c9868305819a1d5215fc2bf004e0654182837d079e2c04551836906e20ce41ecc2a311b90f3e05b80590112141417994e086fb0c1405b833715ba0afc41687df0112134483482ab1246247c58082f315d22c7c1a694bf0d721a9c86b94f3215e02c414981c31c610c1619b8089004e06541b883052b8a2bfa182c0b7066e2b7441687df0112134417983050112009c0ca83712b8a2df219bc0b715ba20b43ef808909a2009c2869175016e2b7404480270a1a20b43ef84d1147e0c162558ad2857f) (ReplayFast.packedGroup 6 0x37a46c883cd0fd9137e120827d03a90e3e00186070b0200ac0c584251996107472580330842381c1c78e5f0cf21cc472c856b0c4237a404380a90f261d943b083cd0f4a10e441383030eb637649328cf5089e030c243944326d6137c14486368c430e3c72f8003084a332c3e78e06871f000c30384251996107472580331c0e0e3c6f4823b03aa09f4aa7438f810e0e3c054460780061094665841d1c9600ac70388ad0c0e397c00184251996107472580331c0e03340548cf5010e18d2303c003084a36bc665841d1c9600cc0158e070e2a1e543ce8f010ece03340548cf5000a021c6f482791bb2072c93540039c0e188472980030733036c66540038c42394c72e83991cb215a470386690006181c6ec81d70b1a03543bb4635850237a2303c6071cb9040e7fe8cf48007397472f85e30c4255641cc86911ca6381c72c86690056000c01f818b02062e4c047805b108a009440187a71bb2075c31a84630f7d1e9e02d8c3f188607dc08f93668c4339741cc8e590ad2381c33480030056158c66586211cbe1e9c6ec81d70b1a10f46f487cf8502553a310ce5d0056000c1cc8563199618847038e5917262114780875b1bb2075c788475b807e01740fb80808c4300ac703875b0c41158e72e8e590ac615a470386690f4e37640eb858d087a37a43e2c23904fe07523d3c05d03ee4a8a2b1ce5d1cb2381c72f85631bb2075c5c988af1089158e01f8e5d1c0e01740fb8081079a1fac3df43998006062c015857b255208142b1825d0f4e164439885f908660e647d995390d46159a3d3c563000600aca8b82050f4e1a3421987a99f660fc435b85de8f4f381c2b18ccb0056000c102803f07e6553c3cdc05b0101158e0158e07253237640e98e5d1c0e00ac001879b0e62394c33592a9031600fc10280ab2a2e225c4c080d50c8e191467a8d6712f6016c451828908ce009474f93031c9256fc2b193fc8e630fcc398479b9c0e000c01592a90472081494c8dd91cba397c32f879b0d1a26040e9c1d31c691e6e01592890fd11dde67a82810ebf37a421ec5e901cf46fc3d440039cba381c0738e530cd636bc2b8843d1bb2072c38e8e5f01aa33d41408de90bd2180c422884908721e6494a80031b0d1c760e585712a7a21144248f010f3249ac0008d86887b397470380e71ca619ac6d78571087a181e143827b19ea37a42f485e59dae1e8221ece5d1c0e039c729866b0d1a040c13c82591319040e72f8e5319ea51dc21e89e281cf39747038daf01ce332c0818dd90bae396433481e32496178c2f48e5f04f637a2081c0311c0e15c40e58d870f2a1e7c21c87572b1a040a2ebd2990055040e066953f0f89039e72e8e071b5e15c40158c3d1882107c725803905fe396433481e31b0e0e9c3cd879f09261ddc3ab88050a7a181c30185b30e2e141c2f285e70dc21c7443b88810d8a1dec40d82cf26da039c08142ff9b5e00e472e8e070ae208b46ec81cb1b0e1e543cf8f0108721d5ca9f8e5f05fe37a494a800524dd0bfe140927319e908b602e81ff0fd100ae0158c8f1c0e06dc03941ef9d520a1479141b7884a1b3a015cc8f1c0e1b3c7038c8f005601ce06e8e52805739740158c8f1c0e107c725856f00e606dc72c866903de54b44209200836f381c72e80531cbe15ec95b9177039207e46ec8055036e37a40ea828919ea2bdc3d041d59c0e454c1c58ab2836f024c2fc822d04fe45848a98ab280e7107c725856f0056323c70382391bd217a40398e590cd23c349004073805608e46f48e07191e014c72f841f1c96323c016856f1c0e034467a82871bb201540ea81b7079a0e8c3fb875f00e506de703802b191e034467a82871bb2164433e857b0bd2175c3708e3503aa01542b781b70f461e9c41187cf0c060a7c17f4053883e392c2b7953f108a212478084391dca50549008dd91cb207e495b82391bd21e84ab18cf48057323c703802b0d9e381c6d781e1084a10ac7298e4b07a63642015ce071cba36bc2b88c8f005607846c3879f0eae54fc72f879508723c0445c8cf500a61e8445a8de8917336bc7038c8f03c200ac6c387951e020a1c6ec8055036d22d613d81b71bb122be7808f10915b1d943cc8714911b06b43589014910f060c72548859bb221460ed8e34907f076471a47318cfa1cc22fdc56d1ca633d472f8661087a17b47498851107e17ec2c590970b6a37641e681fb2a81219e2b6858d241a20ec41e8f010f2e06f40008e7c90a749e40018e7c8fdb475c3ca8f01087254ec79c8dd919ea07fc45147eb83da38d23f4c03b253d1f9e2c685b5100a1ea23eec26f1cbd1d6e1e6856f18b61fd406d8793019a212c729808719ea1d6c6f447d78b02091c77347c59cbe17346f447938066396c1d1475b87e60a0472c8b931cbd1d6606b8c8e8eab032c3a9c26d19e91d0e1e883a28e2b36bc0c18b2f0e291cc62c882051da51cb613a8cf48d83021c04286c08e2b072c72c92991bb11b3e06b8cca8d97034467a46c1a83633d2327c0d91ca518861f78e4a8c2309b46ec45fb83ce38d22f0c7b10f3217846a545eb825e38d468a82d70fd917860f28e348b9b0a0467a4557830a323a2a7d44713a514364d292bd134513865b589e889bf3584517836f18423922259c1831b5d12ae1378dd8894750a44db835513a512168d889ac870b0a741c2443b890a)) (q (ReplayFast.packedGroup 6 0x18606480611e0d0e3e25b84f50e7d090662a80db192d075606880d71941060e72b808080c3018406440319df65052000c031108a212478087990306361c6e9800124d506ee2f180398ae249246a540318ae254fa015c0dd01a233ca001c0030056075433d85f100621f5c1238581191e189c0dd8e590072077425540398006075401887d7191e00e466583d3000600ac0ea8031048e1f5c647867b0b0217c431381bb1cb209bc2c58dd88377164444640398fae323c215909f2022392c72c81f5240237643f7858d1fed00c60158003076236bc0ea802b00060e3c647856b085a37a401c8ccb006209043b287991cfa060c2b68e4b1cb2081c1f88f1c807309bc6ec8daf0832093413a8cf50ae639642c680392a0a06ea2b9c5f10cf615d42c88207254e3984ac792dd08aa195a2b5c1d50056000c20e84251c96332c1348de9048247ac0c1438f8056000c1c78e5301a61cb21c7cdaf03aa10742128e4b199615cc2168de9048247ac92741d58056000c0ea8e590ad6000c0158e5d03aa0e3c72c45e18bd2335a1ebc3d70ad709bc44243d78ad636bc1eb935d191d0f5e1378dd90bc20f5c72945e1883e162e1ea8e4a8ad709bc6ec81d1071f09bc6ec858d04d237a42f48cd70e59080e2b48b4f0f3a1e7c3fa87572402180c725866703df107c72941d59cba00ac001867f0b2207546ec81ef199615ac8658203000600ac1348de9010e00a41c7456b800600ac0ea8dd903de332c72e8daf085a55e46f4442d800609a40154203991e1cc41f8843283df397484f83b1213e36bc1348de90b2219fc13a8cf50a821e546a58183191e392c10383f123a50756015826f000500ae0018e5f03aa00ac3eb8c8f03de39641018dd903ba086c66583d51c960f4e20e864e8437162c64784250856394c725952d0cc215ac96392008407000c0ea802b0fae323c0fa90110eaa332a0f7c00303aa00ac3eb8c8f0b02091c72f909f0406332c0d78ee10d8200a40248e4b1a2a07bc6f485ed07a6376402a8187830e1e8c41f9280830f061c1ca87af0e9a086c0748303109a389a1e9c02b03aa000c12385810406456a0f7c02b03aa000c84f8ccb04ce07bc67a40398ada10942158e531c9600e43a141cf8ae600e40e7805507a6541c93541ef8d0630fc62180cb019e323c7298d67040e0fcc8a3830d025a164c83940afa532323a015cdaf03aa10b472c856d005637a40578dd903a207bc6658235848247ac91141ef884a10ac3038e52815f07542f08c8f1cbe17b411a800303de1094136803b0bf602ba2f0cb4f0f3a1d9c3fa824124021782015cdaf085a39642b681d51cbe000c1338cf5005637640e892750f461e5c0c192230bc3392c2158cca885b36bc11a81d5000610b46f485e10be655c20f7cccb0d8207ba2f9c1d50aea000c3418e5f04da3e0c67a83cd1e721ec43d98ee50ece0904665842b1c9600e42b983a28bc337a472f8a6d040e07f46478dd9264e4a0466587a308561e5c443442d800636bc11a842d04c6081c2c7d57114d910b6001826719ea323c21684df8196332a216c00303aa099c67a84250733034c729423583aa397c001824d046a332c6f486c10bda07beaba824083ab397c72e800303aa39645c98845087207bc1cc8c8f085a376426f8de91e7249e467a8087199609147fe44df840208bc4288a6c885b098c6f48f390ea50e660f78e5f1726212c3b388491dca211478092011c960e640c28dd88733000c0fa82631dc237a41228ccb010e00a405441ef9cbe2e4c42284391e02000c6d781ef1bd23ce467a826d1bb20744a9d424180623c9a0f7cb9310921e646d78b4f191e21147808003005637640e8950b24ea332c67a82331ff9075672e8e5f0006075484f857b0406332c0f78c8f2b3237a404392790f661d9c054802f2b2634520f7c003213e332c01483990406098c1178dd9107e29b20eace5d1cbe000c6d781d5191e07bc665803104820e66abb8de8871f255405442419b5e000c72f8e5d03aa323c0f78ccb0062098c1338cf5010a02a43b287992ae2542a0f7c2071b5e15c42f181ef1bd209046ec858f071e33d4ab88cd6871f15c402d88a30fd20f341f88e531c9654f401c87f307450906136822d19ea394c79c8ed52a7907be103823314da098cab841d59b5e15c472f800303de37a40ea823b84da33d42f08f3883df15c401581d59bb2073c797402b84c6000e703838f1ca607bc72c81d5000600ac1cc8e070cda10ac8088e4b039207dc2b583d11bb216342da883b107a3c043f881bd00020e8a0f7c63503ab36bc70381d51cb2078c1c78e530c42000a0eacdaf1c0e00ac001823b071e394c0ea8de90732381c0f78dd9039619dc729842b1c96060c6c88795079a150467a95a305120e2c8a98bac83df19dc2c885750be206340ff8f1d050e07ba0eac38f1ca6000c7038399187e310c20c842d0be6090418e81d484770e3c7298e071cbe1994001802b09be18d472c823b1bd217b41cc842b2022392c0e481f707a215ac3f38dd884770e3c72f84df0c6a1a3c0018e531c0e199411d898c8c6b0e3c72980030056381c95482530731137e1c78e530006381c6d784df1cb2078c310c0db199610ac303d17f1c95137e6d7838f1ca6381c26f85d781aa33d226fc38f1ca6381c72f80030056175c6ec81cb01b6332c21584df1c96) (q (ReplayFast.packedGroup 6 0xa9c67a8a931c6a1e840f287b11ace323c3cc85ea80af1a5498a402b80560bec63f4031801244aa000c0570002075401881851c0e332c0668102830b37640c28093041506167038e5d030a197c3358e5f1ca60a0467a87c51c0e107c0f78e4a830b381c2ab8103ab3633d2018c1d51c0e000c0138e5d00ae07246f485e90062332c8859255087236bc06b87b7191e0a841028196806307546f48e071bb2397402b81c9006239642c685690cd210f2018c1d5020609646ec8e070002000c0138e5d00ae07241028c8f071615cc0188cf50512397a081c1d51c0e000c0138dd91cba015c0e481bd1cb219a40c285b50206323a0dec1d51bd2381c6ec8e5d00ae06f43358e53083e392c17f881119e90bfe6f481c90ae615046478795040a12ca0dec5e90006009c0e482a10f761edc3dc87a50872208c10c80050a7a06f20eac0010552015a000cdd91cba015c0e480011cb216342a18e070cd2000c0139284830b397470386690006009c0c2402d8006009c9bb40018006009c72e80570a86381c000865f1cbe00b4559826104ba081414081d5191d00b672e85431c0e00043358e530cbe397c02b802d0baa174417f8205191e15cc8d28cf48ae7034470340018a86381c02b8003004e00042b9402d8006009c02b85431c0e00b42b9cccb156609841028758805b150c7038dd91cba015c0e480010cb2197c3358e5f1ca6164420f8e4b0ade0bfc1028c8f1d96015401683cd0ae50bfe20f8e4b1c0e000c0138ab304b20a0467a81ef81a20bfc64740019bb200041028c8f00aa381c001802703923be415040019cba3764703855719ea000c01381c91b5e2acc12c82811cbe000438e81ee8aaf0724001802705421eec3dc87a5104614f493845438006009c9bb805680d71314035423987523b3a049c093047246b220cc73f2992402217dc58b1c01074e38191fe80af015c72e8dd91c0e074c72c81d705f6106401f8a6d0a86332c12e80cd19ea0a043cd8e5f079a1efa2a1ce5905f6158c20cce0703ae39743348003004e36bc536826110ce0a841e687bb11461e949328cf485f7381c0eb8003004e163464782fb0d9e075c022854285f7323c72e8e070cd2106403941d380ae376417d8e071cba155c64781d300b219ac32f8e530e62397a0e9c557191e381c0e98a6d1b5e09842d98e53083e0bfc72545b38bae0f341f88d911c95155e17d80031c0e39742ab80dd1ca6009c0e980311cbe06cc1f68e4b005a15bc1e680550ae70e8c93687ee8aaf397470381d314da36bc12c8d4b0f2a3c04a0a8e5f05021b2a018c65f00610bee7038e5d0cb20bec37085731cb21a242c6856903ae3f142d98cf510763c0421c85570c860a042b18de92b1a332a2b9ce070006009c2e781d314da15cc64787430cfa394c39c825d01aa173239cce531c0e175e45185d68ae7074c39c42fb8cb2381c17d8e590d12075c2b986430ac6332c53687cf04b9190e70381d70006009c5368259050233d42dacefb24c915ce32c82fb1cb21a442c68e0703ae106464786cf0cb201147038e5903ae39742b4858d01a233d489d82390ebd150eac990c91a2a38d471393690a86502220ccc8f1cba15a46d78b4f14da1e7c13088050b6a107ca9642fb9c0e000c01385730e72323c3a1867d1ca6035467a85912a72392c3a6841914da000c32183930716566c17d825c8c870fac33e8e53188630fc0138a9108ce359c54685810c861a54919474d94da36bc1308d91079a228a3a1ce0714da196400180270d1a397c1f98f1319ea1e6c451803f04c11ce632c80311cbe19f4039457383a6381a1eac03f266d061677d818485f7023c02d88a302da565c06440a58dda3e3c0c140578ae60bec1ea8ccb1bb2397414b805714da08bc0528de90bd20a946478003004e2a4c548887308e220d472987730e72038c6068e58814b0a9400182b7045e02940658de919ea461413a8e5e80af376417d83d5199639746d78a6d04be542c3ca8f0104ce1d0c02b8cf48e8709a49358e5e8ae70bec1538a6c85f70f546ec85732ae23974665883f191e1b8400180271c6a1cb40ed822f1cb237a4a8b8087059e4a543d887cd05f515ce3a183d51996376472e883f191e55c43a6857b061a15cc2ef95991ca6397c1f88de90cba1d2c7254743aae2376441f8c8f0e861d364288e588e870a9c9544739807e1cc41f9848701021e6c99a472d8b0a3b9a38ac4e91e111a0e36b91b7222519ee27490e88cf313ac892458f824205da1eac3d50466163a327ca93004e2602313cbcd004e27c21eac3d51cba37a431382a50b1f4ad42c746279bb2000c0518297056e09146d79571004e2a4c548850508e2567c6fd8541006a1e546c345f7a22a09cc82343d78bee166439c865687ab189c6ec82451dc2392c84f8e591cba46b41eb83d50d0e323c24095408c6b105c79646278c420acc2c74621854e000c0138ab2836715ec78141b18b0e01340d882b10365181e30386211c6607346d646218c0e076c0e88d9c8c0f375c6c181e71b8d180e3828577257510b62bd842c8bf709fc31b45f38b1a16ca2c5c0d319c9160609684c6885b1954061818f04fe4382120c42d048115ce2bd87c08ad7149c5b944aba14a05da216c0dd01ae331a20cc5910af617721e9c599098d00ae0158c8d01aa317a18fc697063e08321d8c2bd1309) (ReplayFast.packedGroup 6 0x3d6c0de80271776143c2948e9f288607e40138bd90da243d415b41f9804e0e645278a5314ae0afc02886f3287e17320ded36b037a26920f7c141136d06f6370850f1eb6510c9b58e9f03f606f438b81ef244201644ae855d068618941fb81f90b5639dc0fe829f1c2d07f61188243049237bc6db937b19a107e64dc9397132d07d6a4792292ac907be0de871703f6143c29a845d21da3d6ca21936b1d3e137c0f794ef15f607d425184e105e60de40fc87e083df3d6c0de86e103de2bec4c641bd83f61b84287853508ba43b47ad8ec128863a7c0de820300b226cc14f821b047615040ee41bd89be06f42a182f31ffe1f843f28fab03fa428c9bf89dc83fb3eac40389db13ce431450141bd93fa27ec0de899c83f7158c28781fb1eb617ac02c802d0dc2510c0fe45eda2021da42ab45eb866a26222f2c50f288625720fdc1fb0ac70d0474141fb8a1e14d422e90ed1eb6510c9b58e9f09be158c19a84a30bca27144f481fb13f9179636885e527ea13822f2c9bf21ea278a2b1c4df131e0d4c4c6829f2b0a158a26fc96b053e137a2eec9ff004e2f6a2ebcbd7004e27ea2e6ca55004e25ba2daca4b185916ce98480508a9f153c4e643df97162ecc5df83df0dfa050405c862f1c8a12c40b1458b8ee203922b9c6fd061103de08380f683df009c0f783411319158e9fa89e689c30a7c270455788d23d92270c02709c226ea0fac02703ea26822a1c02713324fd44d04541825e148424594f9257e155436d851da5ce160226fc97112ca18544b144b380aa2d0223cc42f04aa10c21fec02713450fb6528802712cd0e66526802712c50e36269903286ff04f452042ff8dfa50f217dc5ad14e9049e9028126856f2acc19a8b868437016402a8027053e080c1bf87e10fc61f947c987df04761c6c37285a50b56196c1428479045a086a142c027134d0906013899084770dfc3f287df0fc63e4c40a80270a0e13349b6915d274a125438d86e50dee1bd436980370ade226c2d58546845b11fc1fe421b92ce55944ef41fd845a009c4d1802703fa1f8c3f28f930fbe1d449e3821b135611bc2d58111226108b601389c112da0a7c0a0834f25e24f54058863313c9086e4d388331355080e013942083fb009c9f1895c83f705049ea41f988d2523a0fac0270a3a264a0f7c02713fa27e44ce9393137d07ae23490aa83c34c245c441dd804e26aa0eac02712b9073e2838aca837b0d4c81c41b7804e26d20d7c027131106b606a80db189d01ce06c8c9c80ab009c4d8402d804e26ca014c02712e500060018073005a0adc0148e5f00e600040f082671bd2323c1268247199636bc9938610805300a4039402d80e600b4001c055000609b40f04187879a177202ac1bd00073764647800100e6000c72c81dd0052397c0ea8cf504ce37a402a821b199501560ee86c1230900a613a81e0800701cc0db8c8f1bb20154000857503c2099c6f482751cbe17b40018e53035a332c3608029264e36bc12381af1dc2012472581871a2906b60009011049a44ec6d78047039e392a001c00104ce37a40018027084a332c9938daf048e06b41678e3503b24a048bd82f883c3323c67a81d58732000421284de836f0aa4039cc8f1c0e01cc6478e07036e00020cbc57d0ce106165ea802713f105ce32a80c3031e17ea081d3131f7102be08180af02e5049609295328207040c650417399ca033c70041039976035466340af81b60334679408b8ba2173c0404053848231fc65d80d91c010006000805304f63974000805304c6381c72f865f00b2098c703868904f24a6408140539cba000402980af0116381c33586690cbe394c72c8e5f0e620a1c081c6cb191d022e05780531bd2397400087dd0cb217a432d865d1cb2394c2cb826d213e432c67a8ccb079a0fb40458e4b04323b6c62d40af80a6000c0138e5d000202bc70382590cbe065c55940af800202bc72e81fd1cb2014c32d87dc815f02bc0b980010fba02bc6f48e5d1b5e040c00040af9bd239746d780530006009c0008ab304be1f7432d865d1cb2394c116823b191d014e0008053015e06140fa81f70379061605781c900a639746f485e90006009c0008daf0ae2061470381d5032f065c72f41d585421eec3db87990872214a0cbc285071506160e481fb0072323a057c059032e381c05780531bd200040c2825d03aa0a1c67a80d501a2394c647867d0ac5075612e86890d1a08b40dec38b191e0a0c2b98cf4830b39742f48ee11c9615bc0c282870bca33d20c2cee11c96397434492b70309065e72e8de900a602bc0b982a51c6a3b8472581971cb207c43968c8e832f427c0c2c74b199502be0008daf030a381c12c8a6d03c2078c05741859bd236bc02980010fba3974000810302e70a9453641039c6a0794135826d191e0e3467a812f1e7234543d882d71829014e0008053020607d40fc81f7191e15cc67a82870006009c3448b3e8207014c72e8de90bd2000c01380011b5e2acc12f825903fa07ec72c8203191d014e00180270002040c0b98e0715660974029828719ea034406a8c8f1ca61cc42b14053820605cc00180271566097471a8003004e381c0008053152607b40f580af815e3962029ce5f1c0e397400086890d1a08b40298c8e82e718840b980028207000c0138de91b5e2acc12c8003004e3974559800104da)))) (q (q (ReplayFast.packedGroup 6 0x194416e813500da262c4c68e81053e11c48c54163805a007401381631365066e2808bb6802f0bac00b4163866a009c4d180838d6e009c7c289aa80c3066c097840a805b0074013802d1361007604181f505be0cec19790eb1fc6446436b852523020d8c45080c321c21d040b9801d09ea01842f7838702c5020e15b808329c600bc36b8faf05d6005c66e800f801e004456d40178dae3ebca718121259204d456d8017001e0202041c1fd261223b45a182b707320d1c041802f03020af435b86d706861a9435a82eb05be0ba466a8d211a460784118824b04d609b46808d2b1a7635ac16a8d52868700bc0c082bd05d60ba409c8d2f1abe4a640e68d36860313245d541e1869a1d1c378838109922cea041c1fd01060784984892483c30c0404181e10d6a0d1c36b86a516090c06041834283c300b40f0408387320c0c15b86b5039200b401782cf068e067c151923b03025204ac093ed11da0c04175813311de020a180c6a519a9020e2618123004a020c10f880f090e35bc6ad8d3d24f21eb4180439987320de21efc191031e1944492419b8baa16fc0e482cf026a04cc895820525320f2c2c08c23186a066c60c43b9831e46ac4354399805e2cf415b83b912960db409086d70d6e0e6418183470a4a1404740882b106a3d743b98f85152e27445eb813f08e20a740a980f9026a01b407180b102ee13ac27b84fb09fa131c3a3859b00be4b9c23c43b992960db409086d70d6e0e642448303068e1494017819f05461ad448483b917a2272c5dc85070df204fc28d923b090e0ed468680a307be17fc38f887711021dec3c283ff1ee211e407c84e509d244ac263942f0e8d0f7e243949e87734b2409086d70d6e0e6428084c912120c0c1a382a312960db4292802f1d0220ac7ae93eb1276274409f815502a6028c07c813528ca44aca5a84871a9a10cc2488fe90c263c141619556873300bc5e1817d13910e5e19d832f15610e062818ae086f34c245924343866a2c9215bc02d1681080e3d58870805b1b84101802d0dc2080c15b4309842225ca101c203060e140c01393b910563e4c4c483350c7a268a183c0270369080e0fa8ab3066a080c5648b24856f07d45a1423b93961bac4b4421b804e07f2101c1f503fb00bc59e41f586762b0419d81f5157d07ee6af83811b7607b46ba41f981f204447b490d483eb0cec197810515922ac20ded03f031213a496b41b5805e26b20c4c64506c6290c3228363228618da0b1ce211191057e7f98f54820b0cec0178aba81d3016459b85ab168103862a491e8817345644b940a781fe2bc2044c47b18b100be0de802726d643b459c808903f200bc0de802721da143c29a845d1eb63b049b58e9f03ea1b5c070813d22022acc43b81b51d3a1bc4381834922320ba40fd813d0dae3a741a482cf0e1a1c2c27a91010efa030c29080a7002e15641e58f210b020a8c4a640a7a1d6169437884f5017204f429087211fc20d348ee880902be045c3ea878f02c60c1c1848189101a18b485c84d5072e10040aa81530432029c07487b10eea001c082806f09963a5a0fdc02715c62e2a0dac1bd004e3a7c9b58b36811300bc0de8027011243b4061850f0a6a11747ad944326d63a7c5ea8a53126e2ebc5dd81b50dae4404385870d06921fe488c86b70b4a443c5e2847d152507e60178e8703eb4dac04483d9037906d60138bd514a62ebc5dd86d708b500be0de802721da4dac59c8e9f26d6143ca218f5b21da14d422e81bd03ea00bc013852901c22acc0da834100a106d605c813d004e30b40af878f101a07f45ac862f168903869b5850f288603840de402f804e2f64529893512722ebc5dd8b87087604f41dc80b90dfa448ca4788090f1a1e3c3b4877d0faa20342b9830716b242e410986290c621354200815302aa086401780e90f62001c037811b0e9e038c0da829706de0a320fac1bd26d614a401385b2837b4dac4d290ed135207d40de85e5011243b4061850f0a6a11747ad8e9f03f20a7c0fd86d70bda01b410191150d5a446478193dd0bee498a101c50f0a6a11740de85e503f20a7c9b5808903ea07ec36b85ed00da0d141758135022e2d8c4d141fba61627020fcc5e5017207d40de808921da030c287853508ba3d6c9b58e9f030a229c4eb89bf0dae05048808e9d0ed21c2c38694d12232443c4c041f5837a022487681f51d0e27920fac1bd0bca0224287853508ba3d6c02c81f50fc20a7c4d88fd314fd06f69b589a50bca43b47ad805913524fd44da40898436022410181bd03f2009c876936b04760d0c59c8e9f26d63d6c8768027027a1c0c37080c3079e3a7436d8af111da47dc53d86b903f508ee0138afb1565086e10181bd004e4daca1f4203837a07e4044850f0a6a1174876936b1d3e4e041018349068a009c59c81f510ca04f41e784d30b563a7436686e284074e040fc8089037a009c28790ed26d63a7c55983351672009c29a845d079e134c2d58b430a162c9437c8f870f1221dc366910083f718943818cd51e66252420c41f9a6d6143ca2180e1037902260de852900a207ec0de85291d3e143c9b594431eb643b40fc8027287e009c55983350406086c5e08b950111086e01393710a1604f40fe84d30b560df45c687891f0e12c48d7887684070f7c5ef41fd976a0df45d941fb837a14a402890ed26d6) (ReplayFast.packedGroup 6 0x51c29d8367280e0cbc16a80c3021a04d403e8bad090e31241bc810280df009c09d8b25003b141403780fd003a213c17d882a81d3116c240851307520e7421893cb24b2202a00ec0fb004e04ec28280fd109e20ac7ae8ab3106a1dcc41687df102a20a408e81fd09a201bc074813f024251140be84890536028c0a880f914420a9c9838fab09a20f3428c8b45003a2ce437e84670ef61cbc314843f09063a8c878429ba0b60e7c24a411d85f203f609d802711da03f403780e908b603f403780e902760484293811d091617b430c84810a260ea41ce86a315a9047637d85dc81fb04ec319813b004e03f43588b4081fb04ec013862080df01bc013813b0a0a03f4427882b1eba2acc074813f02420f3c5648fd502aa0a6c07c80a30a2a186c24f9467073e2ce4a318e8a81fb04ec0138b41027601bc1e784cf0d5e009c295406f80de03ee09d863280df04ec01388ed00de04ec35e86b705f2009c5d893630bb901be09d802703fa03a4037944501fa03a4a538027027603a40618adb168101be09d8027060205f40748ab30c3a0bac1ec94a70276009c1e79307168a009c09d85050a5e2acc07482a708da20b43a888291f5612240fe8659027e056428c86fd0ef61cbc59c843f20ae207c53a819f04c2028c4348d4301be03ec150806f023a1ef2175c6b105d5054e2368ba881d3016431684d1027e14140a980e908e214b44158f5d0a0a1f42074c0e90c5a1b8409d802714f6159457842fb9eba50b47a341538c5a134409d8505004e5204296882b1eba054c07c8abc82a718b4370815314f60bec2d5850509a2009c09d94810a5a20b43a887df2261054e316850501d204ec01384d12902054a17dc02702762cda0a9c52d1056205482c8af081d3016409f83a10d7a054c09080e928ca18b409d802705f6009c09d862d024203a4a32884f105e217441a87731056205409a806d0dc20e8435e8a7b0e2e0f34238947514ea3ddc14e85e301c90e8631682f98276009c07ecac9168503a607480f90c5a14142688027027652043a440e980b218b4370863f0d7a29ec24480e90e0618c40e4850509a2009c09d94810a5a20b43ef882b102a20a4167813f0606149c28c91db28ea03f4559819f05de1564a39814305f21dec1ff92de85f3009c37f870105f2169c2d585a9125e151a17cc3950dca1b8c36988eb166e0be41d088368c7f141431684d1004e04eca40852d10563e4c09d80271f0e2d0a318c62d004e04ec0fe86e10c6103a609d862d0dc214142688027290214b441687df260e03a437146318bbe396454593f7175d18b609d80270c5a2d022f1c6750bc6517a316c13b0c5a18c43578633804e2bc42b2817c8c630c0c09d8529004e0d140008d67025e38d4a86936915e118b6358862c82a703e40a9462f8a4e4c141978d4d02ee13dc423462d8276009c35b862182fa1324295d3eb1685054e28281531f1a05f2175c13b004e0bac5a1446b8a5611ac2d78d988c33009c4774615804647f2308c2a5156117ee91f8d54827733b409d41ab86c2049a09dc3611ede03e40d5813b00b214147af88728bef09b4a1245ef8cb6383a2f6c6d9209d17ae236846716fe3f1c5c045e598d2353c06b8cb08b9b122c90845b3909e15ce8af882a8acb03fc56241eb80b207ac59c447b8df242ec3e58888873b0e7423d4563805e396222dc7c708b50fde1fb8fa481e313c4078455d896e1bba2acc1fd25f5150e0178e3483130ab40c4454183fa014228dc1fd1131085e0fe821689cb07f441044e1804e4af21f6d0d507d9137e35e8d9a85df07f4177434b83fa0d2a1a2c1fd06890e6e2b2839a89b307f4901419983fa066226bc1fd262513560fe8c428947148c55c4497896e2c6223ec2cf210d11ee6ac88a488b7356430c443b83fa125a20cc02f26350fde3e3863e873312443bf4397807a39aa16fc2df1a5903c624880f0872312f494843798db241ca007c00f232d0d46007948a869f07f49724347801e4432165c2cb17210d0e1678cfe8683075c7e2433d805e381a19dcdc11c3d0cd60139430865f031c061911c85ab1c4c8b241fd83fa003c1a081ae84370484a328107021a44745f141fd801e0cf4a1f41f586a60b52082d0931665003e0828027001e26ca082c00f1686003c0fe4083854e1bbc30b81f4802f005c59e400f805e003c4d6800f020a086a016c971004e295a007c00f066a06bc016400f801e0ff4016401d966e519453a400f8106003c0db801c83eb367ca6586888107020c00e8351004e07d2041c08300390bae35b830127d50ba646592972ab507ee1c8834d03f5075685e81d485bb13ac81642d58fc221d47688fab09b2135c96642b7971614eca0380b1179253d45df41fd86762b020facffb136107862818bb6805b00741cb8379003b00740fa802d03c20cec35b81fd131100b6007802c83fb4f2486a41f5803a1adc7c28b3a83c30cec4c49093142d075651d9093136100b619d8ac2803b00741cb802c82c7501c5de402d86f2007637c801d0676403455f401d95922d02007c00f060e007200bc0271359003e01686d7003a0dc4017801702c6538c0078faf05d633720b1c01d035e0074013801713660cd401389a303aa01641a786f91fb63b447c884a527d5005e01686d7003a009c1b881210d6e005c0b1834706d63f7c86180b10502)) (q (ReplayFast.packedGroup 6 0x3b44a59922f22c610041ab811b02321f6a14dc29d08d507ae28290d50992026c297816310523eac4038ed1027a07f49658059069a3ed40f594170716524455b41eb8136058c86a84c90a0a14bc41584890a3204f4379875d07fe20a4768880700b23ed42388fab25960d3441a8773105a1d448b0941714da2ad40af8ab6834b08749988291017e03149288025038e556425384250f91043610e82a50219058e04d813b86b6505c09d415f80e243ca0a9c29d231d04768498b7c8137026c57f809b023a2bba04dc1531666054c04d9093158245b45be415580da16ac0af4153823a18440fe931f023a2cd4a4190d4823b53dc86a409b8136435426485050a5e00744158f93023904ee00e8a16823b3e1c516410d99d24ce40aa41039f4603f600e8a2481f7069403d940a81d3031407e40a783fa3c3a04dc01d147902360c8818b087501beac983d502710186516801d80de501c04685270a0a040c23385311052201c09d806f0a52026c9fd80b101f6029c00e802707be0184074810c81f701bc046809b01f60d240a3848b0a4e0ffc28984fe821b437459b409b80de051c04680a700c2047409d8527004e24f45ee809b1782213c384864910520ffc403816301d22ed2081c02702762ce2046c0a702062b5c04641038136252c037809b03d604ec01381530a524fec058870f06d62cec42788350ee620b43ef882b102a20a440384d1013604ec013885f20b251d408680f916220e7c233908d274a1b8c2d2932514e2481c0818b0683d7054c030813b004e2f1c7d18b0e82a701bc04d813b004e562a04dc11d0276009c49e809a820726bc26d82f8814f04ec03780272b9e023403785290276018487186db1f2a03ec05393fb06d6051c140946b1cfe53e2053c0610276009c53d80a717aa03ec7598b0c814f03ec0308a7b08e204ec01380a71fd903ee013813b011a562c037408d8276009c08e8b4480c3047409d802700c20234483893d01361ac43578b13179603fc0a992151769023603081470242007409d8527004e03ec0468e470dae0f7c7ef8ec50b36292207dc061027614a4013808d27f603ec081808d0dae255c046817d00c20dac0a38027027614a49fd80b108e221cc559821d28d620a440380fb0dae3f7c31481210a4e043422383b72926131a086c02703d503ee36b82a0811b04ec08e8027127a03ec14d8061823a007409d8027124a249c5c6806117061abc046801d0276009c5c3811d171a01845c186b706922e2c1a288731056527449289270a4e1b5c0908ec51ab2086c24585eb0a52043210dc5cd078e423a086c4871ca5018600e813b023a009c5c68927124a018456d8fa31605018600e813b004e04745c68b8708e221cc7d1883516061dcc03086d7124e2494090836d04362a1c14e810d026a51e4164410d82420434083862e80c314a4013813b003a2e1c439882d0ea220ac40a8fa316062acc23884c9023a2e3436b850512ae2dfc5c386d7124e249437081210a4e2e04243836d064a0aac543819f054610eca398f0500c21f0a155c07112850a860fe82e682a70aac29d411d80de0a6c08e82a102a61cac09d80270136062c0c68f470222154430485cf025e01fc69088c0823b054c150811d0a2a013c03788930e12048452381091e8d047608e806e85430adc395813b004e026c4998e811056205415042b7853601ba155d4d50b9e09d491342a189921cac09d8505004e026c49d819103161bcc56f843b11a9054e037940702a50a6e09d80272b9d054e09d802702a60a6cae7806e85371414298882900de1cac09d802701360634498853b06ce02c4a07844929fe0d2c1bd893682c7522429d40fd878e43da061c0711e35026e09d8027168a04ec07e8527004e058c14d81470a76501c05880c316462d1c2ee8bbf109e20a4403809b05423d1c5d942a1891643741ff851329f21c4427f429b827603f41504163827603f401382eb168604ec013816305362cea0b1c2ab0a7602c409d8027178e058c26491a308ce53d45878bd503fa120472942aba80e030c00e813b0242141401383010a5e20ac41688150ea205f417d82b70bba2ecc5df8bd720b2415c5888a9726060aac1a882da85f704ec013830102fa1bcc17cc5050ae614ba175c13b054300740138b8b17124dc480640e9aa6a03a214dc6f30b6503f607e80fb003a04ec09085270a0a009c14d8b8d127e2f7c58981471f462f2c81085130d662f0424b84671d8a14c41db8829105614ec4038f9301623b74221429b81fa03ec09d8505004e0e6c037853b280e02c414d8b2305d60a845df42eb873601bc29d829b1646501c09d8f470a0a009c0a98c928543119c66f86291e8e04eca03802709160d9c0a3839b0242149c28986b31566125c782864a853705f409d80271f462bc20f5cfa3161103f607d86b703fa04ec0908505004e01bc981853b0736501c16d80b1021a04d4036807d007e00ec18081530a5e20d43b980e3052e4ca4abf40fb8276141401380fb01fa14eca0380b1018604745ec8bdf16262f044398fa3105220ac5e588071f262c8c7a38bb51dba26ba08ed40702761414013811d17ae2a945dd411d8a7602c4a03813b004e21cc0f5882882072f147d18b0c81fb04ec013801d0a0a2e345c58b870de621cc3fe882a81f704ec29480270242149c0fe806f2606) (q (ReplayFast.packedGroup 6 0x437c342849f0856095a07ec0fd233a018207ec08d00c203f408884d70d561afc66a932c81fb023407d86b70a0a016455f84d1277220a4415882d1f563e4c3ef9169158503ee0d28060814f503cab4406181fa2ccc03080fb069240fc07e808d014e213c415882d213a01643ef875101f211c47a383af164d029e05380fb159a018607e8b3301fa018459a80ff827a1414379947d029e0e0443b8881094a3b447eb94a302b503f607d80fd18da041207ec08d020603fc030850501fa3d1c07c8fd51eba20ac439805881fb2de4427882d00b22d4496c87df0ea216ac07e9404820b040c07f806121260bf4600410381fe018407d8acd023903fe07f808d0df6041207fc06101f60234848813d003a1bec9f594fd094a133c3c5882b22aa056c439834d016252a45f590b314c10186030801d147a0234289801d0a0a1bec9f584d1099e297445988b129fa20ac439853114b611742338d9f14b21a8c30593db1fe103ee04680ff0d6e4b4c08b810301f6040c08b808d01fe1adc8498ac1056606f45be4103822e02340888513093e0e7c7a386ab0d7e007407f86b703fa29ac52f884f08da20b48978ac10b4a16c4159861d1422067c08191c8822f023408884d71e8e144c355849f003a03fc35b86bf020a045c427882d0ea21f7c1cf81fd0a522ac4159861d29e62c9c2369023225e0af42d2819f2baa472208bc08d0d6e04447a38b31020b4fac564844a8207096420f95290d1503fe07f808d0d6e144c0888f47093e0e7c5bc884f105a016496c8d7716a103fe04686b702223d1c07f8b3100b2213c416808d0222144c7a3849f073e11c46bb8b2681ff4fac7c38be911023f5c43940fd81f244c207dc10503122e9a053cb3116f2023437d844b27d5026e04686b71599023604680a71f4e435426485050a5e03fc04692dd01fa20ac40a88290136416458092cf15dd026e86a84c90a0a023496e80fd0136007457e80fb020503fe07e80fe820715945d240fda1aa132404680a7013607f407e82ad25ba467408b834d0206498409d891f07ee2d7a09dc4c90a0a14bc4148fab003a075447283f71651040e00e8a3f0a0a14bc41687df10523eac3688735020618a430d91050d11045e0fe9030820700740ea8a1881fb43542648505014e026c046801d25ba46745bd80fb8a5e20a451d92cf1661029e86a84c90a0a14bc415881501f6416404680a7013603f4551835b22dd03f607e90d509921414297882b102a03ec82c808d25ba029c0b140ff8206435207ec0fb014e435426485050a5e20ac40a905901f903ee86a8fa301362bf4053c05901fe04ec0aa90d509921414046811708e214bc417885d105a1f7c41488071da255b456188c71f6a1b4455b80a714da3ddcab0862928a22ad2053c70906b6029c0fe8f1701f603a4a50415586b6026ca0b8abe822f0d6c08b413b827603fa08bc625054a4b0207dc2a901f503fe86a84c90a0a14bc4158f5d01fe3d2402c808d25ba045c59a811701f203fc86a84c90a0a14bc41488071da2026c7da8b2916622ac40aa8a73033e1564ab0811f10b1055623884c90a0a14bc417885d105a1d443ef8f7702aa18a4a288b26822f045c02c415588da408a08bd0d50a0a03fc849813d011a4b740f582a50542248c23880f9099214bc417885d106a1dcc41687510fbe20a476881fd0c4a045c542819f0d52156412c811f044251944ac815516a5045e07c829d1eee408c3148b5328a22d7c8b18557022e518a150c08d25ba026c5bd41eb811a4b7456140ff803a28b407f90d50992141429788291f5607f404d808d003a4b74152838b069a075451f40ff811a4b7404d90d5003a28b426485050a5e20a47d5801d02e2288a04dc0ff011a3e9c86a8fa30135043600a915681ff43547d1808d01fe0d6c3589417154503fe86a809b2366435404d80ff099200749218fed08e2291204dc10d0136023496e816395de424c580410d81fa026e358808da1aa3e8c0468aff021a026c8c990d50a0a02340b1813d099214bc4148fab1da22a8c0f5834d25962c020f5c331265504360468aff0a0a026c046835b02c6043438781eb15560cc410e919f0646052497b913721fe195458b41eb9eea1c3c86a84c90a0a14bc1ad882d0fbe07ac32a91370d9a1b6c1508331043a2e7a150caad2a56514c55341eb8e1e0d6c5518331043a2e7c36d90ff15e904360b1809b011a2c0486a813d09921414297882b1eba3e4c55183310219023604d835b011a505c560408d811a467404d408d813602340f5805921aa04f426485050a5e20ac7ae8445105a1f7c414802708e20d7c3958303055642c41ca82c911860adc1509453156d0b261af9416856f42c41ca84710e560c0c4618ab5054254ac55b86cd268d0aae36e81fd06be503c7ba872b060624344898abf12220a84152919b16b6195457241eb811a026c00e835f282e285a0d2c35b282d023602c809b02c607ac28290d5099214bc4158815011a04f47ae84451052009c23881a506062b0c490891d12460874aa182a505420b045af829ba8a2194c326829a834b026c0b181eb0a0a4354264852f10562054046930303490a6e0fe8e98834b11c41ad90d5027a1324282852f10563d7422288290606009c5618921123a248c5a9821d2a860a9416084e505422d7c0d286290ca60a6c93487828543) (ReplayFast.packedGroup 6 0xe08180070d62000a081c003000e0cfc0d281192362040a08cc023002218540bc41038006145c0038003067e0a941c586a102b20d840d286ad0d5e4b74081816302321b646e086ef0b2a18948ff868509ea13bc08d827d0b02048c08f94130111040e0038003067e1a840ac86af034a5434356810329d604a408c86d90dde046c8ff417988fa23420b1c8df11b6236446992871155046e27a84ef23ba20c208cc831243902ce2829560800f056400191b102f2058c51b817f02c605640bc800323620cfc28f813d25ba2db447f88fd16e2240436881a52aa22cb487a81bd217a40dc96788550dfa2d5c35e88890952046408d877d10ae02c405990d5088a001c284875d07ee01645ab8ea908062d2c2f3862b08de19ba0bfc163090a000a0b1c15902f2000c19f92dd054a06941c5834d02fe14140b18a3b147e3eb45164163834a000c0bf808d0d7a0cfc35382c70a0a0a941c5834d25ba04f40b1882b1eba06247bc86f123fd06265808b35285a040a0b1c34d299a1a9c28294db0a6211740c4861b02c61a3435c94f28313213c4398be92b2e2fc20bfc15902f225740d2800325ba268c19f82a5136213440bf90d50d4e062430d81630d7253cc34485a5272a26d20bfc501283d056695c80028113406404480d101ae329a0a7cdd118f607946c640839b6a38f40e68dda8007000c1578159029e07e404181a50541056600182af02b205fc0f54159834a06ac04181588357000c15781fb010606aa0fdc331263907e604189b283572dbc03089b282b30aac4d941558aaa1b220a7c17f25b5020e041802f00060abc0bf8392822f199c7014103a6d238d207dd14f0ddd022e03a93228107020c07d81a500c2000c0818b2c810703ec0d2806101062b3402840838106022c22f800282071e4407c86f9027e067c17782b91f0e343443b80a30fa60c2c10b408b81f6040c030808b16da554459682b716e1022e04580fb020601845b6808301f6040c030811703f22cb208bc0830206000c0cf8c1703fa0abc26b82ef0ab21a64a398023023e519408b86bf26c21f0c0e18567044249a412c41178106000c0cf810301f601841a78e4101463434596410386b6045c041c0fb010606941554083869240fc07d80830206053c5b6850b02aa01645a58b2d08de18f43c8888110fa03e440087df075d055637d8b2c829f435457c92f316d9040e198835f281e0d2400182af043a467c36e8b9f029215342b081550342040c03a812303823b2c0a792aa82ab158412b9413014f01d48b840838692149400182af00c20234198923501060d7c245821d23ea467c90d8b9f10fe052496b854d0db6043c09480a72956131c0a784512abd053ea07852509d6052496b80a726a61b6c8048225173d045e922800281f703ec676811681f703ec00182af022e0d840bc82fa822f03ec0d289ad022e257207dc00306c603ec0d289ad057a2b244d14103a81e068c0d0836481f74914a544003835605fc081800301f629f2081c00312e5022e8b68c6c81070cc4a2a40038356000c1c1833103fa020ca5482ab1c4606ac001802f06620e0c0fe808329520aac0aa408380060cc40fe802f0356022c04182ab02f225a44b7896d1592257a041c00303fa0d2481f81ab00060e1c19881fd005e05e4041408b8356000c1c1833103fa022c155815903fa00bc175814f05ce280c16d899e811706ac001802f03fa0cc41c38c6d02b2020e041806106b237fc1598b6c810707ec4d94003800605fc0d54003800605e40d540638db25262001c063051606ac08181a511520144152829b02c6367c17481a9034e22a402882a5120624b4041863b0442000c944808a853728dc9a7838500b1040e1528061011a0d6c35b810285170a2c1b0924c8517018c07d8b6d00c603ec45481a5075628da0afc1cd18e5018e0d5817f035605e44ae88a902aa0d6c99581ab02f22574454806302ab26b408bc9b505f2140c4d94063936622a40d58179054a045c4d6835b043a0c8c8a28f17054a22a44da86f302aa018c35b82c1113e016486a847109923a04414882d106a3b444038fab0ea21dcc7da89a902be0a6c4d3415585160a34314873700b20d644d48471089e533c6df8df9105e076c8254063843a0c8c952810302aa254c031411787160d6c17589a3022e2572164cdb71c7e079464c41fb935a26c44ae8059277220bc42e882d0ea21f7c4148ed109a20a7423885ad0ce6268c31481410dc6408c25889a722c651444d441ab854a06ac0f5c02f072506ae0fd82c9066207aca698f6f0dbe00f444a889703550b260fd82a5071253041b082c882a711bc0a941fb854a07ea17dcf6f0dbe4734902803d018e157c19742f9a2f2268a175c9f313fe27044b6928d1401053e0a789bc85cf2b244fb899b05b70d5417a8e36829f264c17a814e85932a8403083b0857b26c40308b6c856f142c23d4117935a045c41492cf13690ace17a8af8855b130c09b42ab80c20142150c06116dd07ae0308a7c83ab165c07a41cb803a01420ded09300a106264da8bf900b1058e0c5818f0c3a09620a7c9c1138621e44e2413b8e66466207ac14f027654c407a4155a9260a44145859d2546019c00a8eae829f04ec63981cb18f504ee64295311b2d047620e95b0822f4ee44d94105953e00744c14103843a486c1918d350d32))))) (q (q (q (ReplayFast.packedGroup 6 0x13a10fc21f009d089e113804e815702ac027419f833e013a1d5c60d009d0ac6158804e854f0a9c02743a18c3a013a130c261009d096e12d804e873b188c02741a38346013a0d4c1a9009d095e12b804e8447088c027439b8c4a013a1cac121121204cc0458107065e0e4eab7802483d707f4163409181223fd20a0c14103d5046e2fc82588023004408d41038022040a003c011000d0e46008932e8437004410d438b8022504a05ec01101790e2600883b8864b004419241278022049a0cbc011032d0e1e0088602870b00442b54383802212aa1c0c0110ce10dee008892c86ef00441bb40b5802202d21b5c01110850d96008869c86c700443fd436180222c8a1afc0111a990d6e0088a4686b3004430b4357802249a21aac011092d0d4e0088b4886a30044251434b8022513219fc0111a610ce60088fea866700441c8433180224bb2193c0110c6d0c5e00885c886270044870430b802243e2180c0111ecd0bfe0088fbc85fb00449cc42fb8022429217cc011121d0bc600884be85d700448be4229802208a2174c01129d90b9e008902a85cb00447e742db8022256216ac01125750b26008910e8583004439042bd8022402a04bc011012d0ae60088f18856f00449ee42b5802220c2159c0111f710abe0088f608217004408542ab80224022150c0111fc10a6e0088eba85170044435425f8022183a12cc0110acd0096008802484ab0b2412a81e703d2322a12ad0651b4d094608f8f1e849715e407f423f8672013a10ac2f51681073e167805082bf0f342ed402d82be122c0168003069609441a28d0b062e0c6445b8f0b1872307416b8c06830b3a4484c40b7816e25ca0afc02d00060d2c12881fd1a1615f4a62402d82be00b40fe81850afa03ea0c2c1fd0d89057e008815f005a000c1a581710dde1b5436c926882bf07f490f801100060d2c311834502e245f4001834b04aa09440178613068a1c440e785550a2600b411f824b0bfe195c10a8699093a0a9412e843109f60cb41a68259030a543c0af82d11c59061631385d7030a140c179871917b1096666280db1c7908562aa80030696184c12a8251068a1c440e786570a2600b411f824b082210741a287110aaa122c34c825d09fe051c1a28303005e0c4c12c8214839f0d1401785cd062e051c0a4c1810546357a016c01100060d2c12a81710aea05242c885f10ace073c32b8405005a144c3518239086211cc9b7402d802205242c885f1039e195c0fe81710aea159c0018345280e03e41a58251049609542ff90a70d8a00b4155825e839f00440a4859102e215d42f8856700060d1436d8ad282fb269417889728293000c1a281fd214e52ac145869900060d1438885550aea0d2c128823f049609540a4836703fa000c1a582550496094414590a7005e0aac34c855501f217fc12f802d1d1e3cfc1e682a3054100b60fe802f0d461754016805113ea27dc4f589d50996073a016c02d02fa0a6c42f89ec85371c6c440881b23b627bc7cd83ec82fb272418089d3039e2742016c02702fa46cc1808a55234600b212fc0030aaa3cf412f86a305361502155c5550aea0724aad85db09da0aa61f58396829300bc1a28303069607f419684eb09f605240a38f1f08f208540e492a12ab50a966cb8dff05a237d210ac2a31b4e379c6628e39010e085479891d6854706042fd42a19b4e364471c429b804e05f48d98a0885170044001834b03fa05c493485930b2e03e4128823f04960d1419d94ab22b20a341a6836704be009c2a088f51411097e017895b12ee261c4c28f9b12fd097661c8c1d05a230ca12cc1c9280635f210ec1fd1321057e60d8d971b6e13fc33684111b69053e0a78e8503b2057a0fdc61b009d05c60b881f483f347c402741f5800623b20d7c2a3009d05c6013889c82bb4d44027411384b2013a07fc4e9241503f6008818f235502ce2be8cd480230044001c003009d008e10e804e803f0974027401986de16d46b640118022008c00f801911de009c97e409b884a568a046c25f009d01860fa83531d19013e0fc8abb1312007450b8989004e2acc027809b1586023435780ff1581013e03080fd009e06bc362404f809e2aea030c989004e2acc96e8989009e03f4028404f9312007450b8abf1312009c55980fd009e2b04030811315863dcc4c48027156603f455f804f1582044c56184d129b620ac7ae900d20ba03e4441808c809f009c559808d15461344a6d882b1eba20a47d58ed1027a141400e84df009e2ac40b88fd5158603e415a834d2a1a0574a978d5d27cd013e0138ab309a2536c41687df2ada2b0c36880b3009e29b2059c4d105ea1b9a027c02715660d6cab68ac306661c2404684df0a2a231c46284d129b620a44038ed1055240c402c8fb501662adc55a80e900fe013c78c822904220b5419382c522e503f60fc8989004e2acc55d808d0d7a03f456041f99312009c9b58ab283d70d5417f90bc83cb1bcc43d41cd99ea05b472441af835e4bbc5594163852e058c0bc41bd83b617ca0d5c97912f6260c2308986834b2824013895a8313543c70e8e790cda39ca0bfc17f1c16384c32e8e1482ff05fc33386611c3105fe2f78e0c82f339a4332866b1ce9058e331866d1cdd05660ac80cd01aa330a0acccef01b6327a08cc2f105e6260a081c527028e0b92003c5151709) (ReplayFast.packedGroup 6 0xd9c90d414d8232085453a41418302046e2208a9081e31b448e840b3952a2a645048141150d018e0ed81f118d5011602281710d0613a427a84f90e160d240598ec10d6e1ad41938cd504ca018c95a8247080102ce36b870b0e1a0b24377404faa2e1bba022c50f009e05c40178045022602cc07886a50d6a3352078c27f295102ce02280b31d8205c488980638e1a1b5ca55852506920acc0b58378808b1b5c377858501663b0429a804f02e21b5c0178525062601142df85d507020a84216801f012a43b420984ff02d203c4743814c808b01142c28171009e026c01790df07ee15542168380808b16140b88535009e00bc35b86a505da046c12c8f6b00c613e47768045012610da022c1710b0a1a94017804f0a6a02cc176811b04b2164429291dd0b2e007c0228123023e3784012411b8aa61c341c087310236007c02282f1026902ce027809b02e23d6c017838f223215dc24690cd094a067c24481b2813700bc253404fa1da026c017804f04ae02cc28785351d821b5c0b885250dde0b04208827f063a444c0cb91dd02d70d2408f81290ab1013e059850f0a6a117476086d70afa17fc93e81711eb600bc29286ef05820a2437887030e161c3415083170592165c8ee90df0d6e05ac0d3818300b212a4255829d18fe013c6fb44ab952e2a3c5048a8d0a0e44048a844a9853e0cf2144c1710a1e0b0436b86ef0a6a444c3988289011102ce1c78171091e02ca253c511266512962fc85f10225128e02d8024892f01d40124495835e3bfa244c4950946545c96a84a3007e122403f93488913122424b84a3007e062c248801f00ee087c01244a3a4a6551a24bc48b092250e4aa3803f09ee08bc27984890316124403b8025014209d40cc84f5000612dc138832f04521d1c2da8c3a892b07f461f4489849e30fa1e3c111093d03161e380c508a912162428da303a23732242c1db03ce362432d8d8a890709044ca447b80060c161208af083af075c18244498a961122061c46f018501561798054835b1a7c0d6411b831e046a22fc1910d3209621aac4bd06a90c8622f8bb0835b0c84106415982b232e467180cf1bf1037602d80fc81ab15146a38cd901a2319a039c073192e03540d68c5c80e703740394467873610ca220c01d12ed0bfe4e7801d179d06b669381ac8237164408d42b7967a00744d2406f803607f4220806f00060d14a868171043a0adc17f434b88ca0a9219fd59307aa04d20aac23f2a19006e00d805908ce11041de8d751af219a40d78d4e8037110410e833f023e04cc0778479067e110408f8133021203b409b95830036022c1588467077a07f4127858503ee0d2c064847b23c6055434a8399180630240668c0488f705c4393912106661a221a5c3bd02e211ec1a586390d1111ee2918237023e12441de81fd23c61a5426386470d161134147437581160e2a19fc4410562119c19f824f042201ec23d433f88820ac41de81fd02e2000c19f834506ea068489481710116009478f90fb022911ee045817101560092233c44108ce07f4235cd3520fa04ca233c44108ce08740fe81392a2e342a233c1fd0ba21754220821d0096119c24d846b08f317ec6af446b8342545c08a80eb026d119e1de821d005e000c6af82a3049e51fa232c4650cca19ac73d44659ce2112e32f8e728883000c017818080d30a843a34013802601a41c240d581aa033c62940dd81a6112a039cca501ba01ca1fec95b00c225da1dec39b074200b21b8c4211df90c1e685821c85ff16d41b7923c85b30a6c19641e1828e0d120ecc003068905e60018016805b00b410e4101804e26a2030c1d900c21abc080406182020c1c030802703c205e48bc41e183b2009c0b882b713690766030821d272e015208cc02702310406030830308cd01861fe802700c20b644d984410e1e425403083fd004e0b644d984410dae1c3c0178371002e226c10e805903c20d343a394b90c5226a423294cf105220ac403881505fe26ac43d81d910be136c37b86f50c0251d408083bc85ff05c417f41e1804e01640178371002e0b640f089b2888300bc1b88017004e3e6c4da42d9847e0ff2030c2d9004e0dc410e802f002e26d403089b085b30ff411f83fd004e0dc410e802f002e26cc4d884d1277220b456987df05b10ef697583bd0881119e1b8834488c30424012445f804e276222dc45b06de0a4a22dc28f06220a4a10ec003043a116a180c64506010876013821c88b707f4578444b9a4e32940658cbe82ff15bc79541798a0226aa0b1c17f02c619a40bc44498aa6101c15e444784fe0e0a222c01d002d110e2d18258887f087c05041d9a70a3a02027c1d91b79001e003804e87170e2c027411d823a013a1bac375009d074e0e9804e8877146c02744198f92013a1d9c3b3009d102e448804e88071f640274217842e013a200c419009d0d661ac804e86af0d5c02743ffa396013a1fbc8d7009d0fb6342804e87d747fc02743dfab76013a1ecc40b009d0f3e57d804e85d30ba402743b9a662013a1dbc4a7009d0ec65ce804e875f184c027425384a6013a123c247009d06860d0804e834f069c02742438486013a127c24f009d08f611e804e848b091402742498492013a126c24d009d02b6056804e846f08dc027422f845e013a119c233009d0886110804e844b089402742318462)) (q (ReplayFast.packedGroup 6 0xf6001806f007a07846cf801b03fa05c40179471054e010c35786ad0d420abc0da800929e608ac1b38944808701bc0f082a7003600bc01e94712b2607ac6cf81fd02e20ef4011825b0086053c0e3822702ae047c09b818106ce0b642e188390542072c0f24227877a006cac98023054e096c0b886a30d66043c11a94f3011e116a0a7c17100121a8c359836280df00f40f08d9f003607f401781d9000601bc3579471017200240e38313029e25ca0f5c1e102e20c020f0c00303d6076400d802f007a51c4ac9821d029244240f0853b04da053c01441eb803600bc01e94712b2607f439181b50a4e04840f582490d06072c113823d04aa25ca11ec37900361bb426383e31e420f9c2334227843a306c61882d1186d07ae00d802f007a51c4ac981b52212078610e802f00b2556c152829f028106d611f806e807b006c10e81fd07aa06d411f806f1a16048429386af03fa05c401e9513022a0de40768449055d06d600181fd00360f5410e802f03b20c1c0978fe7029105be0ec90c30772031c32b410399a619a4668404f9cce19a473240498b6a00b6222850c803700b46e081fd02e208740248003035e040c1de801b0a4e05bc0ec81e1120e072c02c804f060e0c6434c8315061e400c12d91fb19c2346c23881b4809f07f40b89517009e161436a835301f505be016810300360ef403d912b1b8207f40b88727055e1c8c35686a1047e07ac7f48025028a103411385fd060e0ccc0274103805a04d4090801a8093000c01691210daa12f42e891291b8205c4017818105620ef4344804903b2078408183390b0a082c143853a820707f40b883531ae101260b8830a805b06bc6e081fd02e200b425b84bd020608f437686af055e0844024816e847b040c0168dc100f612f425b81fd02e21abc157816f822a03b4224410383b2040c0978fe70035040e01681d90daa13146e081fd02e21bb4108804923c61614084801b05360d6a016cdc103fa44848b386ef0096172c17f90cd005a040c0b7823d0252006c29384c701120f2c219423d85f205be081912105fe00b40ec81fd02e204bc03d8075009e0ae412d831120ea006a081c17105fe07640218103025e01d409582b9047a023c0b7801a847b040c09781fd02560bfc0ec86ef08d605c402180750572013c2e58dc10536448401690cd22ce087400d852702de0e14670805908a20d2a081c0430dde172c0fe81711b820bfc0ec829b0206096422f86a300120ae400d823d2411040e02186ef0b9607f40b88dc105fe076414d855b1ae2126c178824f0036040c10442ffa2ce012c8908dc103fa05c43578727055e1c9439182ff02ae136402182f101da0c9c09b8d5d065b496c2244327825e40bc2038c83085d0bfe8b3804b0e4a1c9c890802f28fd0be6884801a85d715dc16a411785d619ac08b42eb9c9a19a4700408b8116043a16cc2b905b10aa601181d885473f0442441e7896a123c221406398e2079c0314215842a373c0e88da484bb00bc9fd81d8846b008c1b3853b028e218c196832f09d20eca0f2c98512fa07944c341ef9afa082c4b941198d16016205cc121067d029e2688df105e63d5a04ac281088d019e245947a807300e42088067000600bc0c0821d047e3cd423c4039817208742088067047e3cd408c824909b209743938723012a05c401c80a7021d053603a8208807302e4208811909b20874033823f1e6a097439182490aee07f436381570aaa1a540768039041201fca8083988073104408c8067043a08fc79a80b903920924152823d005e000c22283bd03fe01544d28da71c86379c645829f0bd200e205cc119049200bc0018445017104660178003088a046411880b902320534118821d0822019c11f8f3504ba1c8c39383bd03fa05c4104803d2a260f2424b803d025e0be20a6c21d0822019c11f8f35046200bc0fe8003088a097439187270aee0ef40b8814d038207bc36386951f9609dc02a850d1c6d07be24583c9021d05362cb81fd02e24a6c004822105cd04661de825b0232165c0a64119805e087400180670822111438b83bd054608d40f7811905ea0bfa11acda71c86379c6628571010e17a41938e3900960fc40a7823485470ef40e480030546369c7218de7198a15c411a42a380aa08720f7c21d005e046408d413f83de04fc1bf41ef83de25820a6c1af054e3c92033c2eb082207f42bb8f3f219a1b1470f90a71dee1b0c033842c821f043c2304067843a0974249800303fa00bc03390170392053402a81cb054505366d383a71c71019e2088003043a07f41e685d3029a019c1d282a9029d10b610e81fd0aee3bdc12e84110d8a126c8538e1f227e43340ec83bd02e2452c79281af00460f241d9810926a600921d2cda7074a38e2175c1d902e215dc1754411860e15dc0fe81551ded0f8e2bc83e2879701948ef844d07950e061c08efe8793025404e825a86eb05c4076816906e90e3e090836e80ab01544d243818baa3bb2193c0330ade3ba218bc1cb023604144ba9393130d027e04c808f04b5027604e809e85f30be40924313805e1112176c4651c36387432e8e108583005424880eb26cd0a86548802712fd0a261f5839b0cf5085632d848483e3062c0c7811283b7162c43041b394f626aa02fc05f0b01069ea97819785de11ea014c0290235060e1e4930082d7) (q (ReplayFast.packedGroup 6 0x4bc083810903960abc2d091dd006e00b4150897d033625da048c01b02260a9c075811b030a0a840cc812f012209520c2c2a7003a06140ccc12504e248120c2c0eb01f204bc42f8109012209544be417f866a0ada0bbc01b191d05d600d8e0682df006c6ec4155a606125a0a7c3cd0095052600d8e5c823706040274105896e079a081c01b187d036e00d8e528123006c792857726be138c0088728810f006c72c406380363592030c1231cae04d2027c01b1acd00e600d82a704c1000600d8000806f018c638803718ee31ba01bc1e91911006e001801a805f0a9c02c401b812200bc0c081fd010e072c00d804f043a015406d8091005e06040fe8061010e072c00d821d00aa0ef402780370072369c6628de71c86095492a40db806e090c06d4087812200bc0c08087009e090c00d8037043a111402a80db9bfe331406b8c8a810f013c0438091005e060406d834504ba09d47ca40db812200bc0c08445005e005c048802f0302006c0278087052e05c41b2821d00aa269495781dc8123013c01b8061196234fc63480910606032c06b8cdb1a9e036c69783bd1af255143d887990bee542a06dc04f196200dc06d8c68812307640278cb1006e31a404880cb19b5024638b803718d2013c658809101b7090c06b8d4e81230ef46bc803718d2018469f804f1962021c69780911af6439442487992a160a1ca124091a64e09b469b404f806e01841278091009e076412483bd0e2e34fc6348d2f276635e476f8d4a809f0c0c1278091006e018412483bd1a7e34bc9d98d79244a013a048c003005e0604124801b006e00e4aad84450611023e7718d0a809f00dc63483bd1a9635e201bc103000600dc097821d005e013c06d8148809f013c01b812f020a023c04841058006013c01b812f02e20c942938103003600e426c824900760874017814f02860dd4012844500ee017472b8d7d0d9a0414150811b014e25e20a7c003009e00dc0978171064a040c00d8039049200bc7fa8445050607ba0a0c0ef08f100de01b8003256500de08183bd009e092403080371bce369c6ff8e431a1e17a401a814f03b21c8c0a081e302aa38fa0a7c3bd1c86013c1248dff0206369c0308de70606006c01c88251c7e1ec40f18fcc806f0ef4081821d006e36e416b8d1e806f08740818d0b009e09240018061029e363c6cb8037068a0c0c1878db100360dcc01c88251b6e10e40f68ef0806f040c682804f183601846c7821d1a16360438b823f0e4e1c8c16f8ce1082e346c6d980370ade05fc4248ee507460f446db8155803610420a7c21d009e092403082d71a12341c0ef85e9029e07643918140829f013c124821d05ae34240ef80611a0e040c6858303061e345c00d83730072209468e84391de105062b8821d0206342c0278717047e1c9c16f84170c0a34641514103849e013e027806103fa32dc6628141033200fca8b8cc119a20ef46698103016632d40fb9336816715a40f680b28283013c662821d19660b5c654812f1961039e01d808f0945021e0308086809f013c10e80e71a1604bc23c40e783fa0554073801b0d3204bc0fe94f90d89039e02780db843a34d46814087877a096a027c1fd007e4cdc051819900c208740a0804f184e378c6148d3f025e341c1698de50d323604073808701b637b2073c12f003622dc766408783fa0fbc20d840f1dda13fc00d872329f1013e0cc81f703920ef40fe9517009e021c70b8dc31c3616342f4856901cd021e32c81f70332013c6e181fd2a2e385c2c681c9005e0ef470d806f0bc2199c67580871c21013e0cc81fd2a2e0ef40a7865900de013c334866d1ce20ef401780cd19fa021e2279236809f19641de8087043a00bc73b958d0cd610e473680cd1aea33ec097844f1a3a121c75883ef009d053e0a783bd010e06640518141039207f4a8b821d02de39dc2c69283043214fc2c69285004e0bcc3b181bc82e71a4402c416f829e0724ac687b10f6a1e943ab853d0ef1053e1de808703ee07f4a8b8ddd1bbe19a42b485e92379050603081fd1bfe379c1de825b1c86545c71f866902823bfc3a58e388283390c2b48669039207dc6e880b38b1a10f2030c1b500c2006c11b8231007235f413d814e80c3018400d82a9047e000c10981410166009c1fe414180060aa4017801b00c208fc10e81fd062d018615480610e063edc11b81a504620614154823f02de018409081750416000c01781fd1afa05040b9854d058e0874327829f054905d6140827f02e901860d281730a9205dc0c28237046206d46be8060836b06940c282370462082a0d2c27b02dd05ce0b9816e80c3006c001821d034a0ff4030813d152a47dc5474185803608dc01c417782de17e4154817105cd05be00d8237077a08c401c810c829f0ef4118810d8d120164037c06f1cf239dc32f8e168173072c4b940a5824205dc13c820a80df549c70d865b0cd23872021c529008a014201ecdc1055d00a600181808037000c0fe803d003600bc0c0846a803701bc0fe803d2a1a0d7418781210036149ca499099002a4d9c69a800d120e061405c802f28e20de4052810d21a6010ca628d710b060fd4240802902dd010e090852703fa00f4a4990992a1a0de400a869902e20dda014c02f00520ef410e8059008609d40be82151c7d01be01e81fd02a9010e0fe89070395) (ReplayFast.packedGroup 6 0x5f21b3c3e502f90d962e7817c86c717040be435d8b7205f21adc5c502f90d662de817c86a70fc40be434b87e605f203bc07702f901f603e817c868b0f0c0be4343878205f21a0c17104b106de0db82d8867f0f14a56433d804e0b4a198c52902350cbe12a802483bb17540be40d988fe05f2069cccf291a33e2067c0d318ae033c63040d381a6036465140cb99ee33340658c9081af077419780d101ae328a197cc57019a318200dc01b029103f600f80fd11750cb62dd82e8865309e4044416582ca0ca2195c25703bd0ca60b3816905150ade25c8914854309a410a40b99366009c05c417b84420ada04fc1af03e200ec10281fd0226027c073927b23f60884011827d050205ec0939257089a0a84a92810719c20e5c1a4869b059248ca150d1270e8a0c146b642958b760a520bdc1af040a07f493d803b01ba0fcc08f8491044204bc8ee817b052b171c150417b883e016c14a8ac702f6499a14ac487018e00a2080c10105a504a60fd81e30252145c21a9509048a0a52193c2a703f6067c2dd822d05f90c9600682490d6a156c1d582e8856f0ebc089422d8442044a105c95d004e0ada0f0c20b0459055626884cd13d501ee03d81548367325c0d981e0864711bc06d41b381a6032c0d9432187f205f2168c2d1004e278218cce9f02f90c5e3348174862b12040be41dd990232f40658ce6836b06d4335865d03b906d622581b4824b0484092839283cf09140f3407980f205f2189c24708650c461df817c861f0a0413a81e880930a9c9bc4003800601220bfc00302fd0c2e001838e80ab000c02a43098006120a11dc00304750c1e001854e860b000c2da42ff8006143217cc00326310b7e001925a85b3000c5a242d78006271a169c00316710b460018bb88583000c4e542b98006274a15bc003145d0aa6001836e854b000c59e42a38ba2081476481a68543117c0d34295847e00541198714851307c4215815c850b1cf419842839a1611ea13dc1f10d2e1a4416a868c84c3122c2448eec84af1ac400642358006274c00e8bd283c7139c27c81e280ff01fc0be4231880a44d40be422d9afa02da0efc0030965068ea068692806b000c01a417d850a000c59b4163833e06bc0fe40b980062d0a01fc00302f900ee01d803f03f9029613b80a4801b0a9c6e4800d02c63d6c08d80b902ea07640ef815082df000c4d241638ba200340b886e104c2021c0ec856d054e05d432c81130d1209ec140816f0682058a006c2a702e2095c00686890c7608b40d18339224108b61538257001a1a241188093050204fa006c257054e11ec2e8823526ae5454011800d045909fe038817684c30d64890425782e20d648909349007e094c153817504ae060208dc0030235097e0ba80d703010976105827b0225096e0c0833d04af035c0bb40b7800602da12ac11f020e04d2127c18b031e00520c1c0e10306043a124c6ef0db20aca08bc149010e196c010401b8036045a0f8c01b03e1069e00d81a682d7006c0b5424380360a22120c01b0c0d00ae00d802a83f3006c0fc423f80360faa11ec01b07fd08de00d83b082bb006c0ae41cd80360732003c01b000d047600d811c80a7006c02940af803602ba0e9c01b03a508d600d83f68463006c1f6422d803611f2115c01b07bd08a600d9368844f006c688421d80362e6a00fc01b003d086600d8228842b006c7274213803655c20fec01b04c107be00d944483db006ca0741eb8036486a0f4c01b04ad079e00d8cc883cb006c72541e380361ca20f0c01b19e5077600d8e0483b3006c6d7408d80360232089c01b0225072e00d8e02838b006c71941b5803638020d9c01b198d06ae00d8cac834b006c699419d803635120cdc01b0655066600d8322832b006c69c41858036321a0c0c01b1995058e00d8cf482a3006c71a411982c6046209fc01b1c0e553c66541298d52042600d82b504be4112048c01b028e0d9c1944051823e0092025c01b1ac500de00d8257084a044a01ac1951345005600d839b079e00546f4801b0e2e34540a48daf0ae2439401a88490f320674167950d2a5d008600d8e5e8033006c6f440178036355a00ac01b003200540a38020802b006c00b839b000600640468015006e024400d8f351f7d00de00d8171015a544c08a80ab0006145c182817b0a6e104c970808b0685005e00c8539002d00b653d85091ec5005e00d839b005a03e400186bd0d62005c42f81b28033000c00c811a805b0a9c0894019879e0062010cd352acd00661cd80210136000c00c4021803600541cd808d02260a5c0559525035e000c0108157025e3d6c04d805901f2028c35d86b1005a3a7c2ef82551efa06aa016cf5b004e29ec09f850902a21e0440b901f0932132c266839f15a20c82010c12f0252000c7ad839b013614a402c852109161af4357817107160cb417381c5229a477401b822d0041005600d839b022600b400a8ac72922012a010c0510355005600d810901da0084248802d0a4211241cd809b1eb603bcab3808d0226000c28b81af02f6148407580ed09220054933836f05820a5432b84dd07a5042600d839b005a026c07680ef2ace044c0018199003100b600d81d3005902462418241003a2c2a016c01b01da03bcab3839b0226000c0d78091005a060400c402d854e016407580ed0922008429381990892)))) (q (q (ReplayFast.packedGroup 6 0x5c4033827b05e2190408c85bb0b2e4774ad58c13016d00f63208118802b002c003839b02e2005401e84670746101c17383b5009a00e201ec39b000e030c01e8691001500f60b8857703f5009e23183de802b002c0b8801506b607ea00ac00b0736001c1e8400b8016001c01e81af0186119c013839b000e00f40618059035e119c77f82a1002900f600e800b0612015401e839b000e006c02c403d80b2001c1cd8171007a0bac11f403d836a37f2013c13b071e0dd2005c1c50016001c1cd8171047e1c1c38a80ff0d5e1ab41578157029e0ce408f81f8801700741848007073605c4357823f0e0e1c5407f86ad22920abc05683391a1641f41c981f8800f00740708309000e02dc013800b012603c2013c03d04ae0bd40ef400b804e002c00e8007016e0c240ef82f500b20a74070845d07364e44436885d1eee18a4021847506fe06841c780ce808708fc38284f501c20e6c0e5849d0cf608cc0ba400b804e001c05b80e10736074c35786a10d5a0f3c11f81e3021213d427786d900860074004800b06f20484075830b02560bfc064815701a5010e1e2833f072e099caad4027804e0a0a01ecf5b062a11dc12b804303be1b9419b886f119a0b42003c01d073600f47ad8517046e0c540e2830908ba05c411f8705014e1ae41968006807b00740e281df007a0c240708027073605c402c823f0e0a342c105814f0b5619ec0568233030604343638577010d04360f186b9000e0cfc3298391021a03ac008418383a608fc378805903be0e6425481828417071411f870509ea03840b8837f03960dd435c820b000d07be82882e4838b1ab4350825c8343145c1cd8399029e460a01ec0e10126090c00e81a101c2024c2c2822f061211741cd803d056a0e4c35781df03de3d6c02c85ab04b6007435783092a2e01540e241ef803a077c269805505721b9c37291ef0b5607ba15cc86f1fae14cc0bc42b581b20ddc07e81318052048409a40fda26604c408f80fc807b161424e803c856723dc2634183803a0ae415f82d681c30054070914901e33bfc12140e1802a16140c1817105660382053c01d03be01548f780f1014e05e2159c0150d42161412ecdc1021106de00e805481e3007416089c901e20ae20c1c39b0a2e06dc245801502e2161435393370d5e0974055841f048a127c087807502460e6c0b8823f021213bc00885a1030604342cc8f3684bb0e6c0d7801e841701fc1a183630641038607081fb856a08fa01ec23f02e21c1c382803d0d8d07e61a195a0839708fc27781d30736078c0fc85170d8e03842bb85830c3e3af4067c2330219010e2d785b106560162013c3cf2a19007600e80cf03be009c02140cf804e1b840678349003a3d6c02c850f078616ac04385771ed635fa067c02708f6033c00e41b7a4563adc046416380fa0fba013c027063200720b0c699087504f60be83392891030e11982450029009e0138111004e007495f86ab0d7e030c245852102e204f2061c02701861adc0b040c3804e044415380b7004e007435b81df0b62134c35e80b90a164afc1cf805908de030c6bb87ff1116216c43e886d1eee3e1c8b486e30c5200d436694ab036d05860ef80b70b6200747ad8059071e0a740e5413d833e06bc0bd82ef04b24a3c8ee811f08060b32016c347069e097408640278416007401381df005a02dc2d8813d02b70e3c2b1413d9eb60072016c01d1eb6058401380b9005a03e40cf834f02c500b60ef8a7b00b216ac237850b027a4db401688131032207425884ad1da21ffc3c3815b1f520e320b1c0b902c6028c68683b682c3009c00e852102c23d6c1cd824f03f602dc0cf81f9047e078c27a87070e0a1aec15e81af251e0b6c096801083f7077c00e8f5b00b216ac237839b09a604f429081c900e20e3c0fd80b1056611d475f8ac7192a311c86884c309820ef2159c01d1eb6016414e8dc5067907ee14e807108de054c83c8769095e42b20fac1fb0d521aec19382e882c33e5c00e4027804e1ac405c402783ea0fc40cf81af02f6009c6cf82b2804f0074022802703ea0b6409e805906fa0584080803501d24c0c1c5841887e30fcc05b8071027a00747ad850f00b211bc1be810108ea45341f843f3803a01140db43f1992e020405683f086d30da401a43f1880a3fc41ce843100820e4a105c3f1041502f605e83a487570bec748828b00f20eaa1f8cfd900390fbe03b802487db008c01a43eb84ce02321f4c0c707490f9e24884f309ee10fc01243e58d02165c0af41f5804e07d21dbc3b700690ece09183b2839f1af428983c7169a047200ec01d004e0a92067c529039d032e06780ca87c744440be43df88da0b421eac34302f90866023821887a70e94188916a87a30a9c34843cd822610ac0f443cb9c42066401a436586ca01621e4c3a10e290f0e06c8534874b10141d243c182f6067c9ac43bf80ba02021dece57098e02041b343b9874201621dac58307250ece1a284c683df07bc02c43b1856201621d6c31108b10eae17d8025068a445a1d4c31102f90e9e14c8174874b0c4422a43318976137215ec24f057902560c780948213093c084401d803a0cc2175c69705d50e8e1cd924681030f340404399879a121a1c9c3cd07690e3e1e685de82fb0fec0be437f88e605f21bbc3ef02f90dd61d4817c86e70eb40be436f87d2) (q (ReplayFast.packedGroup 6 0x8a2032cf5b001e019402c81df0b56161c0038e1f1afe158a032c00f000e0dd43624053880e0d02024c29f014d010e0078494800b003c23d8eff03920e7c0368201040a07dc03f80070172010c024845d083a107c0028df1099e140c414882d1d163eac3ef875100c20f6c25683bb00a60b4c23b805918ea352486d865505b1014ea34819d0292075c0d24005854a04340ce8149002e06ac0d28063053e075c2b481bd000a03c2024c07f040a012c237802700b20e8402440438b0e01340078eff00fe0e4c03a818b024204941b08132803b05ac01a401588de38f2007c00f002a04bc02740158316013400a800f00a601dc1a9837706ea010c2c3819f09aa09840328253048a0e2c08c811f077a007409980950665007602684d504c2047c1de86cd016e01b40c981df003a1a4402c829d0b5a060c04c4065801e014c1a98377002a161c026819f09aa09840c58065074210d433c84070812058c07b811f05860ef412c85990d0d01960c5804d002a003c029807706ee0dd4021806d0b0e067c26a82610326019409083bd015e04cc19c8165075e101c38a84fe815f1b3405b8059053a077c00e85ad02fe02660f982030dd10196021811a80c30f7425083e080a7067c021800f016e161c02683930d6e077c2d884d309aa09840408e570d9a1b8c4378fd71be20182021c587009a067c7ad8059016e010c1c985af0d6e056a021c0150785003e00a804d00ca067c0218053001e026406c83d502fa0d140cf80b7038e062c12a8c79071600941238eea813302dc2c3804d0131003e7ad804d0b0e003c1c986b7071d003e02680af1eb61354130818b06ea036405e94490e66048c178811f059a00940078409074502f6ad784d5008a04d407f82a904aa048c17880cb14ca0092057c04d0b0e04441c983c280a7010c00a8053083e14d2029c19f008602dc2c3804d00a602661c980710d6e0612029c0d90e2a091c02940438086000204ac1650051010e02683a10b0e062c02184fd015e0e4c18a8715048a02643488387012902be088813102710266026858703161a3420f8315003e02241c980990d6e06440e7809d90c6009204ac58700ca062c2fa82852689010e02683a1002a019401a84d504c2062c15380950d1a010c00f82f10c6a04dc014816924ba0872021c0930085025602683a10b0e1354130818b083e0c5400f8393013a06441974015802a0a9c20d8429084e144c00f80531f66046414080ae802b161c02685130726143c20d80950029028600f809900e5025602c80db08e211a416880bf0749018615282f702a1005602c8587009a144c1c9850f0836067c0c58061002a00a408380bd038901ae0b18000802b161c02685130726143c213841b09d6062c0308029024204d40b18fb300d6005407b406b812a566408c40158a26143c0308029024204d47d98059084e10a420d801f002a09d410a40158a1e018401484eb009a062c00a838280c356040b640158852109c00f80590b0e013428983930a1e106c27484d504c2062c139826b2992018416180f304aa560412c83bd00521b640bf801480c30184012406582de4c0c0328245045e04f427384eb0a1e07ac11e8271005202840b6406182c601ac030413d80ca08bc981816f09aa0984836816d027a3d6c014814705c6066a09ec19f260613540b7826120da05b40c5804d00ca02dc18182cf0b0e016409e812f02c61ea41c985af03ce124c1718d1d057638aa09ec19f260613540b7826120da05b4032823d0052062c0268025024608bc12382450b0e06441c9840107660d1406c8407027901960c5804d2606098426a816f02960094091819f0b0e02dc0ac8059053a074c032822503c6072c1d9833903be512483f41e3816e016414e818b02c61ea483b41d3a60605b426a8261083e10a431a81470a6a00a2032c159033e02dc0c5804d2606098426a816f029600940918587003e0ebc20e81d300e6072c79b80650279074e02c829d02c61ea423785af1c15052e0a580ab04463c2c00f4159a6060e840ac816d0156088c00f416d8b0e01340c58025024604dc0b19231072505667ad819f009a0e84981858702de1354130818b0052051c31a801f044a088c012815908364f4a0acd30309aa062c0b68e5701ba0ce40bf815882db074c0b6807283a704840a382e10269072e02c80b703430a74554419182463aaa0b7c58703160a6c0b781a103220e841ae83c9048a1a420c8c16f09d20f0c2c3819100b206842c3818b053605bc1a1871109f20b5422981c581b606d6238846905a1064602c819f032202dc0ef85ad010d06860b7831501b20ddc000419189fa13a40c583550ddd05be0cf80b702de09fa0c2c18503be060e17b80a682df161c026839304c2062c14d819f016e135404086b70246077c8ee85b11c7e0cd405340d199e2034464541558312016209dc69b0419007600e815482570074abb403f803a00fa086c01d0475042600e830681ff007417f40f1803a1d8a054c01d0151038600e89aa81a700744ef40cf803a27aa053c01d02dd019e00e89f680ab06440c781ed043a00d2021c28100e500567218c7d1c79002e005800700b2387c00a94a4807b16bc2378e6c802b0c8c1ac400b854e00f400385b71c3d001e1cd80070016078c1d1400b8016001c00a839b018602b42a482570a2e) (ReplayFast.packedGroup 6 0x1b140d7819f005900567ad8059002a02dc06c85af0a1e010c21b84f30a423b040968073010d00567ad8059002a020e102820703f900560d78015029101e624782c90ab901ce8ee815e80d312dc25e8ce080bb0b4c15281a31c490136a438382801f0e840074005800a0c4a020c175010e19b406d400f886600140fe400b8082002c0d782a7001e0c6402c80b1073e02dc23781530eda01c42d7875100c1010600582a700b2010c020846f08d211c411882d0809736d46ed81d11cd9003e026800b054e0164021804b001606bc0078043000a020c05b404b88de11a423883ad05a1003e005826d00860a9c02c800f08de0eb4009c4690201003e005800f054e01640d780430026093402583bf06a60852025c0430026002c1538001085214d2020c04301b5004e005800f035e010c02083bf00250106005826d00860014131808d031a003c0d78427082a004c02e836707ce010427784f105be303a020c05d038e167c2c0804a802709b40d9400f8082002c1538059035e010c05b837308de253a005c04300160554021868f0017003c026800b0392010c04480050026061c1c7859723ce01460138d848027003c00581c90086022400985d900470e84346401386a600140ea800a801f0134002800b00860224011801301ea010c0448023000a05ec1448339079a087c7d9848b0d4609642db800f1cae01448ee400f801e0162009c00502f60a2419c83cd0086165c13b827904b2123c00986a31f65004e0398127002605942c740238016010c00280410045013602195a2808f0d7402c4023808e03d2005c069016e00140bd80430112002c1468a43052601e4104804106a63ecc06e80230916127402680950b7e387c26a809705dd025612c86a30471008e24e82948017008c0348043000a02dc04a800b091601042938043011200140bd83cd0512246410f82fb00f2477497382590d2a0e1203cc043005704641d08154801701042938043011200140bd83cd1f660e4c0c7821f023204141b38079084e10541cd82fb004a050c00540238086022401180b7005601041c9807e805700141e6827d008600aa011c043000a008c04ac3cd04fa00aa011c005012a07a4011821f02ba07f4021808902f60e8402c818901325494154848b0a4a0aac72b8f0b02160d2204cc04109160aa429282ab1cae00940d3809781e6477422f409580860224002817b079a10ac20b802304fa046422b83750512122c15485250556395c1c5811f23ba0aca034c043000a011c04c806880e700a406a4047808e01040f4827900e501a604b8069031a010c044800502f602dc0e181c104b2123c34b80a1079a087c012809d01d603b431a8521097a12ec04a8c0a814300140bd818d0386096424781fd03d2087c011809d2a4a0284113847a81431354785409d88be38a40cb409780d2001405b8097013309dc1e6409780860224002817b031a070c12c80990d32025c02380410139025e0e0818d004a3fa40a78096813b07a413c80d6813302ec10f8290812f063400283cd06e6087c13c83aa80d306340218089000a05ec1a68097016e070c03480ff053608f204bc097038602da04bc34d031a010c044800502f6096403480b703820c14011819905360b1410c81e880d30aac03440898afe15e408c40658a4e048429d84c7006a06e410e405384da09ac15b404d876a1af4003404584fe02da021c005083a107c08e808d008602dc1318212808700140d7811c802b0c5c043400f989630bc3328c4c8017131c27f831d0e7604ea002c00f008a002c00a8043009a003c0228005026e094409c404d9dfe103c20d841f083a161c026800704c2014c0a7849d03ba03ea029c0290242062c895813500620594100807f06921a5c00f839906a20832021c00f1dfe0054005840f0836107c20e80450b0e0134003826103160ac418a8301003e0e4c0a7912b008600a4018812102ca06b418f88630711010e0058315029e003c77f82b1083e1074022804d000a03f2018c0290a4e059427f40158062003c00380150d8900c600780070016103c20d841f008a161c0268eff04c2062c15880430052149c032803100a50196293816500a744fc27f40438016107c02280050bc900c603a85e50052059c044400b8b0e013400780071dfe09840c5800b04a6091c02186c507260e0401891e300fe05f434b80730976444404b8f0a8087002c1d783a10b0e003c77f80150d4637041a04015808a003c0038587227e015c70f80530001002e007847b0b0e001c0218f3f0d8a44fc02b8b4d06ea06dc00581b1002a0162005c00f0016014c022804d1dfe09840329133012a3cdc0154053808a001402980958a4e00a2032c18b00ca02ac1c581ef1fd200a2032c18b0cf2028404e4053808a0134130818b000a160428e821b0051010e007800b008a3bfc02685870316010c1c9814f0a261a8c8958053068209141c5811f2b2a04d401482050a4e3fa408c836b0595010e0078eff009a001c130837500fe07748f1817d0d2e12ec1569111022a03b431a8043041e04641438072808b013400780071dfe09842908f5b0a1e01640328045012a0dd403f80d903ba0ea40be83e3022a03b48f183310d2e3c2c10a40538016014c21a40958b0e01341c9800f000e019477f852108f6062c24e86a322560cec1b58543058e))) (q (ReplayFast.packedGroup 6 0x4c003c00101b5000e1cd80010006030c2338005011a09a400540038736000c000801b0006093c00380090b221ac404782fc801300041cd82ed00070e6c003824f0006002411682fd270200040108597008e021c02880b68013000c0008007049e15ec03d400380020e6c08c824f000e00ec01682fc8003002405b800d0006002405682450002036405b827f077e084a000c02f0002002400180ad002202040368297016e028c22e85af0112535c31481db0ce500460008003048a08cc00480ad015601dc1b78015031a09ac00880250052047c1e580ef0265005605b834b04810006004804500020212008c26b04da014c032400980124e040d780188013013c0088009025e0002008c0090006005405c8423014602b4055804308ba013c014849f024205c409a912b00da01fc0128165011212447f4902f00220a7c072876b0ede3e4c41794cf019e005c9e38034802f141c1a48f4d00cd0046152937501be02c4145951d003d0026001842501560ec40f88011002e002409c808b02ae047c09b4009802e00440018425076207c402a8015015a02ac014852705f6002410882092586429c7e44009800602b421283b103e202ac01482fb002e004404280150172104c2118043258600dc01c813501f2012400480310de23e2c0704049800602b421281f101560bec09a9341021d00de96180290a4e11ec01b86c5021e015c79b81b701a237fa01bc49f0d89005e0018011084a0ec40f880150826108c05680ab008601d40128491002e00a40978031093e3fa41a481ad0d3e478c0894017800602ac21280ad00220ec40f88075004a11ec01b8205012607dc1d8819d029206540d280630166005a01bc1411a0500461d8819f006e000c21281f1002a108c0568043078e0124014801100ea04bc0b2807d014a0782008c3b1033e004410840498762067c01b8003084a07c402a80ab072a01249168003015602b421283b103e201d4ac08024809309e40a680c8802b0054003819f0006030c1278425045a01cc02c40158092029c00a80598006030c2128007033e08b4127928f05f9005600180c3084a001c0cf822d049e0164039801506c6000c21284130022027c19f808880e7008417e4059800e000c21283b70186067c116803709aa093c05680ab08ea024404d808300b2027c0ff829300e601d4012849123ba0bf202cc4e11c1209dc1ec400f801e0162011c02300b102460fa8058811f19641e040898cb20e62043d1e700b1021618a805881071964829407b8252016201ac07b006901f6151805880f3024401a407386060c2a037c40b00b101ae11e8034800319640004069a94e0162030c6591d79017e0f5803480b70a6c01a405588ee0162026c67f00b100fe33b8058807718ec02c40398ba20162019c147006900b63208058804316ec02c401f863600d200cc04902e9004600680110001005617e8006802302dc32c85d10cfa077c008847b014e0bcc0a84011800602dc212819f02ee07640a481bb00410036006801104fe0c52008c00d00023d6c06c81a100b100360e4800d0172001c0088f5b01b21ac41c780148023000c00680b9084a07c408d801903be007c00180ad01560bec00384250d5208fc35d801105d1007e0e48059053a0c3483f40198d62001a006c02d003205ec00181c9084a07c405683bf1afa00cc00f85c306f60032019c5a500da072422e838f08ee3d6c1d3805c8033072400c8003084a07c4056845d012600b41df828f0e62005423b8f5b064a00ec0ef402d862a007e02c829d02e90066001842503e202b421180ab01ce49ec8fd805b023e02043f4831506fe0dbc02c80c9098e050c03483d700dd000e00c8003073a16141f581fc8033000c1ce801903fa023400f805904d215dc08b401f80060e7401c8019800606a401f401580b20a7483b4003809e000c00a802900860e84153801f05ba0c5400c858f01820a04344825f02ee020c0164019854e00a41a680888007005400182f9008604fc0f28181035e09ac1328033016e084c00c82470256052201fc47b027e06bc01f81508007010c00a802900be090c05c80590a4e117402a8003009a0e6403080b102ce01cc14f8175000201ac13a834b022d01ce152823502120b4c2818cde80d71084021810300020dc41b7812f0b02127c34d949680c3163c748814500d5013623d80430052501c063858f1d2204fc00082dd048e04bc04740038086015400a802900be01640018399080a031c19f858f05ba0d5c02680b702be16bc043404d818e3a4409080e902c20d7a001c003016e06bc03f821706520f62001c02900b2072400180b7008601542d285ad03be434c1248321075e08ac110840700fa19ec16e85fd04ea0132001c059053a010c12180b9005211740bc94cf105e21746d485ff0cf60b7411e858f000602c40e6405f816a0db402a403b80e216c4840805c805b00ec0404015802a00b40d7825a805b036402280159eb6016423a80d90a1e1484021845d00da00542ff83af005a02dc2d7829d1d8204bc0968675093e05c4430885b10021dc403080e301ca021401980a90eca1e9402f81df06721bbc03983e502be30942c481be80bf42dc82b80d2805b00541cd83af08ea143c2908043035e0574016807906723b046e0805e811305d40c080cd039900b6760812f093e) (q (ReplayFast.packedGroup 3 0x2e000800304290026017824d048a02b40018001035e02dc00481b5111e09bc0254009835e000420280c5000e11bc040894e800f00041e940038006000419180030002568c08d83e90389000e01785a50012001c01c8365016e05d4038800301724e0414c8069004e0172003d38102f2077c00180b91592001a004d3810235001e00393810236001c004802f0002008a004c007000201342c8803f03e201ac125805a800f0004003846f07da002c2c8800d0012149c019807907d2007427a80608013046c0048001000e11bc188840523b20fb402f83c2801b11bc1b4865500be0f0c0da400b800e11bc00082310013) (ReplayFast.packedGroup 2 0x5811b0012001c00080050002000c0048041001d001e0018001000e01bc48c802b035e02dc01e83190389001e004800300020c3c006802f035e09bc05b803d0096001c18c81b4801b002409f400b8002568a004c0090006000400583b902e5002e00c8009849a00249c0800b048a09bc0d78213016d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36095 : (runProg 6 (evenMask 217) (s36095,get4 s36095 0) p36095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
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
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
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
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h76 h78 h87 h91 h92 h102 h108 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s36095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1027,(R Z5191 u78 78),Z1027,Z1027⟩,⟨(R u45 Z1905 45),Z5872,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2745,(R Z7654 u30 30),Z2745,Z2745⟩⟩,⟨⟨(R Z190 u72 72),Z3878,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1190 87),(R (R Z5360 u27 27) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u102 Z2087 102),Z6821,(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2878⟩,⟨⟨Z479,(R (R Z4495 u27 27) u91 91),Z479,Z479⟩,⟨(R Z1439 u12 12),(R (R Z5597 u27 27) u91 91),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2330 45),(R Z7180 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5084 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1653,Z5710,Z1653,Z1653⟩,⟨(R u113 Z2555 113),(R Z7401 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1072 87),(R Z5219 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z1983 102),(R Z6364 u92 92),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2778,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z244,(R Z4166 u78 78),Z244,Z244⟩,⟨(R (R Z1223 u22 22) u23 23),Z5410,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2212 43),(R Z6892 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u122 Z2973 122)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4511 u27 27) u91 91),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1510,Z5649,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7293 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z921,(R Z5126 u78 78),Z921,Z921⟩,⟨Z1745,Z5748,Z1745,Z1745⟩,⟨(R u113 Z2617 113),(R Z7448 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,Z5258,Z1131,Z1131⟩,⟨Z2017,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2017,Z2017⟩,⟨(R u87 Z2820 87),(R Z7763 u92 92),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4274,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1287,(R (R (R Z5452 u22 22) u27 27) u91 91),Z1287,Z1287⟩,⟨(R u107 Z2238 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u122 Z2993 122)⟩,⟨⟨(R u45 Z634 45),Z4616,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1563,(R (R Z5669 u27 27) u91 91),Z1563,Z1563⟩,⟨(R u49 Z2495 49),(R Z7332 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u87 Z968 87),(R Z5145 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1818 107),Z5773,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2664,Z7507,Z2664,Z2664⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,Z5284,Z1147,Z1147⟩,⟨Z2055,Z6740,Z2055,Z2055⟩,⟨Z2846,(R (R Z7807 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4468,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1341,(R Z5498 u22 22),Z1341,Z1341⟩,⟨(R u45 Z2312 45),Z7107,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3052⟩,⟨⟨(R Z749 u16 16),(R Z5063 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1606 87),(R (R Z5693 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2518 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3372⟩,⟨⟨Z1001,(R Z5173 u78 78),Z1001,Z1001⟩,⟨Z1863,Z5799,Z1863,Z1863⟩,⟨Z2680,(R Z7569 u30 30),Z2680,Z2680⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u92 92),Z5198,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6248 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2762,(R (R Z7666 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1194 87),Z5372,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6843 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u76 Z489 76),(R (R Z4499 u27 27) u91 91),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1490 u30 30),Z5610,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2336 45),(R (R Z7237 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1672 u92 92),Z5714,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2575,Z7407,Z2575,Z2575⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1082 87),Z5243,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z1987 102),(R (R Z6448 u64 64) u128 128),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2787,(R (R Z7711 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4184 u78 78),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u87 Z1232 87),(R Z5436 u22 22),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2218 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u122 Z2979 122)⟩,⟨⟨(R u76 Z592 76),Z4534,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1516,(R (R Z5656 u27 27) u91 91),Z1516,Z1516⟩,⟨Z2435,(R (R Z7298 u16 16) u30 30),Z2435,Z2435⟩,(R Z3208 u128 128)⟩,⟨⟨Z927,(R (R (R Z5131 u27 27) u78 78) u91 91),Z927,Z927⟩,⟨(R u102 Z1768 102),Z5754,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2639,(R Z7453 u30 30),Z2639,Z2639⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1135,Z5266,Z1135,Z1135⟩,⟨Z2022,(R (R Z6670 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2827,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z348 u72 72),(R Z4326 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1304 u91 91),(R Z5459 u22 22),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2243 43),(R Z7004 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u122 Z2997 122)⟩,⟨⟨(R u109 Z663 109),Z4680,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1570 u78 78),(R (R Z5674 u27 27) u91 91),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u113 Z2506 113),(R Z7338 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨Z989,(R Z5151 u78 78),Z989,Z989⟩,⟨(R u107 Z1830 107),Z5777,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2668,(R Z7525 u92 92),Z2668,Z2668⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1178 87),Z5309,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u8 Z2059 8),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2853,Z7833,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4472 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u122 Z1351 122),(R Z5503 u22 22),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u109 Z2316 109),Z7112,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z753,(R Z5068 u78 78),Z753,Z753⟩,⟨(R u87 Z1613 87),(R (R Z5697 u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2523 49),(R Z7372 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3392⟩,⟨⟨Z1005,(R Z5177 u78 78),Z1005,Z1005⟩,⟨Z1870,Z5811,Z1870,Z1870⟩,⟨(R u49 Z2688 49),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u92 92),Z5206,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z1972 102),(R Z6272 u16 16),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2769,(R (R Z7677 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1198 87),Z5377,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6857,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u76 Z501 76),(R (R Z4503 u27 27) u91 91),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1494,Z5615,Z1494,Z1494⟩,⟨(R u109 Z2358 109),(R Z7257 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5720,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2602 113),(R Z7424 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1123,(R (R Z5249 u27 27) u91 91),Z1123,Z1123⟩,⟨(R u102 Z1991 102),(R (R Z6530 u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2801,(R (R Z7735 u30 30) u92 92),Z2801,Z2801⟩⟩,⟨⟨Z300,Z4218,Z300,Z300⟩,⟨Z1240,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1240,Z1240⟩,⟨(R u43 Z2224 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u122 Z2985 122)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4562,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1547,(R (R Z5660 u27 27) u91 91),Z1547,Z1547⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7310 u16 16) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨Z933,(R (R (R Z5135 u27 27) u78 78) u91 91),Z933,Z933⟩,⟨(R u102 Z1774 102),Z5758,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2648,(R (R Z7467 u64 64) u128 128),Z2648,Z2648⟩,Z3521⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨Z1139,Z5271,Z1139,Z1139⟩,⟨Z2041,(R Z6715 u16 16),Z2041,Z2041⟩,⟨(R u87 Z2831 87),(R Z7784 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4424 u27 27) u91 91),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1309,(R Z5475 u22 22),Z1309,Z1309⟩,⟨(R u43 Z2248 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z693 u16 16),Z4708,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1576,(R (R Z5678 u27 27) u91 91),Z1576,Z1576⟩,⟨(R u113 Z2510 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3322⟩,⟨⟨Z993,(R Z5155 u78 78),Z993,Z993⟩,⟨Z1849,Z5781,Z1849,Z1849⟩,⟨Z2672,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2672,Z2672⟩,Z3586⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3864,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1182 87),Z5342,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2069 8),Z6788,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2864 u64 64),(R (R Z7839 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4478 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1424,(R (R Z5588 u27 27) u91 91),Z1424,Z1424⟩,⟨(R u109 Z2321 109),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3105⟩,⟨⟨Z773,(R Z5072 u78 78),Z773,Z773⟩,⟨Z1625,(R (R Z5701 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R Z7388 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3397⟩,⟨⟨Z1009,(R Z5183 u78 78),Z1009,Z1009⟩,⟨Z1879,Z5847,Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7634 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5211 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u102 Z1979 102),Z6326,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u102 Z2774 102),Z7682,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4138 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1218 8),Z5381,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2180 u58 58),(R (R Z6877 u64 64) u128 128),(R Z2180 u58 58),(R Z2180 u58 58)⟩,(R u122 (R u113 Z2928 113) 122)⟩,⟨⟨(R u43 Z525 43),(R (R Z4507 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1499,Z5635,Z1499,Z1499⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7277 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z906 u22 22),(R Z5120 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5742,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7435 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R (R Z5254 u27 27) u91 91),Z1127,Z1127⟩,⟨(R u102 Z1995 102),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2816,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z309 8),Z4250,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1254,Z1254⟩,⟨(R u107 Z2234 107),(R Z6972 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u122 Z2989 122)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4575,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1554,(R (R Z5665 u27 27) u91 91),Z1554,Z1554⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z7323 u16 16) u30 30),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3248⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5139 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u43 Z1789 43),Z5769,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2660,(R (R Z7485 u64 64) u128 128),Z2660,Z2660⟩,Z3546⟩⟩,⟨⟨⟨Z113,Z3827,Z113,Z113⟩,⟨Z1143,Z5278,Z1143,Z1143⟩,⟨Z2047,(R (R Z6730 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2840,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z366 8),Z4446,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1329 u30 30) u58 58),(R Z5488 u22 22),(R (R Z1329 u30 30) u58 58),(R (R Z1329 u30 30) u58 58)⟩,⟨(R u45 Z2301 45),(R Z7062 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z724,Z4724,Z724,Z724⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5689 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2514 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3337⟩,⟨⟨Z997,(R Z5162 u78 78),Z997,Z997⟩,⟨Z1858,Z5785,Z1858,Z1858⟩,⟨Z2676,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2676,Z2676⟩,Z3596⟩⟩,⟨⟨⟨Z177,Z3874,Z177,Z177⟩,⟨(R u87 Z1186 87),(R (R Z5356 u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2080,Z6801,Z2080,Z2080⟩,⟨Z2869,(R (R Z7847 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z459,(R (R Z4490 u27 27) u91 91),Z459,Z459⟩,⟨(R (R Z1434 u12 12) u27 27),(R (R Z5593 u27 27) u91 91),(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u109 Z2325 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u76 Z809 76),(R Z5079 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5705 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3418⟩,⟨⟨Z1019,(R Z5187 u78 78),Z1019,Z1019⟩,⟨(R Z1887 u108 108),Z5862,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2720 113),(R Z7646 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1028,(R Z5192 u78 78),Z1028,Z1028⟩,⟨(R Z1913 u38 38),(R Z6040 u16 16),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R (R Z2757 u22 22) u38 38),(R Z7655 u30 30),(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨Z194,Z3879,Z194,Z194⟩,⟨(R u87 Z1191 87),(R (R Z5361 u27 27) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u102 Z2089 102),Z6824,(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2879⟩,⟨⟨(R Z480 u12 12),(R (R Z4496 u27 27) u91 91),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1466,Z5598,Z1466,Z1466⟩,⟨(R u45 Z2332 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5085 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1654,Z5711,Z1654,Z1654⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7402 u30 30),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5221 u22 22),Z1076,Z1076⟩,⟨(R u102 Z1984 102),Z6378,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u102 Z2779 102),(R Z7697 u30 30),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z247,(R Z4168 u78 78),Z247,Z247⟩,⟨(R u87 Z1228 87),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2213 43),Z6893,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u122 Z2975 122)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4512 u27 27) u91 91),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1513,Z5650,Z1513,Z1513⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7295 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u122 Z3191 122)⟩,⟨⟨Z922,(R (R (R Z5127 u27 27) u78 78) u91 91),Z922,Z922⟩,⟨(R Z1754 u38 38),Z5749,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2626,(R Z7449 u92 92),Z2626,Z2626⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1132,Z5263,Z1132,Z1132⟩,⟨Z2018,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2018,Z2018⟩,⟨Z2821,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z344,(R (R (R Z4321 u22 22) u27 27) u91 91),Z344,Z344⟩,⟨Z1290,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1290,Z1290⟩,⟨(R u107 Z2239 107),(R Z6995 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u122 Z2994 122)⟩,⟨⟨(R u109 Z657 109),Z4620,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1566 u78 78),(R (R Z5670 u27 27) u91 91),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u49 Z2496 49),(R (R Z7333 u16 16) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u87 Z969 87),(R Z5146 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1819 107),Z5774,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2665,(R (R Z7511 u64 64) u128 128),Z2665,Z2665⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1175 87),Z5302,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u8 Z2056 8),(R (R Z6747 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2847,(R (R Z7814 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4469 u27 27) u91 91),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u122 Z1342 122),(R Z5499 u22 22),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u109 Z2313 109),(R Z7108 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z750,(R Z5064 u78 78),Z750,Z750⟩,⟨(R u87 Z1607 87),(R (R Z5694 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2519 113),(R (R Z7364 u16 16) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3373⟩,⟨⟨Z1002,(R Z5174 u78 78),Z1002,Z1002⟩,⟨Z1866,Z5801,Z1866,Z1866⟩,⟨(R u49 Z2682 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1037 u92 92),Z5199,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1931 109),(R Z6262 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u102 Z2763 102),Z7673,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1195 87),Z5373,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2889⟩,⟨⟨Z495,(R (R Z4500 u27 27) u91 91),Z495,Z495⟩,⟨(R Z1491 u30 30),Z5612,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2339 45),(R (R Z7247 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5096 u22 22) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5715,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2576 49),Z7408,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1083 87),Z5246,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 Z1988 102),(R Z6454 u92 92),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2789,(R (R Z7726 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u102 Z283 102),Z4202,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u87 Z1234 87),(R Z5439 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2221 43),(R Z6920 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u122 Z2982 122)⟩,⟨⟨(R u76 Z593 76),Z4550,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1517,(R (R Z5657 u27 27) u91 91),Z1517,Z1517⟩,⟨(R Z2456 u64 64),(R Z7299 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3211⟩,⟨⟨Z930,(R (R (R Z5132 u27 27) u78 78) u91 91),Z930,Z930⟩,⟨(R u102 Z1769 102),Z5755,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2645,(R Z7455 u30 30),Z2645,Z2645⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1136,Z5267,Z1136,Z1136⟩,⟨Z2028,(R (R Z6672 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u87 Z2828 87),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4346 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1305,(R Z5460 u22 22),Z1305,Z1305⟩,⟨(R u43 Z2244 43),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u122 Z2998 122)⟩,⟨⟨(R u109 Z664 109),Z4696,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1571 u78 78),(R (R Z5675 u27 27) u91 91),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2507 113),(R Z7339 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩,⟨⟨Z990,(R Z5152 u78 78),Z990,Z990⟩,⟨Z1833,Z5778,Z1833,Z1833⟩,⟨Z2669,(R Z7526 u92 92),Z2669,Z2669⟩,Z3582⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨(R u87 Z1179 87),Z5310,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2066,Z6779,Z2066,Z2066⟩,⟨Z2856,Z7834,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4473 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 Z1352 122),(R Z5505 u22 22),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u109 Z2317 109),(R (R Z7117 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z756,(R Z5069 u78 78),Z756,Z756⟩,⟨Z1614,(R (R Z5698 u27 27) u91 91),Z1614,Z1614⟩,⟨(R u49 Z2525 49),(R Z7373 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3393⟩,⟨⟨Z1006,(R Z5178 u78 78),Z1006,Z1006⟩,⟨Z1873,Z5813,Z1873,Z1873⟩,⟨(R u49 Z2693 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5207,Z1042,Z1042⟩,⟨(R u102 Z1973 102),Z6296,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2770 102),Z7678,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4124 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1199 87),Z5378,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2155,(R (R Z6862 u64 64) u128 128),Z2155,Z2155⟩,(R u49 Z2908 49)⟩,⟨⟨Z505,(R (R Z4504 u27 27) u91 91),Z505,Z505⟩,⟨Z1495,Z5616,Z1495,Z1495⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7259 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z883,(R Z5116 u78 78),Z883,Z883⟩,⟨(R (R Z1677 u92 92) u128 128),Z5735,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2603 113),Z7428,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1124,(R (R Z5251 u27 27) u91 91),Z1124,Z1124⟩,⟨(R u102 Z1992 102),(R (R Z6532 u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R Z2809 u23 23),(R (R Z7736 u30 30) u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z302 8),Z4220,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1242,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1242,Z1242⟩,⟨(R u43 Z2225 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u122 Z2986 122)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4566,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z1549,(R (R Z5661 u27 27) u91 91),Z1549,Z1549⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7311 u16 16) u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨Z934,(R (R (R Z5136 u27 27) u78 78) u91 91),Z934,Z934⟩,⟨(R u102 Z1775 102),Z5759,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2650,(R (R Z7473 u64 64) u128 128),Z2650,Z2650⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z5273,Z1140,Z1140⟩,⟨Z2043,Z6719,Z2043,Z2043⟩,⟨(R u87 Z2832 87),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z360 8),Z4426,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1310,(R Z5477 u22 22),Z1310,Z1310⟩,⟨(R u43 Z2250 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4712,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1582,(R (R Z5679 u27 27) u91 91),Z1582,Z1582⟩,⟨(R u113 Z2511 113),(R Z7345 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3325⟩,⟨⟨Z994,(R Z5156 u78 78),Z994,Z994⟩,⟨Z1850,Z5782,Z1850,Z1850⟩,⟨Z2673,(R Z7532 u30 30),Z2673,Z2673⟩,Z3589⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3866,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1183 87),(R (R Z5352 u27 27) u91 91),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u102 Z2076 102),(R (R Z6792 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R Z2865 u64 64),(R (R Z7841 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4480 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,(R (R Z5589 u27 27) u91 91),Z1426,Z1426⟩,⟨(R u109 Z2322 109),(R Z7139 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z774,(R (R (R Z5076 u27 27) u78 78) u91 91),Z774,Z774⟩,⟨Z1630,(R (R Z5702 u27 27) u91 91),Z1630,Z1630⟩,⟨(R u49 Z2532 49),(R Z7389 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3399⟩,⟨⟨Z1015,(R Z5184 u78 78),Z1015,Z1015⟩,⟨Z1882,Z5856,Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z7637,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1068 u23 23),(R Z5212 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u102 Z1980 102),(R (R Z6346 u64 64) u128 128),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2775,(R (R Z7684 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1219,Z5389,Z1219,Z1219⟩,⟨(R u122 Z2200 122),(R Z6885 u16 16),(R u122 Z2200 122),(R u122 Z2200 122)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u43 Z530 43),(R (R Z4508 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1505,Z5637,Z1505,Z1505⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7282 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z907,(R Z5122 u78 78),Z907,Z907⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5744,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R (R Z5255 u27 27) u91 91),Z1128,Z1128⟩,⟨Z1996,(R Z6570 u30 30),Z1996,Z1996⟩,⟨(R u87 Z2817 87),(R Z7755 u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z340 87),Z4252,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1275 u27 27),(R (R (R Z5449 u22 22) u27 27) u91 91),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2235 107),(R Z6973 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u122 Z2990 122)⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨Z1556,(R (R Z5666 u27 27) u91 91),Z1556,Z1556⟩,⟨(R (R Z2486 u108 108) u128 128),(R Z7324 u16 16),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3250⟩,⟨⟨(R Z959 u23 23),(R Z5141 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1793 43),Z5770,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2661,(R Z7502 u92 92),Z2661,Z2661⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1144,Z5281,Z1144,Z1144⟩,⟨Z2048,(R Z6732 u16 16),Z2048,Z2048⟩,⟨Z2841,(R Z7791 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z369 8),Z4450,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1330 u30 30) u58 58),(R Z5491 u22 22),(R (R Z1330 u30 30) u58 58),(R (R Z1330 u30 30) u58 58)⟩,⟨(R u45 Z2309 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z746 u16 16),(R Z5057 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1600 87),(R (R Z5690 u27 27) u91 91),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2515 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3343⟩,⟨⟨Z998,(R Z5163 u78 78),Z998,Z998⟩,⟨Z1859,Z5786,Z1859,Z1859⟩,⟨Z2677,(R (R Z7556 u64 64) u128 128),Z2677,Z2677⟩,Z3609⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3875,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u87 Z1187 87),(R (R Z5357 u27 27) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2081,(R (R Z6805 u64 64) u128 128),Z2081,Z2081⟩,⟨Z2870,(R (R Z7850 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z466,(R (R Z4492 u27 27) u91 91),Z466,Z466⟩,⟨(R (R Z1436 u12 12) u27 27),(R (R Z5594 u27 27) u91 91),(R (R Z1436 u12 12) u27 27),(R (R Z1436 u12 12) u27 27)⟩,⟨(R u109 Z2326 109),(R (R Z7166 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u76 Z810 76),(R Z5081 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5706 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3428⟩,⟨⟨Z1021,(R Z5188 u78 78),Z1021,Z1021⟩,⟨(R Z1888 u108 108),Z5863,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2725 113),(R Z7647 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3670,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,(R (R Z5196 u27 27) u91 91),Z1031,Z1031⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z6108 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R (R Z2759 u22 22) u38 38),(R Z7657 u30 30),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1192 87),(R (R Z5362 u27 27) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2092,(R (R Z6828 u64 64) u128 128),Z2092,Z2092⟩,Z2885⟩,⟨⟨(R Z483 u12 12),(R (R Z4497 u27 27) u91 91),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1477,Z5607,Z1477,Z1477⟩,⟨(R u45 Z2333 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5086 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,Z5712,Z1659,Z1659⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7405,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z5235 u27 27) u91 91),Z1077,Z1077⟩,⟨(R u102 Z1985 102),(R (R Z6398 u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u102 Z2780 102),(R Z7700 u30 30),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4172 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u87 Z1229 87),(R Z5432 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2214 43),Z6895,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u122 Z2976 122)⟩,⟨⟨(R u107 Z551 107),Z4514,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1514,(R (R Z5653 u27 27) u91 91),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7296 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u122 Z3202 122)⟩,⟨⟨Z923,(R (R (R Z5128 u27 27) u78 78) u91 91),Z923,Z923⟩,⟨Z1755,Z5751,Z1755,Z1755⟩,⟨Z2628,(R Z7450 u92 92),Z2628,Z2628⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z5264,Z1133,Z1133⟩,⟨Z2020,(R (R Z6628 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u87 Z2822 87),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z345 87),(R (R (R Z4322 u22 22) u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1299,(R Z5455 u22 22),Z1299,Z1299⟩,⟨(R u107 Z2240 107),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u122 Z2995 122)⟩,⟨⟨(R u109 Z659 109),Z4676,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1568 u78 78),(R (R Z5671 u27 27) u91 91),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u49 Z2499 49),(R (R Z7334 u16 16) u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u87 Z981 87),(R Z5147 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1827 107),Z5775,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2666,(R Z7513 u30 30),Z2666,Z2666⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1176 87),Z5307,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2057,(R Z6767 u16 16),Z2057,Z2057⟩,⟨Z2850,(R (R Z7826 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4470 u27 27) u91 91),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u122 Z1343 122),(R Z5500 u22 22),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u109 Z2314 109),(R Z7109 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z751,(R Z5066 u78 78),Z751,Z751⟩,⟨Z1608,(R (R Z5695 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u113 Z2520 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3375⟩,⟨⟨Z1003,(R Z5175 u78 78),Z1003,Z1003⟩,⟨Z1867,Z5803,Z1867,Z1867⟩,⟨(R u49 Z2686 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,Z5204,Z1038,Z1038⟩,⟨(R u109 Z1936 109),(R Z6264 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2764,Z7674,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3884,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1196 87),Z5375,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6850 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u76 Z499 76),(R (R Z4501 u27 27) u91 91),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1492,Z5613,Z1492,Z1492⟩,⟨(R u109 Z2356 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5098 u22 22) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5716,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2579 49),(R (R Z7410 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R (R Z5247 u27 27) u91 91),Z1093,Z1093⟩,⟨(R u102 Z1989 102),(R Z6456 u92 92),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2790,(R (R Z7731 u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4206 u27 27) u91 91),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u87 Z1236 87),(R Z5440 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2222 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u122 Z2983 122)⟩,⟨⟨(R u76 Z596 76),Z4552,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1518,(R (R Z5658 u27 27) u91 91),Z1518,Z1518⟩,⟨(R Z2457 u16 16),(R Z7302 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3226⟩,⟨⟨Z931,(R (R (R Z5133 u27 27) u78 78) u91 91),Z931,Z931⟩,⟨(R u102 Z1770 102),Z5756,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2646,(R Z7456 u30 30),Z2646,Z2646⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1137,Z5268,Z1137,Z1137⟩,⟨Z2029,(R (R Z6708 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u87 Z2829 87),(R Z7782 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4368 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1306 u91 91),(R Z5461 u22 22),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2245 43),Z7010,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2999⟩,⟨⟨(R Z665 u78 78),Z4700,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1572,(R (R Z5676 u27 27) u91 91),Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R Z7340 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3319⟩,⟨⟨Z991,(R Z5153 u78 78),Z991,Z991⟩,⟨Z1837,Z5779,Z1837,Z1837⟩,⟨Z2670,(R Z7527 u92 92),Z2670,Z2670⟩,Z3583⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u87 Z1180 87),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2067 8),Z6781,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2859,(R (R Z7836 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4474 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 Z1353 122),(R Z5507 u22 22),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u109 Z2319 109),(R Z7129 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u122 Z3080 122)⟩,⟨⟨Z758,(R Z5070 u78 78),Z758,Z758⟩,⟨(R u87 Z1618 87),(R (R Z5699 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2526 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3394⟩,⟨⟨Z1007,(R Z5181 u78 78),Z1007,Z1007⟩,⟨Z1875,Z5844,Z1875,Z1875⟩,⟨(R u49 Z2694 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5209 u22 22),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u102 Z1975 102),Z6304,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2772 102),Z7679,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1200 87),Z5379,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2176 u58 58),Z6869,(R Z2176 u58 58),(R Z2176 u58 58)⟩,(R u122 (R u113 Z2921 113) 122)⟩,⟨⟨(R Z510 u78 78),(R (R Z4505 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1497,Z5624,Z1497,Z1497⟩,⟨(R u109 Z2361 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3153⟩,⟨⟨(R Z904 u22 22),(R Z5117 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5737,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),Z7429,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1125,(R (R Z5252 u27 27) u91 91),Z1125,Z1125⟩,⟨(R u102 Z1993 102),(R Z6546 u92 92),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R Z2810 u23 23),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z305 8),Z4240,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1245,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1245,Z1245⟩,⟨(R u107 Z2232 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u122 Z2987 122)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4573,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1550,(R (R Z5662 u27 27) u91 91),Z1550,Z1550⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7315 u16 16),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R Z3236 u64 64)⟩,⟨⟨Z936,(R (R (R Z5137 u27 27) u78 78) u91 91),Z936,Z936⟩,⟨Z1781,Z5760,Z1781,Z1781⟩,⟨Z2651,(R (R Z7478 u64 64) u128 128),Z2651,Z2651⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z5275,Z1141,Z1141⟩,⟨Z2044,(R Z6722 u30 30),Z2044,Z2044⟩,⟨(R u87 Z2833 87),(R Z7787 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z363 8),Z4430,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1315,(R Z5478 u22 22),Z1315,Z1315⟩,⟨(R u45 Z2299 45),(R Z7056 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4716,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1588,(R (R Z5687 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u113 Z2512 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3326⟩,⟨⟨Z995,(R Z5160 u78 78),Z995,Z995⟩,⟨Z1853,Z5783,Z1853,Z1853⟩,⟨Z2674,(R Z7533 u30 30),Z2674,Z2674⟩,Z3591⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3868,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1184 87),(R (R Z5353 u27 27) u91 91),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z2077 102),Z6794,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R Z2866 u64 64),Z7843,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4486 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1428,(R (R Z5591 u27 27) u91 91),Z1428,Z1428⟩,⟨(R u109 Z2323 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z775,(R Z5077 u78 78),Z775,Z775⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5703 u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2549 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3415⟩,⟨⟨Z1016,(R Z5185 u78 78),Z1016,Z1016⟩,⟨(R Z1884 u108 108),Z5858,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2718 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1070 87),(R Z5216 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u102 Z1981 102),(R (R Z6348 u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u102 Z2776 102),(R (R Z7686 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u8 Z1220 8),Z5408,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u122 Z2201 122),Z6889,(R u122 Z2201 122),(R u122 Z2201 122)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z533 u12 12) u27 27),(R (R Z4509 u27 27) u91 91),(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,⟨Z1506,Z5646,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7286 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z908 u22 22),(R Z5123 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5746,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R Z5256 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2006,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2006,Z2006⟩,⟨Z2818,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z341,(R (R Z4266 u27 27) u91 91),Z341,Z341⟩,⟨(R Z1278 u27 27),(R (R (R Z5450 u22 22) u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2236 107),Z6974,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u122 Z2991 122)⟩,⟨⟨(R u45 Z622 45),Z4586,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1558,(R (R Z5667 u27 27) u91 91),Z1558,Z1558⟩,⟨(R u49 Z2490 49),(R Z7326 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3252⟩,⟨⟨(R Z960 u27 27),(R Z5143 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u43 Z1801 43),Z5771,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2662,(R Z7503 u30 30),Z2662,Z2662⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,Z5282,Z1145,Z1145⟩,⟨Z2049,Z6736,Z2049,Z2049⟩,⟨Z2843,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z372 8),Z4452,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1339,(R Z5495 u22 22),Z1339,Z1339⟩,⟨(R u45 Z2310 45),Z7070,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1601,(R (R Z5691 u27 27) u91 91),Z1601,Z1601⟩,⟨(R u113 Z2516 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3345⟩,⟨⟨Z999,(R Z5164 u78 78),Z999,Z999⟩,⟨Z1860,Z5787,Z1860,Z1860⟩,⟨Z2678,(R (R Z7560 u64 64) u128 128),Z2678,Z2678⟩,Z3611⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3876,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1188 87),(R (R Z5358 u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2083,(R Z6819 u92 92),Z2083,Z2083⟩,Z2872⟩,⟨⟨Z477,(R (R Z4493 u27 27) u91 91),Z477,Z477⟩,⟨(R (R Z1437 u12 12) u27 27),(R (R Z5595 u27 27) u91 91),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u109 Z2327 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z813,(R Z5082 u78 78),Z813,Z813⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5707 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u122 (R u113 Z2553 113) 122),Z7399,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3451⟩,⟨⟨Z1022,(R Z5189 u78 78),Z1022,Z1022⟩,⟨(R Z1889 u108 108),Z5865,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2731,(R Z7648 u92 92),Z2731,Z2731⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1034,Z5197,Z1034,Z1034⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z6232 u64 64) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R (R Z2760 u22 22) u38 38),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R Z2760 u22 22) u38 38),(R (R Z2760 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1193 87),Z5363,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2100 u72 72),(R (R Z6839 u30 30) u92 92),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u76 Z488 76),(R (R Z4498 u27 27) u91 91),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1489 u30 30),Z5608,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2335 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5087 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1665,Z5713,Z1665,Z1665⟩,⟨(R u113 Z2558 113),Z7406,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z1078,Z5236,Z1078,Z1078⟩,⟨(R u102 Z1986 102),(R (R Z6446 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2782,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u8 Z258 8),(R Z4174 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u87 Z1231 87),(R Z5434 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2217 43),(R (R Z6900 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u122 Z2978 122)⟩,⟨⟨(R u107 Z556 107),Z4516,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1515,(R (R Z5654 u27 27) u91 91),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7297 u16 16) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u122 Z3203 122)⟩,⟨⟨Z926,(R (R (R Z5129 u27 27) u78 78) u91 91),Z926,Z926⟩,⟨(R Z1756 u38 38),Z5752,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2633,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2633,Z2633⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,Z5265,Z1134,Z1134⟩,⟨Z2021,Z6654,Z2021,Z2021⟩,⟨(R u87 Z2823 87),(R Z7770 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1302 u91 91),(R Z5458 u22 22),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z7003 u30 30),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R u122 Z2996 122)⟩,⟨⟨(R u109 Z660 109),Z4678,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1569 u78 78),(R (R Z5673 u27 27) u91 91),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2505 49),(R Z7337 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3263⟩,⟨⟨(R Z986 u91 91),(R Z5150 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u107 Z1828 107),Z5776,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2667,(R (R Z7522 u30 30) u92 92),Z2667,Z2667⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1177 87),Z5308,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u8 Z2058 8),(R Z6773 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2852,(R (R Z7829 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4471 u27 27) u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1350,(R Z5502 u22 22),Z1350,Z1350⟩,⟨(R u109 Z2315 109),Z7110,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z752,(R Z5067 u78 78),Z752,Z752⟩,⟨(R u87 Z1612 87),(R (R Z5696 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2521 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3378⟩,⟨⟨Z1004,(R Z5176 u78 78),Z1004,Z1004⟩,⟨Z1869,Z5810,Z1869,Z1869⟩,⟨(R u49 Z2687 49),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u92 92),Z5205,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z1970 102),(R Z6270 u16 16),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2768 102),Z7675,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1197 87),Z5376,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u76 Z500 76),(R (R Z4502 u27 27) u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1493,Z5614,Z1493,Z1493⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5101 u22 22) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1675 u128 128),Z5718,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2588 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1122,(R (R Z5248 u27 27) u91 91),Z1122,Z1122⟩,⟨(R u102 Z1990 102),(R (R Z6492 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2795,(R (R Z7733 u30 30) u92 92),Z2795,Z2795⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4208 u27 27) u91 91),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1238,(R Z5442 u22 22),Z1238,Z1238⟩,⟨(R u43 Z2223 43),(R Z6926 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u122 Z2984 122)⟩,⟨⟨(R u76 Z602 76),Z4553,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1546,(R (R Z5659 u27 27) u91 91),Z1546,Z1546⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨Z932,(R (R (R Z5134 u27 27) u78 78) u91 91),Z932,Z932⟩,⟨Z1772,Z5757,Z1772,Z1772⟩,⟨Z2647,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2647,Z2647⟩,Z3519⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨Z1138,Z5270,Z1138,Z1138⟩,⟨Z2032,Z6713,Z2032,Z2032⟩,⟨Z2830,(R Z7783 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4422 u27 27) u91 91),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1307,(R Z5463 u22 22),Z1307,Z1307⟩,⟨(R u43 Z2247 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3002 43)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4704,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1575,(R (R Z5677 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u113 Z2509 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3321⟩,⟨⟨Z992,(R Z5154 u78 78),Z992,Z992⟩,⟨Z1840,Z5780,Z1840,Z1840⟩,⟨Z2671,(R Z7528 u92 92),Z2671,Z2671⟩,Z3585⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3863,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1181 87),(R (R Z5340 u27 27) u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u8 Z2068 8),(R Z6783 u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2861 u64 64),Z7837,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4476 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u92 92),(R (R Z5587 u27 27) u91 91),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2320 109),(R Z7131 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨Z772,(R Z5071 u78 78),Z772,Z772⟩,⟨(R Z1621 u91 91),(R (R Z5700 u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2528 49),(R Z7385 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3395⟩,⟨⟨Z1008,(R Z5182 u78 78),Z1008,Z1008⟩,⟨Z1876,Z5846,Z1876,Z1876⟩,⟨(R u49 Z2700 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5210 u22 22) u27 27) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u102 Z1976 102),(R Z6312 u92 92),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2773,(R (R Z7681 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z231 65),(R Z4128 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,Z5380,Z1201,Z1201⟩,⟨(R Z2178 u58 58),(R (R Z6873 u64 64) u128 128),(R Z2178 u58 58),(R Z2178 u58 58)⟩,(R u122 (R u113 Z2924 113) 122)⟩,⟨⟨Z512,(R (R Z4506 u27 27) u91 91),Z512,Z512⟩,⟨Z1498,Z5634,Z1498,Z1498⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7271 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3158⟩,⟨⟨(R Z905 u22 22),(R Z5118 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5738,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1126,(R (R Z5253 u27 27) u91 91),Z1126,Z1126⟩,⟨(R u102 Z1994 102),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2815,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z307 8),Z4248,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1253 u72 72),(R (R (R Z5447 u22 22) u27 27) u91 91),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2233 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u122 Z2988 122)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4574,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z1552,(R (R Z5663 u27 27) u91 91),Z1552,Z1552⟩,⟨(R Z2483 u108 108),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3237⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5138 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1784,Z5768,Z1784,Z1784⟩,⟨Z2659,(R (R Z7482 u64 64) u128 128),Z2659,Z2659⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1142,Z5276,Z1142,Z1142⟩,⟨Z2046,Z6723,Z2046,Z2046⟩,⟨Z2834,(R Z7788 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z365 8),Z4442,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1321,(R Z5480 u22 22),Z1321,Z1321⟩,⟨(R u45 Z2300 45),(R Z7060 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4720,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5688 u27 27) u91 91),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2513 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3328⟩,⟨⟨Z996,(R Z5161 u78 78),Z996,Z996⟩,⟨Z1856,Z5784,Z1856,Z1856⟩,⟨Z2675,(R Z7534 u30 30),Z2675,Z2675⟩,Z3595⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3873,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1185 87),(R (R Z5354 u27 27) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z2078 102),(R Z6796 u92 92),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2867,(R (R Z7845 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z455,(R (R Z4488 u27 27) u91 91),Z455,Z455⟩,⟨Z1431,(R (R Z5592 u27 27) u91 91),Z1431,Z1431⟩,⟨(R u109 Z2324 109),Z7146,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z776,(R Z5078 u78 78),Z776,Z776⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5704 u27 27) u91 91),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7392 u16 16),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3417⟩,⟨⟨Z1018,(R Z5186 u78 78),Z1018,Z1018⟩,⟨(R Z1885 u108 108),Z5859,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7643 u30 30) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1071 87),(R Z5218 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u102 Z1982 102),Z6356,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u102 Z2777 102),(R (R Z7688 u30 30) u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1221 8),Z5409,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2203 u108 108),(R Z6891 u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4510 u27 27) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1507,Z5647,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7289 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z920,(R Z5125 u78 78),Z920,Z920⟩,⟨Z1731,Z5747,Z1731,Z1731⟩,⟨(R u113 Z2616 113),(R Z7447 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1130,(R (R Z5257 u27 27) u91 91),Z1130,Z1130⟩,⟨Z2012,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2012,Z2012⟩,⟨Z2819,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4268 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1286,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1286,Z1286⟩,⟨(R u107 Z2237 107),Z6976,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u122 Z2992 122)⟩,⟨⟨(R u45 Z628 45),Z4588,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1560,(R (R Z5668 u27 27) u91 91),Z1560,Z1560⟩,⟨(R u49 Z2491 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5144 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u107 Z1815 107),Z5772,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2663,Z7506,Z2663,Z2663⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z5283,Z1146,Z1146⟩,⟨Z2054,(R Z6739 u30 30),Z2054,Z2054⟩,⟨Z2844,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4466,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u122 Z1340 122),(R Z5496 u22 22),(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u45 Z2311 45),Z7087,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3047 u91 91)⟩,⟨⟨(R Z748 u16 16),(R Z5062 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1602,(R (R Z5692 u27 27) u91 91),Z1602,Z1602⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3359⟩,⟨⟨Z1000,(R Z5172 u78 78),Z1000,Z1000⟩,⟨Z1862,Z5788,Z1862,Z1862⟩,⟨Z2679,(R (R Z7563 u64 64) u128 128),Z2679,Z2679⟩,Z3613⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3877,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1189 87),(R (R Z5359 u27 27) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u102 Z2086 102),(R Z6820 u30 30),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2873⟩,⟨⟨Z478,(R (R Z4494 u27 27) u91 91),Z478,Z478⟩,⟨(R (R Z1438 u12 12) u27 27),(R (R Z5596 u27 27) u91 91),(R (R Z1438 u12 12) u27 27),(R (R Z1438 u12 12) u27 27)⟩,⟨(R u109 Z2328 109),(R (R Z7179 u16 16) u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u76 Z822 76),(R Z5083 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5708,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),Z7400,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3452⟩,⟨⟨Z1025,(R Z5190 u78 78),Z1025,Z1025⟩,⟨Z1890,Z5868,Z1890,Z1890⟩,⟨Z2734,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2734,Z2734⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36095 ok36095)
