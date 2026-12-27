import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36928 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 140753326932028) (lf 77978150488493595035746308)) (node (lf 16174686381) (lf 1080963977670688822) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 1044951121959649300) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 1153029266142167052) (lf 17114718415) (lf 17114718415))) (node (node (lf 5167489029) (lf 1144021518340046878) (lf 5167489029) (lf 5167489029)) (node (lf 8254906429) (lf 7822338321638029361206) (lf 8254906429) (lf 8254906429)) (node (lf 5973385289) (lf 1099000916034355242) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 1071950180540858410) (lf 16980549861) (lf 16980549861))) (node (node (lf 153935386165268) (lf 954873085252239432) (lf 153935386165268) (lf 153935386165268)) (node (lf 97926681115941660810297348) (lf 9371864833728054919240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 140751650029648) (lf 1876163) (lf 1876163)) (node (lf 140204578824383) (lf 792723698397610020) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3288653861) (lf 954857689606422558) (lf 3288653861) (lf 3288653861)) (node (lf 42336231399437) (lf 1135039055815114848) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 1062942979675488298) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 828759092486406192) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 8707908152260916215888) (lf 2483134469)) (node (lf 12416491669) (lf 1080973873275338824) (lf 12416491669) (lf 12416491669)) (node (lf 679955) (lf 122608298491966) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 792711603769704462) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961593097067773902854) (lf 131952938975299) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 69823350956063) (lf 1135007169977778230) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 1099000916437008432) (lf 1007691) (lf 1007691)) (node (lf 1144050111280365750) (lf 855781796473192498) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10403094669) (lf 112163273244748) (lf 10403094669) (lf 10403094669)) (node (lf 6912860231) (lf 9298239987019668127816) (lf 6912860231) (lf 6912860231)) (node (lf 7852630117) (lf 828739306377379852) (lf 7852630117) (lf 7852630117)) (node (lf 141304157569216) (lf 8560226089090658467876) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 1053936882281627786) (lf 7527136360068471586846) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871693) (lf 116009886351402) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788193594314408036) (lf 882806691161735224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 8707800048277673082928) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 116559776055380) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 1004396186532397094) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314385) (lf 1153035863748902932) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1225023082331226124) (lf 100066497658934) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1581121) (lf 7600977398250670227520) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 950367285863284792) (lf 1663131) (lf 1663131)) (node (lf 17114833147) (lf 936853186835775550) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 1080980471888609364) (lf 88521357615247) (lf 88521357615247)) (node (lf 110514274869385) (lf 1080976068271931468) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 93469226893354) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293453) (lf 8560118003799113007142) (lf 3293453) (lf 3293453))) (node (node (lf 11879669927) (lf 7822338308443889827870) (lf 11879669927) (lf 11879669927)) (node (lf 44535523139655) (lf 114358336872528) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590605) (lf 140750642806852) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457359) (lf 8560226096787239862322) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13422895236) (lf 954849988058832926) (lf 13422895236) (lf 13422895236)) (node (lf 1515577) (lf 7527136373262611120182) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 1004399485335765034) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 801732003874881574) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220741) (lf 105564055797824) (lf 1220741) (lf 1220741)) (node (lf 141300197630113) (lf 9371900858127027437632) (lf 141300197630113) (lf 141300197630113)) (node (lf 1826911) (lf 17181597756) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 140753058922600) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1351843) (lf 1135039058432458864) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 1080977168320561230) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121032805) (lf 90169080774692) (lf 8121032805) (lf 8121032805)) (node (lf 3359007) (lf 1153022671085568042) (lf 3359007) (lf 3359007))) (node (node (lf 12819161231) (lf 1080950779504492574) (lf 12819161231) (lf 12819161231)) (node (lf 44535523156041) (lf 1044951121422778380) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503521126143666995278) (lf 792721504743063564) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3490145) (lf 1153052358839484472) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 8560226103384309628990) (lf 1335429)) (node (lf 1466419) (lf 900825490133680192) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 116009618112550) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 1153052355886694412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552835723) (lf 105564660326464) (lf 112711552835723) (lf 112711552835723)) (node (lf 8254890027) (lf 9298077847537477845046) (lf 8254890027) (lf 8254890027)) (node (lf 8120967257) (lf 950360688256548912) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 828759099197292592) (lf 2023543) (lf 2023543))) (node (node (lf 153937533927446) (lf 109962102505544) (lf 153937533927446) (lf 153937533927446)) (node (lf 112713432342661) (lf 927851482454802504) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1099005866588143720) (lf 1892547) (lf 1892547)) (node (lf 9445881521099197104318) (lf 1153018272636338212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7046832167) (lf 1135001674701570078) (lf 7046832167) (lf 7046832167)) (node (lf 59929625468997) (lf 1144052852273938528) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846266603) (lf 96766150541360) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 8707691961886615994416) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 1153051260938453072) (lf 4630814725)) (node (lf 101167016476820) (lf 954875282731991116) (lf 101167016476820) (lf 101167016476820)) (node (lf 1728659) (lf 1004393987374891044) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 1153022669206519822) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671480967) (lf 11543707715) (lf 10671480967) (lf 10671480967)) (node (lf 69823216672799) (lf 9372026953419035902006) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827037) (lf 1004403883919212594) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164280) (lf 140749435043890) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832279693) (lf 1144026468625399884) (lf 14832279693) (lf 14832279693)) (node (lf 15503843527) (lf 9372081006510169096264) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 87970460794894) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 1153049058962374692) (lf 3252619) (lf 3252619))) (node (node (lf 95119232770189) (lf 8855301933377975222302) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 116010423222322) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091627) (lf 1071957875511640120) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342661) (lf 8781695110963702595632) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 94568940027934) (lf 11208302727) (lf 11208302727)) (node (lf 101717107859607) (lf 1144030865128407124) (lf 101717107859607) (lf 101717107859607)) (node (lf 729159) (lf 1004403883113906214) (lf 729159) (lf 729159)) (node (lf 9445818464107210014896) (lf 792723705108496420) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3422724115) (lf 100066497855542) (lf 3422724115) (lf 3422724115)) (node (lf 1441187619047702584) (lf 918839885153534016) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 1098994319904112696) (lf 6510321749) (lf 6510321749)) (node (lf 17114816747) (lf 936856485370658884) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014031999119) (lf 1144030866671910996) (lf 105014031999119) (lf 105014031999119)) (node (lf 119311039013061) (lf 1080976068808933452) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 10738532412) (lf 7449927719) (lf 7449927719)) (node (lf 3440913) (lf 140748628918310) (lf 3440913) (lf 3440913))) (node (node (lf 12819243175) (lf 9298077834343338311710) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 134154579673204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 1098992667415445584) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391829) (lf 1062950674377441336) (lf 3391829) (lf 3391829)))) (node (node (node (lf 5033517067) (lf 1080950779503992862) (lf 5033517067) (lf 5033517067)) (node (lf 466999) (lf 8855301946572114755638) (lf 466999) (lf 466999)) (node (lf 1728711) (lf 1004403883382341674) (lf 1728711) (lf 1728711)) (node (lf 68727329415253) (lf 936839992696242214) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 1080969471201927232) (lf 1237015) (lf 1237015)) (node (lf 1153027620231053472) (lf 1144019866924875840) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 778271) (lf 1062972120357503038) (lf 778271) (lf 778271)) (node (lf 14093884496544902529118) (lf 140753864228980) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 1144046259834699888) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 8121032777) (lf 140748495323172) (lf 8121032777) (lf 8121032777)) (node (lf 3490079) (lf 8560145027595900534826) (lf 3490079) (lf 3490079))) (node (node (lf 855780697633505422) (lf 1080950780041494558) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412361) (lf 1004392886386851854) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 140748226920460) (lf 140203907735783) (lf 140203907735783)) (node (lf 3195235) (lf 140750239547452) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335431) (lf 3228021) (lf 1153049060707205182) (lf 1335431)) (node (lf 133602945163411) (lf 105564659777600) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080978823360118984) (lf 116010289201200) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856716849) (lf 792721504877281294) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13758734477) (lf 112163273670732) (lf 13758734477) (lf 13758734477)) (node (lf 8389140541) (lf 927841586850152502) (lf 8389140541) (lf 8389140541)) (node (lf 991321) (lf 950363986791481392) (lf 991321) (lf 991321)) (node (lf 8523800691) (lf 936845490254381104) (lf 8523800691) (lf 8523800691))) (node (node (lf 221195) (lf 1144024269602144328) (lf 221195) (lf 221195)) (node (lf 125907840311429) (lf 8855392028460266979400) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 140753327775852) (lf 1925283) (lf 1925283)) (node (lf 141304359002305) (lf 7010591500505180471332) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7046897701) (lf 7527091324072197799966) (lf 7046897701) (lf 7046897701)) (node (lf 100344237589254090412032012) (lf 1144052852273938552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 140749300629552) (lf 16040943819) (lf 16040943819)) (node (lf 3277117) (lf 1044931877553012784) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 1153052362060709992) (lf 13221568645)) (node (lf 134152767963284) (lf 1135019267827138636) (lf 134152767963284) (lf 134152767963284)) (node (lf 102762974726248130400632900) (lf 116009483075620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363505) (lf 1153025967741452302) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 927828394254614662) (lf 139651064365182) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953575583) (lf 7527172407557188288576) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 950373882530496562) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 1044936279357980728) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 120957017735308) (lf 113257751363619) (lf 120957017735308) (lf 120957017735308)) (node (lf 57729796874309) (lf 927853681478058060) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 828740405889007630) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 6789194543922755797030) (lf 3318163) (lf 3318163))) (node (node (lf 130304007577765) (lf 7527172388865490616350) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 101164197339192) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 127552476479548) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457353) (lf 1153052358302613552) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355835527) (lf 864780749256523806) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418983) (lf 139649520484448) (lf 135801968418983) (lf 135801968418983)) (node (lf 974931) (lf 950367284655325222) (lf 974931) (lf 974931)) (node (lf 9445818463007429755056) (lf 882795697656070180) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12013756563) (lf 1144021519950659638) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389105) (lf 927847082797678656) (lf 106115691389105) (lf 106115691389105)) (node (lf 8389369941) (lf 116011630624828) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 140750643003460) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8191210140627843072142) (lf 13087211616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502109321) (lf 1144026463994839116) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 127554087354472) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 8781587019075087368230) (lf 3277077) (lf 3277077))) (node (node (lf 16040583345) (lf 8855364983772758523934) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967695) (lf 950352989259120652) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007367613317292) (lf 140753058725992) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3391835) (lf 8707746009480191049784) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624254603) (lf 86869471944734) (lf 13624254603) (lf 13624254603)) (node (lf 8120705081) (lf 7527172402059630149686) (lf 8120705081) (lf 8120705081)) (node (lf 2023647) (lf 950367284923760682) (lf 2023647) (lf 2023647)) (node (lf 13724936103172250681444) (lf 140748629737510) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 450583) (lf 1135014321366990912) (lf 450583) (lf 450583)) (node (lf 1614019) (lf 1135012667536113728) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1044951125180874820) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 7010510435711887654948) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026915284114751620) (lf 139646433427523) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772262603) (lf 1144030862041153620) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 91268592402470) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260709) (lf 8560226092389193351210) (lf 3260709) (lf 3260709))) (node (node (lf 1071961176731336846) (lf 1144001175227400222) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510223439) (lf 116008006680590) (lf 6510223439) (lf 6510223439)) (node (lf 17114734831) (lf 1153018271025725452) (lf 17114734831) (lf 17114734831)) (node (lf 3211625) (lf 1062963868517138492) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1153049061109858372) (lf 1597579)) (node (lf 16443187379) (lf 1144019870012129344) (lf 16443187379) (lf 16443187379)) (node (lf 131955422773448) (lf 122607895838776) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129454063665) (lf 855771899660582926) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080497671) (lf 11544060000) (lf 2080497671) (lf 2080497671)) (node (lf 4362592287) (lf 954863184614424630) (lf 4362592287) (lf 4362592287)) (node (lf 1007709) (lf 1062965522348212272) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 1098975076840013872) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579283) (lf 112161125564492) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 109959216627784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 87970326577164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157564759124345024) (lf 1062939679261163556) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1400875) (lf 819742001653530654) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 14966587528) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 1098976174741028914) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 8560145030894435418160) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407855638) (lf 1080977171810222158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 1062972118612672548) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856689) (lf 140748226986004) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219405) (lf 918841538581725238) (lf 5436219405) (lf 5436219405)) (node (lf 17114325175) (lf 8855337980866691924032) (lf 17114325175) (lf 17114325175)) (node (lf 1728715) (lf 1098994319501459506) (lf 1728715) (lf 1728715)) (node (lf 8523833451) (lf 114359947362364) (lf 8523833451) (lf 8523833451))) (node (node (lf 10551960965571011592206) (lf 1135020368882270286) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12101532535098593321030) (lf 8855392030659290234956) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15906676901) (lf 828743704423890964) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8560081975002093977638) (lf 3547567) (lf 3547567))) (node (node (lf 1062946280693907620) (lf 8855337962174994251806) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 122608298295358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 936853185225162814) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457357) (lf 140749434224690) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9195012228) (lf 918841536971112478) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651925142) (lf 138550008840312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 1098994318696153126) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 1071946882005975076) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704425477) (lf 918841539252813888) (lf 5704425477) (lf 5704425477)) (node (lf 141300197744801) (lf 9371873836529263165504) (lf 141300197744801) (lf 141300197744801)) (node (lf 1810645) (lf 129756532932668) (lf 1810645) (lf 1810645)) (node (lf 141304224719085) (lf 1098992669026058320) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 139651063988320) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 1080977167783559246) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 17181180040) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 7674638261661448142890) (lf 3424537) (lf 3424537))) (node (node (lf 16040419495) (lf 8855392005370522796062) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297806) (lf 1004403881369075724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 6789041407241773760524) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375457) (lf 1153035866164822072) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624500363) (lf 1134993975837745182) (lf 13624500363) (lf 13624500363)) (node (lf 12886417590) (lf 8855337975369133785142) (lf 12886417590) (lf 12886417590)) (node (lf 2023575) (lf 1062965521945559082) (lf 2023575) (lf 2023575)) (node (lf 139104664576213) (lf 93469226270762) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 918844288233209928) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 918844281589432392) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 140751649931332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953199) (lf 6567806592340562624548) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15503646887) (lf 864785697058848798) (lf 15503646887) (lf 15503646887)) (node (lf 8634004080183119200394) (lf 1135023662652391508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582792) (lf 1098969577671262246) (lf 131957033582792) (lf 131957033582792)) (node (lf 3457321) (lf 1153049059365027882) (lf 3457321) (lf 3457321))) (node (node (lf 7583834161) (lf 918834391085056054) (lf 7583834161) (lf 7583834161)) (node (lf 5436448841) (lf 950352989795991572) (lf 5436448841) (lf 5436448841)) (node (lf 16040943823) (lf 936825693676208140) (lf 16040943823) (lf 16040943823)) (node (lf 3260781) (lf 1071984262045827132) (lf 3260781) (lf 3260781)))))) (node (node (node (node (node (lf 1106053) (lf 3342703) (lf 140753461166140) (lf 1106053)) (node (lf 16174817457) (lf 100067101835318) (lf 16174817457) (lf 16174817457)) (node (lf 6510223433) (lf 1062965520469164052) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017742) (lf 1153035863212032012) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1207006482449645572) (lf 100067102187574) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4094058539) (lf 918834385984782390) (lf 4094058539) (lf 4094058539)) (node (lf 8120901717) (lf 140751649718314) (lf 8120901717) (lf 8120901717)) (node (lf 16980549845) (lf 1098971778305130538) (lf 16980549845) (lf 16980549845))) (node (node (lf 153937533648916) (lf 109962102308936) (lf 153937533648916) (lf 153937533648916)) (node (lf 97926681115943859833552900) (lf 7822347338732888768584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 140751447777360) (lf 1876131) (lf 1876131)) (node (lf 140204310388927) (lf 7010555471708161441828) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3825524773) (lf 94568603975710) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162629) (lf 1144046255204073568) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 1098971776694517802) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 7231952435987167510576) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 8781695128555888640080) (lf 4630618117)) (node (lf 16443187365) (lf 109962706485320) (lf 16443187365) (lf 16443187365)) (node (lf 1745107) (lf 127558315409512) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 1153018271159943182) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480971) (lf 131954482970736) (lf 10671480971) (lf 10671480971)) (node (lf 4228309023) (lf 1144014369366736950) (lf 4228309023) (lf 4228309023)) (node (lf 614427) (lf 140751649767472) (lf 614427) (lf 614427)) (node (lf 66528440295481) (lf 936846589766008882) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805747853) (lf 1135019267223158860) (lf 10805747853) (lf 10805747853)) (node (lf 13893181639) (lf 9372026963314640552008) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 855760904141651980) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 8707800041680603316260) (lf 3162371) (lf 3162371))) (node (node (lf 97318390292645) (lf 7600923336363444011038) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 122606956118058) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429734148749317144652) (lf 936849886690279480) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3178821) (lf 8781587024572645507120) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 107215269134371) (lf 2617368583) (lf 2617368583)) (node (lf 105015777091751) (lf 1080980470345105492) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 1004399485067329574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314353) (lf 1153049057888632852) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 149538950479886) (lf 107214598307894) (lf 149538950479886) (lf 149538950479886)) (node (lf 35738356260921) (lf 7822338327135587500096) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056347) (lf 1044957721445335096) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 1044939577892864062) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521357582479) (lf 116559172272212) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107132035271) (lf 112158239883340) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 96767761776688) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 855775192826740774) (lf 3326221) (lf 3326221))) (node (node (lf 12819243179) (lf 918821191845249054) (lf 12819243179) (lf 12819243179)) (node (lf 61028331806735) (lf 122609506254928) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 1044949471886901328) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490127) (lf 1153035865762168882) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1006739467) (lf 954870333990141982) (lf 1006739467) (lf 1006739467)) (node (lf 4362543159) (lf 7600923349557583544374) (lf 4362543159) (lf 4362543159)) (node (lf 1777863) (lf 950357389318963242) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 828753601639153702) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 107215269396544) (lf 14295408773) (lf 14295408773)) (node (lf 869299194036617376) (lf 1080969471202164800) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 794719) (lf 17181696060) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 1071986464424575084) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368227) (lf 1135039055815114819) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 9298239990318203011150) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 936838891574001700) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 1044928579018129450) (lf 3408159) (lf 3408159))) (node (node (lf 16040583335) (lf 86869472444446) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412365) (lf 1062965519932293132) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 801728703997820940) (lf 140203907735787) (lf 140203907735787)) (node (lf 3514795) (lf 1153055657374416952) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 8707800055974254477374) (lf 1597573)) (node (lf 11289920813158002606098) (lf 918839888643194944) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595533) (lf 122606687879206) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946225) (lf 1153055654421626892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11610988677) (lf 105564659540032) (lf 11610988677) (lf 11610988677)) (node (lf 4228276267) (lf 9371864823832450269238) (lf 4228276267) (lf 4228276267)) (node (lf 794713) (lf 1004403883784994864) (lf 794713) (lf 794713)) (node (lf 8121147507) (lf 96767761154096) (lf 8121147507) (lf 8121147507))) (node (node (lf 153937533927444) (lf 109964249989192) (lf 153937533927444) (lf 153937533927444)) (node (lf 125908377215173) (lf 9298086864632337252424) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 1099005867393450088) (lf 1892515) (lf 1892515)) (node (lf 9445881518900173848766) (lf 801730897652367396) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7046897703) (lf 1144008873956327454) (lf 7046897703) (lf 7046897703)) (node (lf 51132458639373) (lf 1135039055815180400) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726091) (lf 855780695350951984) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 8781478938181588418608) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 1153052360450097232) (lf 9463472261)) (node (lf 134152768077988) (lf 112161729544268) (lf 134152768077988) (lf 134152768077988)) (node (lf 1744981) (lf 950352990869733412) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 936826793187835918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113810124955783) (lf 13087637624) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953575607) (lf 1135007169977974838) (lf 12953575607) (lf 12953575607)) (node (lf 1810643) (lf 116010422599730) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 101165807665208) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87971266199692) (lf 954876383787122766) (lf 87971266199692) (lf 87971266199692)) (node (lf 13893165191) (lf 7822347340931912024140) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 738668413341433870) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 8781713118765142343716) (lf 3260675) (lf 3260675))) (node (node (lf 130303739125925) (lf 864777997927317534) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 122607492988978) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 1098979473275912248) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375433) (lf 1153049059767681072) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355786375) (lf 107213927727134) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669479) (lf 131952938975328) (lf 135802102669479) (lf 135802102669479)) (node (lf 974937) (lf 116009617293350) (lf 974937) (lf 974937)) (node (lf 8892402629997261095088) (lf 801730904363253796) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10134659219) (lf 107214598504502) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702576) (lf 9298077853035035983936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321741) (lf 1099000916973879352) (lf 6510321741) (lf 6510321741)) (node (lf 1144052860663513322) (lf 1044942876427747396) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 8191075032088930599054) (lf 131952334995552) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035269) (lf 9298239989218691383372) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 104464343171134) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 8560145025396877279270) (lf 3457297) (lf 3457297))) (node (node (lf 11879637135) (lf 9371864810638310735902) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 17181597832) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167084) (lf 140751448113232) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408215) (lf 140749836877880) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597722763) (lf 1080953531370700830) (lf 9597722763) (lf 9597722763)) (node (lf 8120639543) (lf 864791192066850870) (lf 8120639543) (lf 8120639543)) (node (lf 2023635) (lf 116009885728810) (lf 2023635) (lf 2023635)) (node (lf 68727597867093) (lf 1044926383753330726) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 188435) (lf 1080971125838446656) (lf 188435) (lf 188435)) (node (lf 1153027619828400288) (lf 1080969471739166784) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1827023) (lf 1099000917376532542) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 6494001601647080685604) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1315106069256880132) (lf 138549404860536) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302231115) (lf 1080980466318442580) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820872) (lf 792724803009511462) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 8707718980185845383210) (lf 3522847) (lf 3522847))) (node (node (lf 1071961176731369638) (lf 9298239963929923944478) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434569) (lf 950352989393338382) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 1153011673955860492) (lf 132507192058063) (lf 132507192058063)) (node (lf 3228003) (lf 1062957271447273532) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1153051259730493502) (lf 1597575)) (node (lf 1089971177395601554) (lf 1080969475228827712) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912791199944) (lf 122607358967856) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129722695761) (lf 801728704132038670) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828891447050372) (lf 113262785298510) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 173731159212093) (lf 9298086854736732602422) (lf 173731159212093) (lf 173731159212093)) (node (lf 14564368585) (lf 1004407182319927344) (lf 14564368585) (lf 14564368585)) (node (lf 8523800679) (lf 1044931881311469616) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302683) (lf 927853686511222860) (lf 1302683) (lf 1302683)) (node (lf 8412670172896167502018) (lf 954873080219074632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 140753327874156) (lf 1990851) (lf 1990851)) (node (lf 141304358904001) (lf 7674674287159932289060) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 7046897713) (lf 7822239229252087496734) (lf 7046897713) (lf 7046897713)) (node (lf 100344827885064449117683724) (lf 116007873085452) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 828760197098307634) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 1062946276330930224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 1153055660595642472) (lf 10000375941)) (node (lf 1499191) (lf 1144026467081896012) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 122606552842276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 1153029266276384782) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288457229) (lf 864791194952532022) (lf 3288457229) (lf 3288457229)) (node (lf 17114341567) (lf 7600959383852160712768) (lf 17114341567) (lf 17114341567)) (node (lf 1827019) (lf 1044951123972915250) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 1062950677867495480) (lf 2056315) (lf 2056315))) (node (node (lf 120956615032972) (lf 113260637388878) (lf 120956615032972) (lf 120956615032972)) (node (lf 99135754527527676485877828) (lf 9298086866831360507980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 855762003653279758) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 792724797909237798) (lf 3326211) (lf 3326211))) (node (node (lf 130304007577741) (lf 7600959365160463040542) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 122607895642168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 129751499767868) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342667) (lf 1153055656837546032) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208417415) (lf 878307491057238046) (lf 11208417415) (lf 11208417415)) (node (lf 135802505322663) (lf 131952939040880) (lf 135802505322663) (lf 135802505322663)) (node (lf 679959) (lf 1044957720237375526) (lf 679959) (lf 679959)) (node (lf 7852679219) (lf 936838893184614436) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 900825489529700416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389089) (lf 8855365002464456196160) (lf 106115691389089) (lf 106115691389089)) (node (lf 8389369933) (lf 116012436029500) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675216444) (lf 1044949473497514064) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8191210140077751713934) (lf 138549404860512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595131529) (lf 9372081008709192351820) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 129753110610028) (lf 16577847527) (lf 16577847527)) (node (lf 3293461) (lf 1153035864956862502) (lf 3293461) (lf 3293461))) (node (node (lf 16040468623) (lf 927828392710619166) (lf 16040468623) (lf 16040468623)) (node (lf 131405532717199) (lf 950356287794053132) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 140753327161452) (lf 1957999) (lf 1957999)) (node (lf 3473755) (lf 8560226100085774745656) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10403045515) (lf 89620801847326) (lf 10403045515) (lf 10403045515)) (node (lf 8120705081) (lf 7600959378354602573878) (lf 8120705081) (lf 8120705081)) (node (lf 1826967) (lf 950373881993625642) (lf 1826967) (lf 1826967)) (node (lf 13724918087124272316500) (lf 792727003643379754) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080563219) (lf 1144019869408149568) (lf 2080563219) (lf 2080563219)) (node (lf 1630403) (lf 1144019866925072448) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1062957271447396420) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985975) (lf 7674593222366639472676) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1368103) (lf 139651063988344) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1080980466855444564) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582820) (lf 936839991085629478) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309861) (lf 8707800044979138199594) (lf 3309861) (lf 3309861))) (node (node (lf 1071961176328683662) (lf 9372080983420424912926) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 7583965263) (lf 950367283044712462) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 1153019370537369612) (lf 16175194319) (lf 16175194319)) (node (lf 3228009) (lf 1071971067906097212) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1153051260133146692) (lf 1597587)) (node (lf 12013838485) (lf 927851485944463432) (lf 12013838485) (lf 12013838485)) (node (lf 131955422757064) (lf 14161281084) (lf 131955422757064) (lf 131955422757064)) (node (lf 13577312605488510992464) (lf 936836692953399310) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301854223) (lf 13087637600) (lf 5301854223) (lf 5301854223)) (node (lf 8523358271) (lf 9298113876334496874550) (lf 8523358271) (lf 8523358271)) (node (lf 761883) (lf 1062972119417978928) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 140749300826160) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 112163273048140) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172895966150788) (lf 1135017065582428232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 738667313829806092) (lf 7315726437) (lf 7315726437)) (node (lf 141304291885248) (lf 140748494700580) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 1342130965958639626) (lf 9297978755151535980574) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912724082829) (lf 116009483698212) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 140749434847282) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 1153025970023153712) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091763) (lf 113261241368654) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307415701) (lf 1099000915631702052) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347153) (lf 6789194534027151147028) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 149536802717708) (lf 927848737836482614) (lf 149536802717708) (lf 149536802717708)) (node (lf 140200551833759) (lf 900825486644019264) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056403) (lf 116010825252920) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 127554087092284) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399830) (lf 1144027568137027662) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12101532535098593321028) (lf 954875279242330188) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16443547845) (lf 936830095480979476) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 1153018272770555942) (lf 3383707) (lf 3383707))) (node (node (lf 1062946280693907596) (lf 900806794946347038) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 116011631181892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 1098982771810795582) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490125) (lf 8707718984583891894322) (lf 3490125) (lf 3490125)))) (node (node (node (lf 109960357789828) (lf 927848736225869854) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076626847213796245654) (lf 139649520484472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 1099000915765919782) (lf 974871) (lf 974871)) (node (lf 16846348531) (lf 140748495519780) (lf 16846348531) (lf 16846348531))) (node (node (lf 1243039678052057092) (lf 927847087293972544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115288670369) (lf 954868680561950784) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980353229) (lf 129757338239036) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 140751448309840) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 131952335061104) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 113257751511118) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 747687707224096804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473689) (lf 1153018273038991402) (lf 3473689) (lf 3473689))) (node (node (lf 12819193999) (lf 954849990474891294) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 116007872462860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324303) (lf 639588116927201292) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408225) (lf 1153049060304551992) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7453250302387237781643) (lf 1134996726899245086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228358195) (lf 900819989085880374) (lf 4228358195) (lf 4228358195)) (node (lf 9076798002143725928598) (lf 1062972119015325738) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549875) (lf 855777398426681386) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671546503) (lf 927851485340483656) (lf 10671546503) (lf 10671546503)) (node (lf 46734143692805) (lf 8855355999663247949896) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 1062965524495695952) (lf 1892581) (lf 1892581)) (node (lf 141304358953151) (lf 765702100633337892) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 15503515783) (lf 900814494077878302) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 1144030862041350228) (lf 1679437) (lf 1679437)) (node (lf 131957033566408) (lf 140748629540902) (lf 131957033566408) (lf 131957033566408)) (node (lf 3162411) (lf 1153052357899960362) (lf 3162411) (lf 3162411))) (node (node (lf 925745) (lf 927841590339813430) (lf 925745) (lf 925745)) (node (lf 62128917192781) (lf 950356288330924052) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452495) (lf 1062926485121630220) (lf 140203773452495) (lf 140203773452495)) (node (lf 3309933) (lf 140753058463804) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 1138821) (lf 3375473) (lf 140753863868476) (lf 1138821)) (node (lf 132504104607917) (lf 1135007173199233078) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965257) (lf 1098994317488193556) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 1153049057351761932) (lf 1974385) (lf 1974385))) (node (node (lf 11610988683) (lf 107214598930486) (lf 11610988683) (lf 11610988683)) (node (lf 4094058523) (lf 8855355989767643299894) (lf 4094058523) (lf 4094058523)) (node (lf 729173) (lf 950357389721616432) (lf 729173) (lf 729173)) (node (lf 16443547861) (lf 140748898172970) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261056277933637652) (lf 109964249792584) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 117111747322053) (lf 927851480844189768) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1062977069569114216) (lf 1925351) (lf 1925351)) (node (lf 9445881521099734106334) (lf 7674638258362913259556) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7046750245) (lf 1080958479173025822) (lf 7046750245) (lf 7046750245)) (node (lf 44535388872717) (lf 138546787582048) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 140748897976362) (lf 7449960491) (lf 7449960491)) (node (lf 3227955) (lf 7674674293757002055728) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 1153049061915164752) (lf 2483200005)) (node (lf 16443187349) (lf 1135017068803883080) (lf 16443187349) (lf 16443187349)) (node (lf 1728707) (lf 17181179987) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 1153019370671587342) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113810124955787) (lf 11543707683) (lf 113810124955787) (lf 113810124955787)) (node (lf 8523341879) (lf 1080963974181027894) (lf 8523341879) (lf 8523341879)) (node (lf 1007643) (lf 140752455073840) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 1044932980823097394) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14832378005) (lf 1135019269370642508) (lf 14832378005) (lf 14832378005)) (node (lf 15503794375) (lf 1135017065582624840) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 936825697434468364) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 8781587017975575740452) (lf 3187075) (lf 3187075))) (node (node (lf 97318390292621) (lf 7822284265248361283614) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 116010289004592) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590604) (lf 1044936277747367992) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227973) (lf 1153035865627951152) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 13087211555) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091735) (lf 116559776251988) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 950357389050527782) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 747687708834709540) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 149538950479884) (lf 1080963977066709046) (lf 149538950479884) (lf 149538950479884)) (node (lf 35738356260913) (lf 918839883542921280) (lf 35738356260913) (lf 35738356260913)) (node (lf 9224371956932425629850) (lf 1062965522885083192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599019) (lf 1098982773421408318) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282391) (lf 116561319755860) (lf 105014166282391) (lf 105014166282391)) (node (lf 114912455614601) (lf 1135019264605683788) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 97867273404466) (lf 7449944167) (lf 7449944167)) (node (lf 3162383) (lf 1044926379994873894) (lf 3162383) (lf 3162383))) (node (node (lf 11879669903) (lf 8855355976573503766558) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 127557509906536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 1062963870396416080) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539279) (lf 1153049059901898802) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2885787659) (lf 89620801650718) (lf 2885787659) (lf 2885787659)) (node (lf 4362543159) (lf 7822284278442500816950) (lf 4362543159) (lf 4362543159)) (node (lf 2023641) (lf 1004400584847409194) (lf 2023641) (lf 2023641)) (node (lf 68727597867123) (lf 91270203015206) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1745045) (lf 1080969471201902627) (lf 1745045) (lf 1745045)) (node (lf 1153027620231119024) (lf 105561170116672) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 778319) (lf 950373883335802942) (lf 778319) (lf 778319)) (node (lf 1153060609204256988) (lf 140753327358060) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1400995) (lf 1135039060579942512) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 1135020364117508174) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121098345) (lf 1044925282631090212) (lf 8121098345) (lf 8121098345)) (node (lf 3440927) (lf 1062942977796046890) (lf 3440927) (lf 3440927))) (node (node (lf 16040386703) (lf 1134993975838244894) (lf 16040386703) (lf 16040386703)) (node (lf 62127843434573) (lf 140751649472524) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 87970325954572) (lf 132507192090831) (lf 132507192090831)) (node (lf 3539297) (lf 1044939574134423612) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 8781587032269226901566) (lf 1138823)) (node (lf 12282388627) (lf 927847087897952320) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 116009886548010) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 738678309348737038) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758472325) (lf 107215270019136) (lf 13758472325) (lf 13758472325)) (node (lf 11585104751533025017882) (lf 927841585239539766) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 8120901705) (lf 116010288382000) (lf 8120901705) (lf 8120901705)) (node (lf 8523817079) (lf 855780696961564720) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 1135017070347386952) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 9371873840927309676616) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 140753059438696) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 7010564478907416199204) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3825606693) (lf 7084369466302363254814) (lf 3825606693) (lf 3825606693)) (node (lf 59928551661581) (lf 1144046255204139120) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 936845488643768368) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 855780690384879664) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 8781713156148537688168) (lf 10000343173)) (node (lf 134152768077972) (lf 1080976072298594380) (lf 134152768077972) (lf 134152768077972)) (node (lf 64327672045589) (lf 1004399484933111844) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192074417) (lf 1062927584633257998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13892706439) (lf 138551552737404) (lf 13892706439) (lf 13892706439)) (node (lf 106115691372703) (lf 1144014369366933558) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810635) (lf 1004407182454145074) (lf 1810635) (lf 1810635)) (node (lf 113643491687329514818043960) (lf 855785095008075832) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990879889287708812) (lf 113260637192270) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15503777927) (lf 927853679867445324) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 747675612596191246) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 765703200144965670) (lf 3285391) (lf 3285391))) (node (node (lf 130303739125901) (lf 9298023791147809767454) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 101164197240888) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 140749837500472) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408201) (lf 8781713125362212110384) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10134610055) (lf 819744752982736926) (lf 10134610055) (lf 10134610055)) (node (lf 105015642841255) (lf 11543707744) (lf 105015642841255) (lf 105015642841255)) (node (lf 729111) (lf 122606687060006) (lf 729111) (lf 729111)) (node (lf 9445818464107209818288) (lf 828752502127525924) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013707411) (lf 1135014320695902262) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047669808) (lf 9371864829330008408128) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389402717) (lf 140751649833016) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1062957274937262148) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 131954482479200) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455598217) (lf 9372026965513663807564) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 107762878054468) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 8560226090190170095654) (lf 3490065) (lf 3490065))) (node (node (lf 16040468647) (lf 7822347315643144585246) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644899552838074382) (lf 17181696136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855504637150434525356) (lf 1062977064535949416) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3424599) (lf 7674701319752812838968) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10403029131) (lf 1080950779504255006) (lf 10403029131) (lf 10403029131)) (node (lf 8120639543) (lf 9298023804341949300790) (lf 8120639543) (lf 8120639543)) (node (lf 1728663) (lf 950363986388828202) (lf 1728663) (lf 1728663)) (node (lf 66528306045013) (lf 1062940782262845478) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 253975) (lf 105564055994432) (lf 253975) (lf 253975)) (node (lf 1597507) (lf 9298239982621621616704) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 140752455188542) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 6789149506826970382372) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11611185285) (lf 138551552344184) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 116556286394452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404873) (lf 801732002264268838) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178789) (lf 1153025969620500522) (lf 3178789) (lf 3178789))) (node (node (lf 1071953479747289230) (lf 9372026940224896368670) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436465225) (lf 950357387439915022) (lf 5436465225) (lf 5436465225)) (node (lf 16175194343) (lf 6789194529629104635916) (lf 16175194343) (lf 16175194343)) (node (lf 3309923) (lf 140750642249788) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 8560226106682844512324) (lf 1204363)) (node (lf 12416606373) (lf 105564659974208) (lf 12416606373) (lf 12416606373)) (node (lf 1080978823360118984) (lf 116010423418930) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695729) (lf 828750301896310798) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 116559776604244) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 954863183003811894) (lf 1564735) (lf 1564735)) (node (lf 14564360392) (lf 950367285326413872) (lf 14564360392) (lf 14564360392)) (node (lf 8523800631) (lf 1062946279820984368) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269907) (lf 954875282128011340) (lf 1269907) (lf 1269907)) (node (lf 7822338331541218279556) (lf 9371900862525073948744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 140753864745076) (lf 1990819) (lf 1990819)) (node (lf 141304224686273) (lf 8560118002699601379364) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1333122668064800806) (lf 819742000042917918) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 100344827939109294114947084) (lf 122604942852108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 936846588155396146) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 140749300006960) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 1153052362329145452) (lf 11074117765)) (node (lf 31339772796967) (lf 954876382243618894) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 1004407181514620964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 8560226076996030562318) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5435940877) (lf 878307492667850806) (lf 5435940877) (lf 5435940877)) (node (lf 140200686117023) (lf 7822320312737077985344) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056415) (lf 1044957721042681906) (lf 2056415) (lf 2056415)) (node (lf 8523849851) (lf 140749837697080) (lf 8523849851) (lf 8523849851))) (node (node (lf 120957017686156) (lf 113257751363651) (lf 120957017686156) (lf 120957017686156)) (node (lf 12101460473106039095364) (lf 9371873843126332932172) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16443613413) (lf 936826796946096142) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 7010555472807673069606) (lf 3350935) (lf 3350935))) (node (node (lf 130303739076749) (lf 7822320294045380313118) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 14161084476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 134149546344508) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391821) (lf 1153022671622438962) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 900809546275553310) (lf 13356032135) (lf 13356032135)) (node (lf 7010591510958326464662) (lf 1135039059036438640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778311) (lf 1062965521677123622) (lf 778311) (lf 778311)) (node (lf 16577896691) (lf 1044925284241702948) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 141300197744825) (lf 927847084408291392) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832804045) (lf 127557509644348) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050138345532) (lf 1062963872007028816) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12953329823) (lf 138551552344160) (lf 12953329823) (lf 12953329823)) (node (lf 128107668971721) (lf 954876377143345230) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 130852622237806) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 6789194546121779052586) (lf 3375385) (lf 3375385))) (node (node (lf 12819194023) (lf 9298086841542593069086) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125297862) (lf 950357387305697292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929871) (lf 140753864032372) (lf 62129856929871) (lf 62129856929871)) (node (lf 3490139) (lf 8707800052675719594040) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476787339) (lf 86869472206878) (lf 11476787339) (lf 11476787339)) (node (lf 991289) (lf 7822320307239519846454) (lf 991289) (lf 991289)) (node (lf 2023623) (lf 1044951123436044330) (lf 2023623) (lf 2023623)) (node (lf 13724936101522781798484) (lf 801734202898137130) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691241495) (lf 1144021520621748288) (lf 3691241495) (lf 3691241495)) (node (lf 1663171) (lf 9372081002112122585152) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1062965523690389572) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358985967) (lf 8560036937906308562980) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10847144912192639614982) (lf 1144052856904466556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772278987) (lf 9298239993616737894484) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461640) (lf 1044926382142717990) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326245) (lf 8781587021274110623786) (lf 3326245) (lf 3326245))) (node (node (lf 1450033) (lf 864791195556511798) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 1098994317085540366) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 7674674273965792755724) (lf 140203773485263) (lf 140203773485263)) (node (lf 3178861) (lf 140751447654460) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 1153052359644790852) (lf 7158066364012550996100)) (node (lf 16443138213) (lf 954873083708735560) (lf 16443138213) (lf 16443138213)) (node (lf 696403) (lf 14966587452) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 140748226936846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43432789794827) (lf 131952938975267) (lf 43432789794827) (lf 43432789794827)) (node (lf 35738356211743) (lf 1080963973644025910) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 1071979318672736304) (lf 680011) (lf 680011)) (node (lf 17114783927) (lf 828760198708920370) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797013) (lf 1080976071694614604) (lf 10805797013) (lf 10805797013)) (node (lf 1630279) (lf 1144024264971386952) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 747674513084563468) (lf 7047258181) (lf 7047258181)) (node (lf 1157564759124345024) (lf 8560145024297365651492) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 11611234443) (lf 9371765731446508404766) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 122606553464868) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930661) (lf 101164197052472) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 1153029268558086192) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 1135020367338766414) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 140752454975524) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347121) (lf 1062930883168141332) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 149538950201356) (lf 954863187500105782) (lf 149538950201356) (lf 149538950201356)) (node (lf 17114325151) (lf 9298059838636526469184) (lf 17114325151) (lf 17114325151)) (node (lf 1728667) (lf 122607895019576) (lf 1728667) (lf 1728667)) (node (lf 1007731) (lf 130852622024764) (lf 1007731) (lf 1007731))) (node (node (lf 10551960982613777399822) (lf 116561319559252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455614661) (lf 9298113888429124780108) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 90170692010020) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 7674647266661679644710) (lf 3178765) (lf 3178765))) (node (node (lf 1062944631225090188) (lf 9298059819944828796958) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 114358336774224) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 140750240153662) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359055) (lf 1153025970157371442) (lf 3359055) (lf 3359055)))) (node (node (node (lf 109960357789828) (lf 954849988058570782) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 1144052855360962684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 140752454991910) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 765703206855852070) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220755) (lf 927848738507571264) (lf 1220755) (lf 1220755)) (node (lf 141300197695665) (lf 8855392024062220468288) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810637) (lf 134154579509308) (lf 1810637) (lf 1810637)) (node (lf 1153060609606975724) (lf 1062977066146562152) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 352291) (lf 131954482544752) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 1135020364117311566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 792723703497883684) (lf 1908841) (lf 1908841)) (node (lf 3490073) (lf 8707664936990316838954) (lf 3490073) (lf 3490073))) (node (node (lf 16040583339) (lf 9298113863140357341214) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092016033906830) (lf 950367282910494732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 6493920523659648335884) (lf 69826438291535) (lf 69826438291535)) (node (lf 3440993) (lf 8781713129760258621496) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155085) (lf 1134993975838007326) (lf 1155085) (lf 1155085)) (node (lf 4228358187) (lf 9298059833138968330294) (lf 4228358187) (lf 4228358187)) (node (lf 1777753) (lf 1071972721200316458) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 936842191719497770) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282224791) (lf 954873077803057187) (lf 12282224791) (lf 12282224791)) (node (lf 55531042086981) (lf 918844283200045128) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 1098994321514725456) (lf 1925349) (lf 1925349)) (node (lf 141304358887615) (lf 1153014974101405732) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127005875298439) (lf 918828892587393054) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162635) (lf 9372081013107238862932) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 828755799051796522) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 7010564485504485965872) (lf 3244331) (lf 3244331))) (node (node (lf 7583834161) (lf 954863188104085558) (lf 7583834161) (lf 7583834161)) (node (lf 6510223437) (lf 116008409333780) (lf 6510223437) (lf 6510223437)) (node (lf 17114718439) (lf 140746884087820) (lf 17114718439) (lf 17114718439)) (node (lf 3342701) (lf 1071986461069115452) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 1204357) (lf 3441009) (lf 1153029269497610302) (lf 1204357)) (node (lf 131954281685164) (lf 1144014372453990454) (lf 131954281685164) (lf 131954281685164)) (node (lf 7584096337) (lf 122606553661476) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 1153051256375050252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758472331) (lf 105564659515427) (lf 13758472331) (lf 13758472331)) (node (lf 4093992987) (lf 918834387595395126) (lf 4093992987) (lf 4093992987)) (node (lf 6510288969) (lf 1004400585250062384) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980628) (lf 801737501433020464) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1261056277933637652) (lf 1080973874818842696) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 125907840344261) (lf 8855365006862502707272) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1062977070374420584) (lf 1990887) (lf 1990887)) (node (lf 9445881521099733975230) (lf 8560081973902582349860) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825606695) (lf 94568604172318) (lf 3825606695) (lf 3825606695)) (node (lf 59928820162573) (lf 139646433427552) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 828759097586679856) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 8560118009296671146032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 8781713142954398154832) (lf 4630683653)) (node (lf 16443023509) (lf 1144024268058640456) (lf 16443023509) (lf 16443023509)) (node (lf 1990867) (lf 17181696160) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 7674674275065304383502) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13892706443) (lf 11544060024) (lf 13892706443) (lf 13892706443)) (node (lf 8523341855) (lf 9298239977124063477814) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608356753915930) (lf 950360688390766642) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 1071954578587369522) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832377997) (lf 1144026466477916236) (lf 14832377997) (lf 14832377997)) (node (lf 13490512007) (lf 1144024264971583560) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 140746884710412) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 1153035864822644772) (lf 3227907) (lf 3227907))) (node (node (lf 130304007577771) (lf 864777996316704798) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 122607358771248) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788193594314358860) (lf 1062950676256882744) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3293509) (lf 8707908134668730171440) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 138551552344099) (lf 10134560903) (lf 10134560903)) (node (lf 135802505339063) (lf 1135023665873649748) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 1004400584578973734) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419117745) (lf 765702107344224292) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1204243) (lf 1080971125167358006) (lf 1204243) (lf 1204243)) (node (lf 35738222010417) (lf 8855355995265201438784) (lf 35738222010417) (lf 35738222010417)) (node (lf 1810525) (lf 1062972119954849848) (lf 1810525) (lf 1810525)) (node (lf 17114816755) (lf 140750240350270) (lf 17114816755) (lf 17114816755))) (node (node (lf 105014166282383) (lf 1135023667417153620) (lf 105014166282383) (lf 105014166282383)) (node (lf 128106595147913) (lf 1144026463994642508) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 101165808287800) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 1062940778772791334) (lf 3375377) (lf 3375377))) (node (node (lf 16040468651) (lf 918821193455861790) (lf 16040468651) (lf 16040468651)) (node (lf 100948774286038799349235726) (lf 127558315212904) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 1071971069651173456) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375445) (lf 855785088431390776) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2885804043) (lf 107212987695134) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023607) (lf 864791190456238134) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777815) (lf 950360687853895722) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 882796797167697958) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14295408773) (lf 1080969474624847936) (lf 14295408773) (lf 14295408773)) (node (lf 1153027620231119008) (lf 1135012667535917120) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1040479) (lf 1044957721847988286) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 140753461575790) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 1144046257687216240) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 1144027563506466894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584161865) (lf 1071946880395362340) (lf 7584161865) (lf 7584161865)) (node (lf 3473695) (lf 140748897353770) (lf 3473695) (lf 3473695))) (node (node (lf 16040583311) (lf 1144001175227203614) (lf 16040583311) (lf 16040583311)) (node (lf 5436465229) (lf 950340894765252622) (lf 5436465229) (lf 5436465229)) (node (lf 16175194347) (lf 936836692819181580) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 1062953972912341052) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1153035866567475262) (lf 1204359)) (node (lf 16308953267) (lf 954868685662224448) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 122606956314666) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 765699907113009166) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552835717) (lf 109964250415176) (lf 112711552835717) (lf 112711552835717)) (node (lf 11585104751533024952346) (lf 8855364996966898057270) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 729161) (lf 122607358148656) (lf 729161) (lf 729161)) (node (lf 8121147447) (lf 882802294725836848) (lf 8121147447) (lf 8121147447))) (node (node (lf 253979) (lf 1144024267454660680) (lf 253979) (lf 253979)) (node (lf 125908377247941) (lf 954873078608461896) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 1099008065611399276) (lf 1925315) (lf 1925315)) (node (lf 141304359002353) (lf 7674647265562168016932) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7046832165) (lf 7379517371482252951582) (lf 7046832165) (lf 7046832165)) (node (lf 100344827939109294114947140) (lf 9372081028500401651824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 1044931879700856880) (lf 16846282987) (lf 16846282987)) (node (lf 3244349) (lf 936845484885508144) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 1153051262549065832) (lf 11074084997)) (node (lf 134152365310100) (lf 112161729740876) (lf 134152365310100) (lf 134152365310100)) (node (lf 64327135043605) (lf 1004403882979688484) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 140747018305550) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13892837519) (lf 139649520484387) (lf 13892837519) (lf 13892837519)) (node (lf 140200686117047) (lf 9372080996614564446262) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056413) (lf 950367285460631602) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 936849888300892216) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120957017735316) (lf 113262784675918) (lf 120957017735316) (lf 120957017735316)) (node (lf 1646665) (lf 8855365009061525962828) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 792711608869978126) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 7010528451209908797478) (lf 3293443) (lf 3293443))) (node (node (lf 97318390243469) (lf 9371810767442782191646) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 116010825875512) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 114358336749628) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424585) (lf 1153051258790969392) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208351879) (lf 878301993499017246) (lf 11208351879) (lf 11208351879)) (node (lf 100617327796375) (lf 138550008840288) (lf 100617327796375) (lf 100617327796375)) (node (lf 680007) (lf 1004407181648838694) (lf 680007) (lf 680007)) (node (lf 9445818464106941382832) (lf 855774099891798052) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013723795) (lf 1144014371850010678) (lf 12013723795) (lf 12013723795)) (node (lf 1441187618913452080) (lf 7822347334334842257472) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6241820749) (lf 140752455139384) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366077) (lf 1071964474192019524) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843104910) (lf 10939727968) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107668906181) (lf 1135019264605880396) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 114359947821136) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 8707800042780114944038) (lf 3522833) (lf 3522833))) (node (node (lf 12819243151) (lf 927828391100006430) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967755) (lf 1004392886252634124) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368015970476) (lf 1071984263790706792) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359067) (lf 1153025970560024632) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11476770955) (lf 1080971123556745246) (lf 11476770955) (lf 11476770955)) (node (lf 532537) (lf 9371810780636921724982) (lf 532537) (lf 532537)) (node (lf 1827015) (lf 1004407181917274154) (lf 1827015) (lf 1827015)) (node (lf 68727329300565) (lf 1071947981517602854) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 188423) (lf 107215269593152) (lf 188423) (lf 188423)) (node (lf 565315) (lf 9372026958916594040896) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 950373883738456132) (lf 1826975) (lf 1826975)) (node (lf 14093884494345342271550) (lf 747687702123823140) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15369347237) (lf 139646433427491) (lf 15369347237) (lf 15369347237)) (node (lf 13893214411) (lf 1135023662652194900) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 828753600028540966) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 1153029268155433002) (lf 3227941) (lf 3227941))) (node (node (lf 1071961176731369614) (lf 1134993975838441502) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192783) (lf 1004403881503293454) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 792710504258076684) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342691) (lf 1044949469739221052) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1153035866970128452) (lf 1335435)) (node (lf 12416606357) (lf 1135012670757371968) (lf 12416606357) (lf 12416606357)) (node (lf 131955422773452) (lf 122607493185586) (lf 131955422773452) (lf 131955422773452)) (node (lf 62129722499121) (lf 87970460172302) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080497675) (lf 116561320181844) (lf 2080497675) (lf 2080497675)) (node (lf 4362592311) (lf 8855392018564662329398) (lf 4362592311) (lf 4362592311)) (node (lf 761931) (lf 1044957720908464176) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 1071953479075741744) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269899) (lf 954875284275494988) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 1080973869248675912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 639588122027474956) (lf 1597603) (lf 1597603)) (node (lf 141304291885296) (lf 1044925280483246116) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1333122668064800804) (lf 8855256897381701435422) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 100344827939109294114897932) (lf 116008409956372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 1044932979212484658) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 7674701315354766327856) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 1153055660864077932) (lf 13221601413)) (node (lf 34638307680295) (lf 113261241172046) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974708232082422267924) (lf 1044957720103157796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057856721) (lf 1153035863346249742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5436219407) (lf 918834390481076278) (lf 5436219407) (lf 5436219407)) (node (lf 12819292319) (lf 900825485033406528) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 1062965522482430002) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 104464342564924) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 113262784872526) (lf 1302559) (lf 1302559)) (node (lf 12101532535098123534404) (lf 954875277631717452) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906676933) (lf 140747018928142) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 7674638259462424887334) (lf 3514795) (lf 3514795))) (node (node (lf 792728653582860428) (lf 900806793335734302) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 14966390844) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 17180983356) (lf 132507057823949) (lf 132507057823949)) (node (lf 3440973) (lf 1062947375842558002) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7305658333200028598407) (lf 900827138461597726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925158) (lf 1144046258291196016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 1062972118746890278) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 1062939682751217700) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704425491) (lf 918839888039215168) (lf 5704425491) (lf 5704425491)) (node (lf 106115691323553) (lf 9298086860234290741312) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980353237) (lf 127558314950716) (lf 16980353237) (lf 16980353237)) (node (lf 141304224768237) (lf 1071971071261786192) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 12886220958) (lf 139648916504672) (lf 12886220958) (lf 12886220958)) (node (lf 119311039013001) (lf 954876378753957966) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 134151157121140) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 7010555475006696325162) (lf 3408153) (lf 3408153))) (node (node (lf 11476983951) (lf 954849988864278558) (lf 11476983951) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 950360685840629772) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856897103) (lf 720654015100207116) (lf 62129856897103) (lf 62129856897103)) (node (lf 3318163) (lf 8781587028970692018232) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624270987) (lf 107212987891742) (lf 13624270987) (lf 13624270987)) (node (lf 12953526455) (lf 900819987475267638) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 1044957720505810986) (lf 1630359) (lf 1630359)) (node (lf 13724936103172250566740) (lf 828755800662409258) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10671546515) (lf 918844286085726280) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 7600977402648716738632) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 1098994320709419076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358985919) (lf 1153012775078117412) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12282290311) (lf 819749700785061918) (lf 12282290311) (lf 12282290311)) (node (lf 13893197963) (lf 9372026969911710318676) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 1071947979906990118) (lf 128108541542600) (lf 128108541542600)) (node (lf 3162407) (lf 1153035865225297962) (lf 3162407) (lf 3162407))) (node (node (lf 532529) (lf 900819992575541302) (lf 532529) (lf 532529)) (node (lf 62127843418185) (lf 140751649488910) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 1153022669072302092) (lf 17114718443) (lf 17114718443)) (node (lf 3244397) (lf 1062977062656868412) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1409392645) (lf 3449251) (lf 1153055658179723332) (lf 1409392645)) (node (lf 16443138197) (lf 109962706288712) (lf 16443138197) (lf 16443138197)) (node (lf 942163) (lf 116011228725310) (lf 942163) (lf 942163)) (node (lf 13577312605488242360368) (lf 6789194530728616263694) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 43432789794823) (lf 131952939393136) (lf 43432789794823) (lf 43432789794823)) (node (lf 69823350956087) (lf 100063611977782) (lf 69823350956087) (lf 69823350956087)) (node (lf 679963) (lf 1098994319367241776) (lf 679963) (lf 679963)) (node (lf 16577781943) (lf 97867272781874) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797005) (lf 1080976073842098252) (lf 10805797005) (lf 10805797005)) (node (lf 5302198343) (lf 1080973869785677896) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 792710509358350348) (lf 7047258149) (lf 7047258149)) (node (lf 141304291786944) (lf 1153029267752779812) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 15772000427) (lf 7379562407478526738462) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 122606687682598) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 855785093397463096) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 8560226095687728234544) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101717107957911) (lf 1144027566593523790) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 950352991003951142) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 140747420958740) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023082331226124) (lf 954870335600754742) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1144019871287656606) (lf 9371846814931498893376) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056395) (lf 1004407182856798264) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 17181179964) (lf 1007723) (lf 1007723))) (node (node (lf 10551960982613777367054) (lf 1080980469741125716) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595147973) (lf 9371900864724097204300) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 91270203637798) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 7674674288259443916838) (lf 3244301) (lf 3244301))) (node (node (lf 1062946280693858444) (lf 9371846796239801221150) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 116012436488272) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 936856483760046148) (lf 132507057627309) (lf 132507057627309)) (node (lf 3440975) (lf 1153029268692303922) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13422895238) (lf 954852741804097566) (lf 13422895238) (lf 13422895238)) (node (lf 9076653868811560468630) (lf 7379562420672666271798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 950356289807319082) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 792724804620124198) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408787) (lf 954870336271843392) (lf 14295408787) (lf 14295408787)) (node (lf 141300197695649) (lf 954868682172563520) (lf 141300197695649) (lf 141300197695649)) (node (lf 2072797) (lf 17180549180) (lf 2072797) (lf 2072797)) (node (lf 1153060609606975708) (lf 1071984265401319528) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 417827) (lf 1135039055815114787) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 1144027563506270286) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121032807) (lf 828752500516913188) (lf 8121032807) (lf 8121032807)) (node (lf 3522841) (lf 1153019372550635562) (lf 3522841) (lf 3522841))) (node (node (lf 16040419471) (lf 9371900839435329765406) (lf 16040419471) (lf 16040419471)) (node (lf 1712209) (lf 950373879980359692) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573222) (lf 765699906978791436) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3473761) (lf 1153051259327840312) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5167489035) (lf 1135014319085289502) (lf 5167489035) (lf 5167489035)) (node (lf 4228358171) (lf 9371846809433940754486) (lf 4228358171) (lf 4228358171)) (node (lf 6510288981) (lf 1098994318964588586) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 1044928582776586282) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 954873077803057219) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 9298077857433082495048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 140751447679056) (lf 1990885) (lf 1990885)) (node (lf 140204578889919) (lf 6789194542823244169252) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1035927981061849222) (lf 927836091842150430) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 131949449314400) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 936842190108885034) (lf 7449976939) (lf 7449976939)) (node (lf 3309867) (lf 1153019372953288752) (lf 3309867) (lf 3309867))) (node (node (lf 12953460909) (lf 100067101638710) (lf 12953460909) (lf 12953460909)) (node (lf 7583965261) (lf 950373880517230612) (lf 7583965261) (lf 7583965261)) (node (lf 16040911055) (lf 1153025967607234572) (lf 16040911055) (lf 16040911055)) (node (lf 3162479) (lf 1099008059235991612) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p36928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12fc1dc47318cea036c39888148f0b01a46d18daf02c214e40b881ab042a42f46bf472d8f0a205c3be472580d2368c6d785d11b920ef46c68dc50a421b3c39288111b8618544b1895f042a365432987fd0e5a371a3fec57f0a8a1ff2408c7250ba237246d78dc50d9e14840348da3077a14cc2b982150a86152c6ca8dc7207e057c329857f12c61ff62d084f90fea209c3f347258ba237246d78dc50d9e14843948d3b00d2368c30287fd1b8618a46e382150afe36542d0815f0ca603243fa87250f06082c13d82331b720b5413c47fd9b5e01a46d183bd0aba192c10a8d950e5b1cb43bdc27b1b711cb66d781dd219d1ca603482211b451b7636e84af0dc901a603483bd1b1a372c0c98dc30c6a0ef46c681931b8601a429c81871ae619de2a88572885b0bc418d406980d200f417883bd1b1a36bc16385d11b923714367842d02de148433b837b063642e421584930e52086c6ca865321ae19d2394cbbf218519de1de8d8d1b5e0b1c2e88dc91b8a1b3c216816f0a420a4c3c8872d0ff21dea338c7f90e5a1e441494069877a36346d785d11b923714367842d02de14840348d251b7e0bbc011838d0e520bfc19786710e5a1fe42d386050c2a40fc6e1854b0ae919c66df82ef00d234940118dc5071a17446e48521077a36346d782c70d9e10b40b786771a76086c6ca86530e520bfc19788130ce21a946e185770aa2061c6b947298ba237246d78dc50d9e14841de8d8d0f4a1ca43fb877ba1c2169a39dc801102519de1c6802305de1b3c290842f05260c0c85a878e885b01a42e88dc9215e1ff46df80391a7610bc86940699b5e00d43fe81a91afe01a48608d3a80d336bc01a87fd036a17446e48dc50d9e05bc29081a91afe160c0ae807d17822ef433b842b085e10b46df82f106360dec2d287f50e4a1dec0cd8287051201a403384a70f9e1cec3a380bc8cef0ef46c68daf006a1ff40da85d11b9237143678521035235fc2c181871ae6438c2d087f70e52204413a8676a1c736bc1de903f04fa078c6dc50e18c0a185481f90dd1b85435e40887290f1e0a4a3fec3bd1b1a05840b885330326370a2e8cdaf0ffa435c0d48d25077a363410e8d9504f636e40ed85d0a1af1ff429e816102e2087401a8d95213f0ef46c6827b1b72076c84f47fda1ae36ba39ac7350ff9437e4138776a1bb152c2b947ef89f21cd43f750d58b9243362c4858b098905f628c801d02fa146400e869f01fe09721dec3bd219a0ef486a827d1b5d43560e08d7e877b36bc86e8db9077a372413d90d4a1bb0ef46e48daf0386435e6bf821d2179435610e8d94a17f436439e50b985e200f429f8316a1631bf438f475385e200f429f8318877b35cc8588da3077a062c6e147318e621d4a1dec3bd1a7642fc8578dbf085e198c0b0853302e200d485c90d39a4a36fc5df8dc5076e0e3451484d9088d42e685f90af1b7e0ef469d842f0a66434c6ca816102e200d469290d5000a149c86b8d7f00ca42e41bd85cd21b714142b950d9904e1dea86bc58d034143566d78d251b7e198c31c86431b8a0edc367838d146228a426c86e4a1a7056c1de8d3b217e42c46d180c90ca608d410587830e4a1e8c40790af1b7e0bbc2938027085e19cc18086a5065e370c6e590d18c8615e2867c2831afd43360e48db8877b0ef46bf8039217e05840b890b11b4614cc6e1818b038235ca1ded0c11b5d0ede1de84ad076d431e83c8132a17f42fc6df853f036237146d781af1a4a068c6bf816d21820a0c6ca821d1b9214846e486cf1a76007c0328583177e431c865c5a52193020c3fd87418fae1d02863c2f106f60c5c18d90c58926430e26c8442a183086c85e50bf835e34940d18d7f00ca06c46e28daf0a460e3485c90bd8506365285dc77b0e4a429285cc02305de086c10e8d3b1b9210bc0418303216f1cfc85ac8170f4942ce0328082a16308546ca8daf050609ec6bf81c31b7142be0b0803d0a7e05c2856c7f72157205c3b750a98a4a00940b550a78b2e01e40d050a58e7a020a851c7290fd613e2850c77b104e1fd284fcd250ba302cc69a45cf8b9e13f42e8509d8e8e426e41b8760a13327a404d8b60a12b425484c8afb07ce2c1a84cc3ff07e62bda84bcfd91fea0b0c8075095880a0fe41f68b2ea12705b40708230a1230b34847c81d103e1e62845d08b137615944dc508d90161ec2845c5670ad227a22bdc6410af315ec27d8578a11306240c08d64a10f044c0a5508589d641aa841c34f067e11ea1b3d07d0c05046e08d801c86c30d9c2318360a1030bc421e853b063541fe37d871ea0fb16442c784c4a0f70dd4262858f07b941e608a8117003941de3ed9075905e1f22839c11b00f541c641787daa0df0dac1c847c386ee0f7237fc4ed08f61bfc26247378e6e1f0a836c4eb06460dbc20483d6a0d70c8c1ed506986de0eca833cd6b20cb361c831c18b1b1d418626f8134a0bf042482ec761106e1d5282dc4e9021e1aec09e90598dd6415e3b487e3107d415625a86c508f61a7c28c50538b061682828c5450b0a1782827c0f70232054a2d7c5af0b821462826c5b10b861462825c49104da1aaa824c29d2081411e30686091fed4116271847f099213d2821c1130299410607a813aa07f371c6e2860b1b1940f62718407091613da81dc4cb09c60ff481cc48b09e101b603680710989) (ReplayFast.packedGroup 6 0x1a3414d9102a30304ec6e382cca2ff41d440d50e189c6122426690e0a18b108c862478d905e1e323c3c8370f0d45f640d86aaa2f717dc89a5179904645de3f1875d021145d6035801ca2e7443c40c51358d2e1a6c28c50ff853a43fc89a5171841208e28b7d1130599430e21190c2a20f1294883516b903a132c40f916aa2db183c357516b8fba13d287fc761052243fa3cfc7a10f3d43b63f0829121d945a626f812ea2cf20f43e0c80b0f8145963608706a2c71a0c26b86dea0af13a41549056a2c3138c34786bb054a457e375911109e94576246915b8ac61aba873c2a721cd0ab608982ac89e3121c20084f0a2b315442ba515788060eb28aac4570671454e22c8102a2a3139c34a82a50dd5415e35a90572081453e243840309e544963ca879d106e1f8c3b087e1224a04ea8a6d10501da1f9409d876b8f421daa8a5c4c30dbd1e2640f8788a29304148a3c7dd228b207c3ac51438b3e40da82bd057220d037e06f801ca1db43b416450e7821e439a880c29f2202442a6e2cdc5106945062f783d4a27b03c4151913ca27f13b415a9042a22f445c3b0513d8916138c087912f027544ee36486c70a311da63b490ed059544e62118442a26f0c1421f513581ea43da899c423087d44c63f187e0a25f4174082512d81da43da895c4ed057a17c4385406181f60c9c23d405f80be000c030512989da0af43835127a07a1f6441b876121ed258e2a5852d12c5449622684f4a247025406151218bee17f428c511f8be21c1288ec7db105e20b488dc6b705221b4a88cc4df0dc1178e2f185e90a3144562739114a22f20dc3ec50e789ce439a156c4ef055a03f40a6511589ea1f6441b90e78ec220d487350fd89ce43f2875c485083a43aa889c7e121db1f8c3ce47c9a1da1f22888c7d9221f20dc41a510d89b616ec370510b89ce1a5414f86eaa2131f64822510789ce1a5415486eaa20b122c27a51038dd6440641a90ff906e1e5416450fd899a36fc877882d089620bc3ed84f4a1f741c436950f9905e20b287bc4e90532043c09d50f586761f243d6c82f0f5943ce20e847f086a43c683b9044a1df139c35a8dbf0dd620b4876c82f107143ae21a810521d31f244178756a1cf04ec22d86eaa1c7152c38250e18da613d4838d0711059433e35b86d2a183026c06150bd8fc61da2840c6ab1b931f843f188229b8f1d846e2c8370f2936fe35a86d29b5f124c26c84409b2b135418284409b1b09cc24881088ab315642ab847a9aff1a74383405582c6156402a4d73833e146269dc8231a6b1f8c3ae4d258a5a15ca5e1c52f0ae51dee29890830aed0eb66d783ad1b2a1dec6928bc31afd34960348d63038607546c681811ae52f0e1d68d95050636ba1d6c0691ac600546d183ad031a36325dfc03300391e0e2c6806f035a06823b7c7830edd1e160b3865d04a242040bf46778a5a19da1d8c63d0e410eb600a8da3075a0ec46bf43ad802a368c0348d63075a36bc0e487849027161439c47a7809a11ea3c8c8010f211dde36086de8e73019c0cd43b180d2358c0e083ad830635ca1d0c4df0dbd0e7e86c876c86371f5c3d3416b82b205aa068c3a107621312067c39f098900560348d630432372429482171a7600946d790c102ce05640b5876d104e1ddc87080cf002a084c119823b047a36e46b9827d1afe01bc8718593038a371c69a8549008605d200ac0691ac60564294802502d61dc4400875102ce031c06880db0036001c00a8bbf178610ac2178dbf06361ce46bf431b834a438c85384fd0b2a0c6c1d684c48e7310bc6df80691ac60564294802502d61dbc40b87f70e7214c429b8dc31b8a1b3c81f827d1b8e07446dc4739885e36fc215801b000e01a46b1852906361ce41bd8dc50d9e15f62c185a4819f43840348d6302b208646e48529042e34ec012816b0ee61f5c3d3877110021d443b788170e7e1fdc6d790c102ce2efc5e18d25102635cc0c28dc3219e42f410980070036031c06780db085610bc6df857d0a620c6484190e58a9a14622bec4fd0afa0dec18d50bd80d2358c10c8dc90a52085c69d8025177e2f0c11f82410af20cbc84190bc902743040e481c11b7209f46bf457d8afa01a46b18529010601946bf858d1025438e0d281a0a07f181c81f50e1a182083c6e582dd04f1435e30387fca1a70c9c00e50cf80d2358c29486050c5a18e46e38dc50d9e40fa860c16700d2358c0ac8bbf178636340c0818f1ae6370c11e855102fe003c0298213042e086427f865d1a763724012852902d61dcc2bb87d7065e420c3d390bd9b7e427e177842f060142060078212a07f15fc2d04bc18c0a17225dec49308f5258e311857480ab01540bf495f807642023f9c8170fe520562fc85189027371436785a48f0b09f46dc47238e4600023c1c8170f1d1d7e40b87f68e7310ac2178dbf077b0bc41d7831a86070bbc293842f060501a61de8daf006a01a46d182151b2a0a0c84f8d7e8e53209c3c147258212174639c875e877b372c2e88dc900d2368c1de86530e490ef60348da3077a1c9610a8d94877b1e1439285d11b9236bc6e286cf0a420ef46c6815f050609ec6bf8db90e5214cc29f8dc31b7e185417787fd03ba371a394cdaf0e5234ec06482831afe17446e487851b8a1b3c290816102e206a4692801f0e6210ac2178dbf05e20c6c26d86e31023)) (q (ReplayFast.packedGroup 6 0x1f843f188230fb220dc41a84df04ea122c2718889111a1b948fb8a190d1a1abc8b5855d0d66477c37485d30ffb05e42ad44f59422124c5078279142a09d424590450fc21f743f1881f10461d6435c8493141e41143ee881f0eb21f843f188230fb620bc3da87d9106e20d426484df0d9a09d424584e3110e222444586050e1e286434686af0d56439c2ae85610cc6199c4bc811302020354217813300fa1b6c27a8003001a024c2dd86e30d6612fc36286eb0dd20ecc0d087fd06a2360413e8db289eb13d44fac02b00b11b6e1ef840f081a47ac50544f588ce1184444888d06c242bc01b822f002a08ec10683f102a600740528a0c866f2854508833708c2119427a8a09092a1b6c50b87eb899a1d7236dc4d9141228542b482750fd647cc36d878f14311b6e444888d0d821c142f791fd141a1b6c1f486230c4a3f4a3f5ca09142a15a413a878f14321c3c2bc805f1b491e3e2b482750916138c34686af103a207c3ee840309ed13d650a8a110926283c3c787eb0926283c23284610916411427a87e114321f8c36091f710461c1c5098565238a472a3c7c493141e2854508878f0fd7157c50b478f942a09d424590450fc21f743f1881f10461d6427a8a190e1e1ae65098565238113d682287dd103e1d643f087e310461f6441b883509be119c23282750916138c34686ab0cc6439c4bc81130212040407880d5085e27d41188133215e00d46d0805900921aec12e82950dd50cde50a8a11066e285c221c4cd0abe283c211844304ea122c27184f50fc21f743f1881f10461d64900455f891641143f087dd0fc6207c411875924050cde8ff8a11066e47e450a855f142a284c336c565099209d424584e309ea1f843ee87e3103e208c3ac91c08abf1c3c50c868d0c0a284426486cd04ea122c2718887111613d43ec87e1106e1f8c41a88230d561abc333866d0abe3f4475582930f1e205c3f584f90d721ba43fe8eb30b7618ec50583fd1d5d3f463318a110992122c27184f50fba207c3ac87d9106e20d430284df0d9a221c444888b02ae044c08080d5085e08c409990af006a05c435d85b50dd21ff47e851f9942a47e49028a16a41314bc34392078a0e15ca902c275199a133424584e309ea1f843ee87e3103e208c3ac9203141e4804221c4d90cc60394221520384ea19ac900c6ab08b604228fcca1523f247fe8c38a0ea1c71a6c871516b89c61b7c8868663141645ac35551fd8cfe19e42f151f989be09d424591f91426159482287e10fc6208c3bbc6af0d621a343318777143147e626484df04ea122c444888d23f211e423584750d1247f450c90450fc21f8c41186e50d56198c36f86c320aa45844fa51fd9112223436084df23f71b942d486e0a3f3132426f8275199e122c444888d23ee28643468ccd208a1f643f088370fc6208c37286ab0cc61b7c8ef90e722c20c944bc89f501fa11ea8fbc889111a1b0438286c109be1b9436f91f58cf6178a19bca15142228242b491f5141e136419b518789b2108c0729186a3eb282450a843f208916a62d491348dcb16d434086e4a3e7285450485690af23f6a8f8c4eb064611ea8f3c34708f51e960fd861e8ebf1d7c3d247bb90661f8c3dd47ad863e41bc19a87ad0f69441629985748f6328243aec4e3220a10fe3f087dd0fc6207c411875923dd0cde211849104ea479c22d845702121d6c3ae880b0fc61ec441183370d620bdc331843ea3df124413a8569238147b627184f4a3d741bc50651e98d6e43828d3c0ed234d479e211849104ea15a48f286af08b22084411880b0fc61ec43ae833702020bdc06a8440a3cb124413a856923c7042469d86aea32313a48c851bd87d246f26e2cdc50599478606a91388ec311343b051df8d8a1b0c28c51dd8962476e26186e28f5f207c3d751d9a28e04028ebc759103e1e6416451c1a3820422835c5f320d5460e2739182a23f1c3c360911ea3ab1b0415e91aea3071aec8c151d38d5e20648e8c83709ce20d4375511f89da447a8e7cdc90d5d473641b883522a1472e15c89f4a2a31aec8a85115a22a4726226844b20b1471e24486bb054e44528e2c26b0d1e1aba8e1c59b0dc135fe27782bb1afd41ae27780af20d510ce20e8432a30313a48c0476189d20b343ca8799106e207c3b0881d0276470622d86aea37f161c89a51bd863e0ce23ebc621103a207c403472f80021f5c397514d89d245328ddc0ed0209410627482a92081450619191408f430ce4846875a8e9f1e843a751b9a28a1d226e7cdcf1ace06146bb47bd906e1ef2085c02d00b10406085844d020146be27691aea36f45143cc51b587e228d289bc423226d36562118d94a36715a4246831f07da0ce28d8c7e50f3e0b3a8d7c70f0be21c22404c80b101146b62b286aea3571e5416651a98b76136c37151a78d6e1a348d0482d8d56095e12b882ca34b0a6407682c91b8e43da8d1d0f90f2d4686153905989ce41628c7c491231d440e8bf86aa81cf139c88140df81ce037a8cfc4d70dc5467638a820305c9466e1b784c4a33313041dd519786d213128cac5f10e41464e11d822ea2bf138c26686b522bd4646076813aa31f041469d86aa84af20bc40d425584aa11e412b518da2aa1a9a82cd0590275462e34e916589da1c448b250e78d76439a8c4c41d0cd610d28c3c6830885461614882c8a307) (q (ReplayFast.packedGroup 6 0x494e0358092829b11e40a651f7881a47da928c113249f03f415b814ca49b0c7c04d924d0f7d412e8258434a49b1ebc19c515386760ce42179152a4970e54924c4a10da1491e112812ea48b137c921c0e50265490607e869d05760962905c48f0cc6111c17b833b24160cd291fc459021148f625f83baa4771a7415d870ca2531b0489450a9821e42a291cc04500b548de076872581361c9291ac10f0f2548ce3838705052a174c09f83c924631f043b3522fa3be1312916c59b00fa0e5a915c49301ca3652914c45b0d55489e018802b076d489634c820f0cc1488e25086e8a44301b40495107a136443c820d1072081487e34e82b90e0d17961ba85e507a9487635a921b8d1a1ba2399c41d06ca0d8418e82f70e6641d42185219a3d634ec8e25217805a016a875c5070d0d03e607c90ea8f7f1d943df8724a42b47ac69d8a148b3b167436852138fb2484684d920f854e48360879190a41711643528108a40b44d4382520188b20cd28ffc48b0ac60cec19c845908ae040c21786a6a3fb1aec8fcc68d0dd5478633191e087a741f41e98378a3ef0c8c1eb51f38926461a8f5c0f104da04228e5c68d22bd471e0188314a3831adc368518d8ac646328d7c5350b95205e07f8816a34f17cc1ec51a1899219ac8229077a0ee10c28c9c7d9213604e28c5d11123d945fe219917da0ea1f6c8f6516b89861c32406c43320ea1f6c2794737878a186c39b880ca2c303943435137a26e1c328a7c0f700394506346913f8d6a1baa89bc5d307954496245820aa1e70a8c09d50eb841a034a874d17f0861439e1b783d4a1c7121433584d1086a43ac83a845b22f942a635d82a320b1429e1b583c6a10f128c1e3507b899219ac835c4f320ee10d282dc0f701a5415622390b904611f4636087088e5f1cbc3e8504f8a620c5a825d0e9020540fe3318a1486671f2c199903f05ee198c22350498cd62852821c109228a40e281fc5630d6140e63ee820a9fa3426c3ec820a86671ebc3e585630666115c35748378d821c12417d1fd0e0920a61b583c4904f0e6426246b984d21ae240fc02d0062110240ec04b08f5205e07c801c8e4b1394392480b89c64492401c10f234d200608791c68fff132487947ed891245823f4c4eb20f51f9e153905a8fc710348a0473989c6453a030c4ef00c113de28d903e82b7056c39c415982b242a209ec4e90279082e27184f682bf057c105417582b605d20cdc15d03350bfe17782fe86030bbc1804437883a10da1e3c4e5078d10d620e84348863107421846eb89ce1baa09cc4e9027104fe274813e8ddb139c37646e989ce1ba2378c4e70de10f3627283cc879713941e543c589ca0f121e4c4e507911f363f187cc8e9b1f8c3a64727902e1c9a3e7c8290f9d1ee640587b88e97202c3a5477990161de222ec81f08b91f2e40f881c8f6720bc3d947b5905e1ed23c9c8370f951e2e41b878a86db1e4c1b647d58f26200a3d4c7930f511d46400875089f3209c27c4723904e1c8a3e9c8270ffd1d16413874489f31f9c27c47d18fda13e23e7c7e909f1129e3e984a68f9b1f5425347cb8f9e129a3d9c7d1094d11763e6845c8e671f2c22e436d8f660db2000c73300011cae39580008e4f1c9c0004eb38d1a36be35d8d81821e4682278c4e309e1358e07a813b89d204ea50cc48b09e7138c2794a178926135489b46ef89ce1bba50ac68f2095284e2749048942313b48714a0f881a41aa506c6c1235d282e0aa913e8f0b108c6d745578aae1e12181c0270605204e0ae8812941313bc84347c389d61f0a189c2f106250c6617883188cc3109c33040d38852034a0b8c16102e105fe0b1817e888f108c223444188461102222c42308890de617a8378862b0bc418a431785e20c5a1ebc4eb07ad06860b281a087b313ac1ec43d589d60f521edc4eb07b50f7627583dc8e1b13b4386470589da1c12384c4ed0e1125e60348d628427059c109415189de0542446c4ef2085052e277814a829b13bc0a6414f89de053a383c4ed0e0d1c2e276870a855b0554156488b855e462a3c1c1650f0522260b290a6910f13bc827483582261f8607e82b702a713bc0a947b1852a46423c7c20f0a311dde192847a8eb3105c7d247258272128c1e346db86d60e3a35cc0f10abf122c2718109228e40e227ac48b0476411219bc36f077108ee39287e4802b284450a8337002a285c266823b0f61110e8b986aa8477110c249855f141d005613c8a151422222444684df002a28243ae84c90996283c505842301ca461c341844708c21194857878f045e286411d820f0d821c3437185fd0b5d005627a9187141e284426f8279142a09d424590450fc21f8c41180150eee09d435c8a190d3a13b48fb46b989be1b948c38a0f208a1f6441b848b1112223434690e722d625e425d86c323be03f41929054802b284427a9187141e41143ee881f0eb21f843f1882304f2285413a848b0d72461c50790450fc21f8c41187d9106e09d4245870f14321a3435786ab21ce15744bc80fd022613bc33187dd103e1d643ed882f0f6a461c50784c909be040406a842f026601f436d801500560164193804506ba054c8579192802b0d941b08323215e283411783f1002913d65088279142a118423184650926283c27a84df04ea122c82287e10fc6208c41a8777942615943bb4835a08a) (ReplayFast.packedGroup 6 0x4b0427a52c5a092372482252ab899a4452510c7e50e9e030a50dc40307e228842f78a1aa3ff132427950418bde0f52393d11720891c9600a92ad0e4e1c948208a1f02aa260c07691ff13fe222c9688a50a3ff4bbc5265041802a1c9439390411116055481e87d921364b8c445903d0fba45143d787cb0fb2426c95591ff25b94aae0aa87d92136222c97a897aa0834ab40aa92c5208240f496c8a44a08341143ec87dd2136443c95587cb0f5e45148ff904112f54b168e08663258a291490a89fca58b41143ec92d7213649a495f504193ee410451347258e4a00540aa8983149e03b452092ad25894bde3359214a5eb483c51352f38566180438552f192f649ac4fb52e188f2054a392c7250e4e4b8452387eb14394b8600a872702aa41143ee87cb0f5e45148ff92e112f547fe20391fea5df158c90c47258e4e4ab4392523782ee0072392c01502aa1c9491b898114924bb6909903ca46f005482287d921364b72392c01509c6181452c8a45257e22944548a2309a2101c81e841d01da1f643ee87e521361ef48a2874f0e4a040c51d80d901ae043c35b81390f26025404b809906d218041ec872308361cf41bd9236a5d717f489d52d98fb2443c84d815525ae4b620cac2750aca07ec0ca52d78fba1f2c3ec909b2382198c50a92d725754b562648800a5574b545014d81a57e49ac50147278e4e00549558d8114a205544c192e981da4b4608782a70d764b4482c50a981da1a5485452b5907641026c0c0150e4e4aac6c092ad25694b962649115821e0a9c35d9114a56b005495a92e4a5cf1a3435552e5a07a1f743e587d9213649e496e52b5802a055481e87d921364ad4971ca49241e260295ac015080e198c81e87df10121f748a287d9221e426c26f92dd25c24ae434692b50dbe1b74359859b0dd60a5417281f50aca188295ac01505c24ad2970c4c9080e4b7e07692a6a5bb296c90792bea5b329244fe904113014b56887909b14b6410495f52aba556226c44c92d4a5574aac96c92db912e225496a52d9911641143ec87dd21361f2c96b92bb142a4afa96bc88b24d22854441888525ab0acc8df5269911622ac4538a03237e0a5493451bfa3821b0438884df0dc214d48b291bf0e114aae33191c18e221b041d04d81a55a0b7c96a92ab14a205544c180ed25a2360433191c09b03137c36f86b31b014b463468a4ca5570984955827725a14b5616f82d30d824594384869b0d2e4b5444d889909be1b8436f85350b0e146296ac2df0d82222c1d0866325a227f4522903d1b922852968c2610992101c95e4727802a1c9c0aa898101da29042038a47099a2914953c2750abd1c9e00a92ad254e1c9c52790450fba1f2c968927914b14b465278407208a1f7c40487dd228a1f6484d815513124b4450292d525ae0abc34e82e50e1629640fa85d30aca187a96aca4f05c24b5296bd20f14b94b5620392b514b14b4e3008a3ca56b09d495a52d194b24b3e3ee92cd8f964b2e2b291c4a58f1f6484d926aa1e703d482287d92136043c8794727802a4ab439392c6a593074c1ea45fb8d3a17ec95950a5800a4292963c155130603b4962d2c7238329348bcd27904ea45e2852c4dd010e431a393c015255a41143ee87cb23821c9c8529279257d429626890450fb641d421a80d70862009c17780ed208a1f943a787db21f2101c26890a509e91c9e33592bf208a1f943a787dd228a101c95692a70cd6229445480ed0cc618140fd80c30206025404b809b0132035406c80d7085e1c9c51d82310e7e41b485792370b9e4b128e0d0450fba1f2c00a92ad23824afc335927984ea1594358523783f6030c06280630105470682287e50e9e1f6c87c9075080e134495686050e2e48dc218843505de009c06b92a9214b07ec13a80c3018a229404b809923821c8c852523781da41143ec87bd2136101c27184d1083a19ac91b86b7021e04e43c9809501360da493c8a3aa58f19ac52652c58b3e406a961c0bd027201f40868132a58309d41348a02a57f05544c352bd8abe1ae407692bb82aa25da95cc155131548de18e8323246e28ea95bc09b02714ad60fd8f851b0e04041a6842f1f054ace157913b0e0d4ac685a82fea55f0aac17252ad890a122c52052a784c24a9c52092aba07a05543ee8981228a03b408452a7a556098413b92ad10464a9c898866b208a48544ff52ad84c209dc2b286b1238a19ac50252ab84c229345228155130e4aa607684f4a54f281452792a581e213d2951c16b0f521dd2950c5fb0bea146294fc537062d4a7635b8792a4df49bc09c529b8ed6209294cd13123d94a5e92d8132a52b0c8c1ea52498b3e49241c7529390664a468988a188b5316d42d4528f86d61e4a946c4c107714a2e18f8828a513132423f83f505f220328bed17d08694a1e18c853707714a160a99283814602a400e528189be49fe8ed9168a4fb102c1b791a68e4b0c7c392527ba47a1b8a834c40b20d144fe34a913e86db0db400052798c020f7293bc36f07b949d629f842ca4e73b4c73481851ca549c63e087dea4df11641e3526d87c620a2935c2a324d3043c6b152678aba1a9a8e0c59f238149961e583c908b2128c09c526388ea0f72930c6c10e1e487a87ac2f9099e43d4219525fa20610d292ed14909e5496e01b8316a4b345143df525788b6157a92ac0ab1411)))) (q (q (ReplayFast.packedGroup 6 0x16f434193a31a4a3bec0b281a7209a0b9413082930a3e08dc3c88ddd830a062478147919f32060478e451f917e22e4267939d11850a4e44591650d2e1a6c38886c109be1b849d385bd1a4a0a4c7a5827b1e890a4e360871109be1b7c3708efb034e0b9411291650d361a5c0d6888b274e4e8c36682c11dee147c3b8879105263d2228fc51f02d60094010818f1bb93bee44591650d2e1a6c38886c109be1b849d385bd1a4a1b7c9d193a91df63cb6797827b1e593bee7b18f6d04f6061477d53a98e220a0c1458fe89e870a0c1458f42a74f058c0bf801320994e96855816aa74706c411182e4a7430a0c7b6539f87d64e7c48383fb11f14e7e20083f5123d0fae4a6890507d624ba9cec8c72726232a835c01922693f9623f906a9ed30a2c13d8f669ec73da4145827b1ec53da67f282831ed14e6e3a787e4a73309ac9c952c1a58215ca9cbc28b1d094e5638886c10e494e4e2448565239e47b29c8c009001644d29c7c54d0d414d860aa9360a7170ac49c5482f905e1b829c6c49709e54e2e0aa82e8a713119c158888ca70f132c279538589960fec27953838156029400e53818916100c105914723d54dfe3ee903aa6fb19441e88648a6f700e401e8440a6f31364899530181ea1a3c24482a912ff4c044bf91eca3c31f2c8a291e09b2b124c50b8d950cc603548c7530da61a1f6a9bbc4cd09e54dd63a880da893b1d9c3e0876509d2026c18f845d093a0f1a9b9c49102094bbe24892eea3c312448f08a14894312841e251e1a3c204128c7c68f231d4dc62f8870b0e12119434d84af088244e429d913aa6df0ddc00e536d87b60f6423b84c102a54dae2498d94a6d3162c1bc536789260d929b2c713056a0ba29b1c033006e11029b0c113026120be36085a9105d046e9a48151029e03ec08d535fa26a1c2a09ac4d9111a4d24089846701f6053c096844100d600dc00e412b825612c409a535da27645ee383917b0e114d6e20685ef0c9d4d6624591eca6af044c26e812ea6ab1aec97853539d0e3a2c1418e729ac7119c23b83628e4f1c9c6b153518e2a44329a7d117143145f6264917ca69b1a5411c525d82aa4d2a82dc4c908fe497208cc11920b54d2e26f9346a69303dc4465347822604ba840d08123d94d1626d93438b8e1b829a0c5c707754cfe1e88416a4bb0ff492e533d87c64cee1b583c8a67316f43705337897e1c22981c0f12605453e07d914ea66b12c425782b5029a0ad43835333805648e2881c66b22054cc62f88648a65f1f2c357532d8b3e1adc36a532b815e053a881d10308614ca6159870a8f9b1f34419532785660ba2897c10f054603d48978d62a64b1a3c97f53238342077c990c6c90e194c7e2de81bea63b16f40dc531b81da44bc8c853198f1220ec8a85317893247b298ac4cf0869153e2a7854d08f54c3e98783d6a6271214988c49109162db2987c1e707a94c363da8394a58314bc960530b88120ed23b7c76f05254bc697884f2a293452481d530981e2041268ac4cf24bd344e68986cf1a2910ce17c843288871ad422186ea9b931aac6e484f2a60f1a343478aa2a60b12443e591450d5e116c082530381da2662980c49b0932416297fc4830cd6134492f518f81e2463a97eca1522e745cc8a852fb880e2862071c30d01c61e1297cc6810db94bd686c819aa5e347443ec52e984ea0402971c4db0b760eca96ec66b0d554b6e03a801ca5b3149c39752c18a5a1b7295fc0af07b9295e27c87a28e671a7496b47258be21c221b6c725002a0db40aa87331116295c4c192bda5d2294252bc88b02aa295c4c08a49148a4aee0768eb294af05548fa8a56a5730a5413b919ca3eb09dc6c04a578992222c4c28a571002294a6c0c2ab23391cce0aa92ad0e6636044c18a5101da29349078765228a441a6c0c1551b0226044fe90a9149136062648d81257e4aec3f692b89b03411407687d90fba426c8a28d81220f09d40844a1b8cc61f2c50a497fa20e1f62457c04913e91cce8e084df0e221b0437085350e66226c52588990b5247d43824733a5b64ab41598732913f16a42f187048e67137c38886c10dc21c2444f87330c4e0b92399c6c10e221c2444f85ef221a13240aa82610e6625f44bf83e725791cce36087110e12137c370889f0c46189488691650d1211d423284c909c6470429a866302aa03b445791ff14360d743999269806210b2457d1c10cc61f643ed87dd213641d43e5926908621ab417b856906ba4bc244fc89f114646fa44ec2f509890db6956889d002a05541b68a4f130629444018a4c86db00540aa836d1302262495f92b90cd61a3482287dd0f96228613a86aa86db03b41b68a451d6629221b6c4c906da445452e436d8992107407684e3002a41143ec87db213641d487c92dd0cd6468421a80d901ae3acc177909b115e0db244ec015255a1c94960869d002a0abc44e92d91495227634e82af113a4b64521489d8d3a0abc0aa889d25b2261244ec69d055e227496c8a54913b1a7415792d901da132420e84e3113a2284529866b234241143ec87db213641d487c843501b2035c1b6c10f0d6e04e43c986d1012e026c04c858106fe0db296cc71325af17c438552c182aa4b044c1898113124afc96292baa58303b495692c113fe2934136905f24d54b468a28108a5834b0452389fd099a4b1c8f652c181da) (ReplayFast.packedGroup 6 0x320627584ef0c5207ac0f8819d01612ede6478cbd0326061c66b8bb7280e313263dc16f02c212d45dc847109da11cc25482ab276609641728179041e4f7410d821d194a48dc64086e3037631ec38b8cbd0326335c5db8629274607ba640cbb902da05bc15593b302ee11c42398259041e086c1729237194a05e40b084ed1902503428c85ad0e2d320627584ed09de006428782f11902180c05881ee990311bc230863b0c6a4fbc1ae805c98f712d427684a90dc61c5ca00851925aa33a413e8c810d9e31ea674cceb0d9e33a296ac4ed09de25b44a3887f12ea4b544aa5401896a12cc9fac5e70b3148de25b84a92801329625b84a9191e324c13e8c0fa80231825dcd237274e503c5dc8c93194a4fd4a11821d03aa303a9facca509de13b415f9395185a14bc0bc81d50ae64fd40dc4bb9a84a48dca078bb9274e508c0ea824d181f307460b8283181d509691b93ca977313b427782bf1772507aa11d3a727f2503e9d39423281e4ffe27693fea847088c9d39423246e09e4a128243184150966058181180d508e9d38c12994b503c6524bb989da13bc15f8c93197e061c5dc5421a84231240c48cc2a843061c0c98c52a83f32fc0c98ce6a7f34fe4609541d8a1205ec00e541b80920162a0cd3bd281207b42a8817e994b13b438d8ca4a82f086c09181b6a813012402281eca7ab063c66b5237a46e0a549d393d4a46f4f6c14a84b708e211cc2549409246e097412c816302ee0834a0b94190266022ca0a541984360384091801d033a06daa0bc4b709524e7409880e1282b021400e5237896e11c423984a9274e4e74098821701c20374042825f02c648daa09c19d246d50460cf81b8a81f12d427684a9276f1b7c9db86e2a81b12d423884730952097412c816302f2083c82686e3043a1a046b981b8a81313b427788f5054e214a9edc4ed09de4f6ca0482a528170a8c4d75409a7b613b4277898d054e29ba1cfc813073e05aa616d409191630b40c18c42a8135024614818d189150260c38181185d2ee66278bb9280f1544a02c04902fd500e2c1819aa80306a409953ff8e36309a8f1c0ed23c542868508812a7fb304c16f8ca4a7f7324c1698c12a5eb161497a53f99816061c60c53b388e211cc9d94c5b9996061c62d53f78d9e326a9fac63519494fbe9f78bc6a7e72e9c5cf818117394fc62bf85a2a0a30f0c82853ef83262eca9f6cc33191e060462653eb85b230629f4cc570d9e316a685cd070d9e342a689cd1319c54f9e9f393e91852063c62953e98312060461b53e7985a325c0c28c42a7cb12d42549338a7c712dc25493b0a7c3011402c53df85a60b5461353dd8952118410d821d22712fa60598be8a7b70a6c27684ef052e0a644ce53d989da13bc15f53d7983a304c1638c18a7ab307460982c518414f4e0098518a7a30afc0e4825aa79f019c0cd53cd89da1c7a9d1c4eb09de4e8a9e5c4ef02ae30829e4c58503354f1e2768716a78b012400e53c387c64bc29e0cc1305b232929dfc2050e2d4ef62a584eb09da161c3118602a77718148b253b98b6614629dbc5bd0e3d4ed61978412a76709dc12e53b1844204ca9d7c4b7095204ca9d1c06b27454eb61418c86a7571f6484d93a981da04e28ffc47f23fd4e9e2778156a7470114058539d896e12a40975395a72a330c645818f185d4e569ca8c97032230b29cac18d032630da9c8c18f1b0d4dde85685a2a46b0d3485c522f81360fc47e8813ca37f245c48a801ca2cb161c2e445eb8bd60ca41ea511989aa0dbc20585b7061e0eca86bc0a520e541ae26d922e9edb0c742e983dc9ed30d4c298803106313d0e24393769e7b121c1054f2d8a36435a35ec44908b213cc88b813a88ab113c22a86bd24693c3e26e809102653bde1f785d9107a1ba4225845709e649c41e2483d907a20fc3e09131078a11242794edf806214c41a983168b9b163429c81ab0b99189e7718e970c2a3b7a149c7111e22137c77b86c10e221b7c31391bf22ca006c149869b0d2e11d4232888b04264e54384850f0a02004c2e693a302fe3d8c178800b002601641b1841b0c02425479e8f0f030a3f02786c6c10e22458a785cd651b4a060c6ba4ef78d821c4431391bf22ca140438485c720d63bda77cc8090fbd3bde31391bf22ca006c34b888b04260a4c3888f5f1f7209f47de4d6d89ae136c216462782ca05848b2869b0e221b0438486271ec64b04370862d09ae06e477b4627852605940b381611ada189c7854d6d8012058c0b3801100b235b26cbc5370a761b726b5cd6b031e06246ad4d6b9aba06146b54d6d9b2e06146b64e4b9c9639840c28ea48f2308c406682128c4f3c3413e8ef885271c4436087090c4e458c1498ef7038e07347a18f2c8c4f1c4436087090c4e1e440e38f689e0306140c48f008f231c4414986c122c63bda313c7910c4e3db27b1c6231a49189e38886c10e12458c1498ef7038e459438886c10e121a6c3138d251ec541ae0b2859320d606827b6c7111e231b0488c4ef785820db417447918e221b0488c86c10e221c2414987910b0e459477b818b030a3c4416d8e4e9e5f25442b189049e070eac20b4efb8022004c89a4791a2ca0a4c38882c10d820ba43c887090b0e377477bc539272205c23c8c6e109ae0db228fc53902e10a4e8b2869b0d2e1a2438886c11116137c37086df0b8e)) (q (ReplayFast.packedGroup 6 0x34e16084ef02ae034c27784ed05821cec15f8471048612dc25a84a9184e1c6c2d3812f248e088435e86e28b4f0b042768471184e1c6c06984b7096a12a431e92470dc5034e27682c10e3e0b04069454389964452238c2c10e76150c02084b50952169c9eb847103921fe45d1803502e2087429c86e3173d1fe639d82c10b4e4f5c23882950a8601045ce87f897472e8c5d58c370306314a5d5c18b032230a25d1cc4919860614617451f806a147a5cfc2c127fd2e762998b99806a05c23fcc4ed09de30846038c19057e060c1268c0a8e770b0402084ed09de4f2c14d829913151af631a93e68cef14cc33a45438b4e150a33ac02f02e111c623884ed08e613bc9e845a785824e9a2a1c4b7095204c2069d3a7184d010602080d3184d010602081ff04024f32069c04103fe4e9a020cbb90082034c5cc82df1799141e0cf819d283a4f4c0bf4461978e063c5ce41ad8aa20f02069c0d317724ff402040d381a62ee40208277035a501c23085a71a2619dc28385428b4f11843668bb9008209dc0d682d505be4f1c39d8221273911865dc804104ee06b4a03846101a612d425485a705aa0b7c33a86e30a86301a33acbb9008209dc64b8c208b4f2ee4020827701a612d425486df192e309c1698cec835b06b402093df1771141e1698c26835b11840698507031219d40d68c350b4e313a33acc33189a169e0b6941a835b11840698bb9008209dc2d393a3035a07a40f78049096715540bf41ad896a12a40d481ad18761b8c2598c388b4f034c23085070312169c33a93e7179e075c5f44675a7c601022d3c1b702da506c13e8c408a0f2ee40208277186e335c67385070356169a283c4b50952342c3718c9688c32ee4020827702d2118416f867681a72ee402082770446034c64793ed1866501c9ea40d381a601041118bb904ee19dc33a4461980e06040c78c0b280e308a069c041044a11cc25b821901a6088c5dc82770952118416a86bd0e2a1cec9f38163009222bc0bf81b709f6141c284819d0d0e207c00e473ba80e18d431481bf274607c235ec04117720b5411193c70d021b640df93a3115e4f9c86e81f08cef30f40c0818f18ba501c6864675808208645dc8c8704f64fea2d3c27d18ed150e0d593bd03d512ce3678c9681130dac35a8ef680832ee40209395185a1544044804902fe0aac17283c113ea06fa1e0c6351a4902265d98ba7031a2e72020cbb918f62edc02081ab036a02241e08c6917b212cca1080b317de078413e941e896712cc9f58cce89c30d6402e44b389660b921e0c041036a0f049d744b3a77a18d433b81ea878302240c38193008206ac63d8bb704360f0413e827b18c90f062598283195a2eac65a83c1188d12ce6378ba3188231dc1e0c1e12831022602081ab18f62edc630808904364eb2044c041036a4eba020cc7b176e12dc2548041043a089c0448c870506303a044c041043a11cc25b822701a631ec0b7816d02c20f0425984e10376150ca0085a70aa250742aa93ef0c96022491a45a785e2089c0b7816d02c212dc28c867d1e1e10b22a1c2f109da150c006808902fe10b42a886830e2e333c0c98d0c8a87507400e857300924fba270c4b305e20f04020821d08e612dc11380d302de05b40b08bb909da067c0ce81d503b2507400e82e50a3219f433d8ca50e2d12ce1e08041043a11cc25b822701a631ec0b7816d02c22ee42548461088212cc0dd819d03aa0764a0e82e502fe0124652857327dd12ce5dc816102de31ec0208227043a11cc25b80d307821184254844102da13ac23784b3009205fc02e85070aa250741ae86870112105c38a93e4896705bc1e0846108de4fbc2a885730aee0d7c3208bcc8783010425b822702de12a409983c1284206a49d181ed0a9615cc3148cea87832e7c0c38bb2808331ec5db816f02c22ee425a8471095211841e0842b27ba44cc33082f1008212cc2a184e1198e061c62b44b3896a12a43718bb7096613b41728717193a14640cf93f48a8712d425981d503c606ec2cc88af0a3215449f744e1a842316c665852109c232a4329867517661cec1a98edf0ff215e41bd86050b4d13860c38b9f02eb0d4c02f404188c212a489982f108e212d4330913908561b8c5db8c8b1942326c64386cf0a42194c64b86751926203c86f828318c2067c0ce81d50a32037c6218543008208d40ba43c1977205b40b78c7b19020a5425a84a90dc62edc9e08cbf197a13841e093eb096a12a437183c1199d138627684ef15422a6c55792e513350f0627584e109da13bc1358b9113de2e145b28b7924d61aec34a810f01ea132423f841d0ec61d943d9845d07821af265fccbf02fe4fe416c8cea997f32fc16c8ce919d7333c0c38c5c99d301245e64cbfa7f201245cc4c81896a12a43718bb709da0b9438b8c9d190233a464b8c93197e507c0c38629194a313a674cce927ee3282674cccb0092329431493ee9997316c9f486cf030e331a652c4b308de12a42308049009e4fbc0f786410aee06a41af83b90859327630285430bda32746528c97197b32f43678cc70326061c685855118ad32f66658c5b032615446854ca5997e507c0c38551189d325e27684ef192e2abc15189f2993b13bc6498ca11936327436785210afe16843fa87d30bbe325e15382a5133532060bf8c812842322c621818b192d) (q (ReplayFast.packedGroup 6 0x13641e28a9685fb122426582fd24ba035421a90750fb61ee217ec2ad05fa2a9c1e2ca15104644c481d432180560d7a17ec48909960ab40aa91ed0fb641d48c480d505fa03ec07b84cb091247b43ee87cb0256285446288c714023edca0a42fd8fba1f2c3ec910f055a05544468a0b052a450450a8aa88003173457189a925d62bb49d38a6920761f643de909b0fb6132c4008aef0d821a7490682950e1a174c3008ad306d600041e28add23e62ae2000c6c10d3a426c90682950e1a17f426f848911d6239c0008663244a1b8c8268014800341d426593150862035c06c82fd0f7a426c07684cb09c6239447486c10d3a043c9068139052a1c342e9860115a60dac1f1809d013e20a4358845500020c8435f87eea74f17344d48ae3273b4b1c81d52eb8b9a26a457186cd0e42132c81d87dd228a1f2c4008aef25d647bc55c52eba0761f6484d926b14d223ac473869d18f6483456e829501ca1e14385870706164baa9b9ca9720ee29e293cc04900b9468687c907509a6120c335843124f21ac283bc3f505f241dc27945cda3424dcc2e68996a1031a3484045cd93c2173413b849109a60dec8f687dd0f96451413a84911936116c08086ab01aa198c33589d909b245a29b9c9e10b9a134c078826d092247b496287dd13b21f2c26c8c7723c24696249908aa34346949b980ed2342043c34e82af01da0dec64d8755213604e404a809b16b24e66300870d097e4e561ec83dd0646106a990d165264217229c8c0d501ca4bfc5b55373953a4dbe9358765265b451463752d5898a41f496a532383fe0b92971c2f7088d4b563008378a58709d48dd5169a2d244e294ec7dd24ff451464d4c7b89a612248f6841d18f619ac3ed90f90fb213a4269810f0d6e1e4c93cc37f0da146962e684d3091248b48f65169892641522e6c5cd13d648dc5c050b9a172111a3dcc3fd270d1bae0b082288b9b46944f084cb06f645a424891ed0fba1f2c8a29279132e222c4f6868d0fb2443c35d86e90ba61bac14a87db0f6a21b443484df04ee47cc4ec83fd04ea1aac35781010cc6199c06a842f046208b4663820f0b9a49fc261813300fa3cb43dc527f90de21ac26f83a10dc60b840f58179209a26122e6c4df0b9a1b8c26186c5026601bc0d481a0a4f312448f687dd0f9628543f68663238227b28d2d1a501da222c8d09237a07648b63ee914523d5486607680d5258547ae0768c9aa2d345a44f084cb0eba26e28b4d169234b469454e90a924d62e0c3b28a1b943647028d2c4cb20761f6484d880123d60a4c14a91a4a3d749ac55451e389be03943419054a2d303b4445916923424716265875ca34b1f6484d920ca3433acc5c15173a28e4d628b4ceb31645456e0768daea22f0a448d24761821e0a643b090f4a2230dac04d813924620f1a3ebc7d70d5d441e8d182cea1df426c88790eea1eb043c14c9180a1df0a84874d1f9094a464286fc29b1b8a318282ec29901da483482e8d8ca1af124413986aea11312448f14ead9d5a3aac13e8e76a0f7095c3684fe78be20ae40f84fb7811603840954f6b822e02140984f5d9eba3dac7dd82831fcd3d767db8f6504f63d727dbc28b04fa3eda811c2f3084a11ea674c48319d140860e681c90e190dde08b837700f53f960b3816304b53d8e26f8f2f898604c2654c29919513c0e1b2835f1ad714c42164d1380560172686cf771f860a0c7fa46b1883a133c3d946a98d52112c3584d0b8be64a52676d10f18c133ae34685d90dde459c99d4ce9a1d21ac2673c10f2539335e11882290cb2084a3e1c0a70f85333e426884f0039332e43d887f0039331e940922d025532f614d829119792efe8b480dd177e04c2661c0e5025d32fe2f99084997b1a34267866b21dd32d626982f9220532b607d80cb003932a614b829b1339329634793989943134c9964c9d80ea4c8a64dc491220d325e24892149927124493c4c8f890e456a645c4912431120624090f48d5b12443564c8783224e42640c4c91fc931ee23f91a098ef12448e24c6f892247aa5dbc53b176d31a62a58f6298cb0ddc86b47e389da1f8a406c47f09922032630c6bb053647e2250c5d909421bb262ec7690279316e1ed83d906564dba62bc4f108021f7c629c8090c41313e2bc841b1da5313638982e48bc71a6c34b913b0bc61c225dec42317790f161f4831f0789312684d84e90d6e43dc08784530f25311e21184d907a7131403b83d2905b1a344168dbe988708c411486590d0d1ab6347826d0d591ee61fe83970f7247fa620c2f1088313640728440987b0a4499648ad85660a4a448c8911159228e26f8130912322442cf88a2987743e43684c398cd640ca61bc6cb098930d626f80e50d0649fa619d0211f3e182c8114c2f8d1a4d52616c6df1853130c0974c2789861b82611cf2f12992f666b58bd9211235d260cc1ff255d303e22d813a980f0bc417a92e297df1b0427682f5084a137c08984c48f731ee43ef4be98b7a1b725eccd6b1b1d2f3e26c8440979b03f412e4bc79252244417c8948977309cc9b94bb7887a0c622c7c54b0b1e14625d5c48920f52e9e88891509747445c09e4b9f893212948a647f98d761baa39dc49122e647121dec0370a6e0ef22f3c5ed0bce1462069c4eb1e050106069804100291af631e82068b4f166428c446188c22e9a238c157025d) (ReplayFast.packedGroup 6 0x41068c7b0b5209dc07687051d6609dc1bd8b89163a1c5426f86e523c62dc418982f900be3702382c275104916a655085a914ed17462b484cf05f233a22d4c4df0e2a230446183f9195a1b0438286e1151a16a41b585d098f731ec13b8275104a200c58e83f90ad2017c6d28dad0af6368a63dca7701da12441fc827502121d6c846856922aa4792106c0610002083463d827704ea209410180ed1d662e2438a92ae98f72a8426f871501da31ec656caa3260e36ba63dc8c111861b043828c7b0dc22a342d483e70ba3026c919420d80c2000413a820d0cc619ac8628a9504ee20944018b70841b174413b882501f203b4274810f10061adc4ac895719361d543ab909b2342483409c8b71052a025452880e3218a1e14185867d0419209615787130d3a239c7e7870b1f96071c13e8f608ba3134c076849109d2043c40186b7154631ec64d87550ba21e4c41284510d5531ee1b4836b0fc62a32626c0ad003910ce26c844680c310cc03048e58fc64d6c25f83750ade4812450c78922e120be99687dc8bc71b0441743218bc64b5a030c001246e228403088e506f6136413b832120a923a63ae897a913f227c8f648e7855e3132472c4cb0eba263a450c061218a0c863318320913f1f743e59145114121f6045885d82da06fa35fc5ad0a31083610185e710f103e608a80f880c3018491b820d238a26d2106c061246e083442e82770d7e132c244868d07fa1aec9788295233a239c4de485d8d7e263a106c20d0e661afc4df420d8912132c4c7899d20ee19ac44f406180c209dc106885c90c31aec8fc82950e55217e15391fc90bb0aac395c20305c50e3e15582e2841b0e3c1fe82770e66132c24491ed0fca1d3c3ee91450f961f64887923710c6218442e89df10be1a3435d91f90dd20a542e98203130209d464d86ab01d603bc0808663045a424c1068879012a02f403f808126ea1caa43cc1f1282607ba1c7c3fd0e6648dc1b684cb091247b43ec910f11ca239c1c7829523f90e3e3468205099612248f687dd228a1f2c3ed87b50fb2443c13b82e50e2a21f443c86bb0dd209d435586af0202199c796842f071e0da41b583f513a9239e265848923da1f6c87c87d9221e138c33591410d6a36fc13f91a091cb132c24491ed0fba45143e582ab040a09dc1728715240627ca450c8e911411cce15787130e652006389932680c30ff40308489099613cc17ec7dd228a23a2030c489099613cc3ee914500c2200426588e505fa122496f899b0e2a239c14a8c2f84060ba217ec66b0912132c27987db21f2138c17e48e58e26122426584f30fba45143e588e50cd61aac13082b305cd018624484cb23da1f748a2806111d3116c64d406187fa0182382c5ef0d8247ec3824061899612248f687dd228a0184400d1eb1325018603084cb091247b43ee914511ca200438a84cb091247b43ee87cb04ea1aac3318be906d9239e8f687d9213648349aa899c9003266c4008aae91cb47ac44fc713109a213c4cd84df0fd3470436086e50cf6227c37043f5881a342a030c4cb091247b43ee87cb0fb643e4271866b0d560db4102806105fb31ec35b899d0da6468413f92f080c3098438982b305c9000600082fd15c6018455c83f5270229a21facab90d7e2b7407284cb15720fd435f8add09b203f424484f30fca1d3c089813300fa239235fc48909960fd427987dd228a1ebc83b82f922a60cd435284590abd018600082fd15c60184534843381e209b41c8c4cb07fa157a030c00105fa044c03080dd01c203f457184cb11d6239c1fe86bf2509018600082fd15c612242198add084613640718493218a1e148f9867d05ee044c07c84cb11d6239c27791ed0fb60ff43da8015026601f4042906f07220074569836900c20c9c05584c50d3a1fa43654433800203f417e8ae30912132c089843315da137c099807d23da1f941fe874f11cb1afc3f7c153012a02f235fc489052a0aec6178aee8867000417e866b15c60c8624484cb23da1f741fe87cb04ea495c35542fd855a0bf41908a9d162e124413686bf01aa0ab454e868f01ca4e445b58b81099e10cc92f87c70cc6443c8e0915117051afe1568a9d0d1e0554089934b170232d43f78b6a86431afc472832101ca23a235fc8e506421afa472c32111ca0554089812f09b223a69c08b1091cb05541568113152e1fbe26c812e86430ab419080d525121fbc53c4321855a05549a5832127020ab40aa934b06424b1459043218856122426593730cd62a9a17ec2fd06422dac22ac0e509b205549a34321855a2a74347826d129625340aa8321272203845c084df26c20ac42e64321855a2a74347826d099e12444a5894d02aa044c1bd934b025e04ac5c084af0cd6440c50a82f71032443c1908b810e2e2e0c8a0829505d207fc525432182aa044c15a8a0b2692053c233847708f203ec035870d003a4cfc19042fd88aa0bf435f80d5091209b407891488d7f0ab40728a9685fb115417e8663055a431421a8a9688ab0bf4335866308aa035407086bf0fdf09b4078905a8d7f122426582ad02aa23144638aa709be47049b08aa90d1a173414a86bb07fa4bc22e6c1130b9a223222ac2fd0cd60ab40aa934b154e10d626583fd0d710bf615682fd086a11522e6c14f00d632b222ac2ad02aa044c09780d501ca2a5c136918e886b))))) (q (q (q (ReplayFast.packedGroup 6 0x1aaa87fc26721fd4f8e2968570a7bf0dac358511f89be447a030d05d00c14f76371922520994f2e0fc8a4aa78f039493a53c1895e4f0239bc2310a6a310a238c66b0da5018613a847100c203b424887371d66483457487650ece1f2c8a287c1020a03549e38a6704f232d29e3c8e111c6137c8fd80010d820ae434e93c70e1a1abc2e9860108ae2b441f28828a3f71b0488fc70f23f6447a506c4c102651cde03084df11c6238414a93cb054628343608a6700021a7438685d30c022b441b583e5278e1cdc2cd86e327af1a0433d9120a78f2834450c565000111c60308ae708e2228453352758d0a430a450c2a30d1e03b4030837b24d64a6c3b288a10cc619ac56d80e51f9e08ba238c06115ce04dc4018ae90d3a0ae49ea84af09864f1c906876324ea2b6c0728470a78f0184573880315d24f5426184af026e11c406a80e521c64f1a9eac707232a1c3233fc67f0b861b8a874d09b221e43a29e9c6c10e1e4ce29e8c11709894cbe33190c48e6f186c39b880708ae4cba9e6c36b0f7a1e4c2278828a7970a641538ae8a78f0a6456d53c1898604ca9dec273222d15662ac817ea76714042848572a4ff13ec93f53ad8a12144c3509022986f144c28782f5186d4c9e28085090ae1494e8f581ff24a607ca990c3630c6e0d7a983c5030a1615ca961c6d9037d2e760d78b9ca5830f7431783d6a4eb13a408786b72341436e01e92749423017c6ac439794224b02030c397058204dc10680610aca22b41308277260e4222030c39700c24ef271dc4fd21b50e5e1cb8e3b03fe3b163738c8a872f38ec1cb81ff115a294271dc275058204dc10683ff189f18142b281fb1f0e3e146c38b6f86b215e23acc11504250e5e030839703fe293a1cbc061058204dc1068759264e0dec52787e9189e0e5c33190930c0a0abc34e92c316de048c0df821b04b209d40fd80ff00b2361a5b7c66316de424c118816f085a09d40fd8f83085e38ea627c37b058204dc1068061264e198c52783ff0fd2313c1cb909312a6255430282af0d3a4c840b7822b0462505c066819d1d891e463c8822aa74f13f427f86ca8eb34eb4993866306f61d6416d93908eb34eb4993866306f64e9c3ac86dd05be4e423acc061058204dc10693ad264e0dec3f483ff27660b7c16983970c0a1a74385860103f61d629d3c061275a4c9c33184d906f64e9c16f93bd0dbe130c072929789b2111c8629155252d4ef613b8396a75f136422390c50256455492d53ad858204dc1068605264e198c1bd93af27660b741ff8edb275a106a9d9c66306f64e429d7c2c1026e08341bd83ff189f18142b281fb189e3a4c74883591a854eb607290c4a74f0dec9938663272313640729168a6e70d3440f831682430484262537185063d827ebc60b1fad4d6e2c681a0a69705840b281b6872f4dbc55043938726125c1cb5347854e0a8c5515327858204dc993820ca537285494d926aa64f03b48bcc49122f14bae2b1902499174aec5284c5388ca119c12d475b8aca322a030c0610b3e15940768c9b0eb60ffc0fd8c52a5870bac17182af0e2d01de03b8378a09f0d2c82752b582ee097a8c4c48323113f7636888310f96324a7eacf891fba18447ea52af8a6e162c2e452898b1a172293fc5050b910186160813700c1497e10282ea871f07fc1c752378cae1b2a919c09b078d48160b0822ea40713f42868686973314f40d78b98a3eb06c42e74ec5902e00740bb825c9d073b1413e8e82a3d7069485c51e5806e10b2685cd151a15471626c82231b7d463e13a8fdea2e31a74385488989da222403784c50d9206828aac5350a6e111a68ac4ff0a1a1722673c1ff05c52c3e2748ce68bc7120c2468b0e80c30004030820d0bc6035481d87dd228a4ba22f1d15501aa1244347826d22e227942f189e701e2454441d9145020d178e43388652382178c3318d1513ad45c6136868f01aa4bfc07289d6a2ab26548aa91f513c945564ca80d501ca09dc4eb8983040a239c4f3868d04ea4bfa640c663190144be1f193868e0b1c4c472420d841a018406a826d092244ba106c0610e0a08328a9d07b0d5542e603780928e0b122406a903b0fba4514961420d80c2000410690b90e0a22b4550470584ee1c1285cc20d0fd2415414a82a7233a09dc551505581da209490647e981da3acc5c4420d81aa039410687130e662a5487182b304060984172420d81ca035410684d301da12441538b710cd6412a106c8030d6e043c2748b7123421d8c906406180020184106905510ce219485c89e50e2a137c3f480f113ce454493f883aa173124443388652172279c38982b326e24bdc4eb50b9a2a220ec3e58c77142a198c33589d70ad2416e86289b6a0ab4dbc1064fcf89b236fe86290b89a1714d43434ce98eca4ad265ac26d0d1e1f2c3c48a150472198c104822c91cb17bc4724cad85663fa263dc32b07b920b69358825a4fe1d92372c2d31d7d178e26f87150bc647021bec6c10dc108360308001041a265413b837d1b0227921bec2770e0a279c13a868d09ce1adc269849106fa275c33586ab105a206440d910f234209fc8a0437d84ee1a3427386b709a612441bd84d922d2198c355882d1032206c4108823221e43e48468d3522821b4413f8c9b08a611643c9836906d60dfc1be89cf066a0fd44db45a989b21312106c0ed00c2) (ReplayFast.packedGroup 6 0x522c099522f8bde1c82375c1670dd548160b39204a45b171c371519ba58e4436203820aa0d31a0c8ed4b7d8d6e1334a1b90710da92da6264843096c710a4213821295ff0dbca2183dc952707f4500482d880e0fc454747e3826e055c106d2bb04190c7634186dc85af13ac8cd420d96c60b5c106882d0e2a1f8c18e482d841a137c5b187150b761b74886947f01220b04341836c841b2d8c16b80ed058204dc302820d091220b4a418b52905b0b5c0768489290603b4244929d208a082c5b48b7c85af22b483482c1026e2d8c302820d0e2603b424482b304060b94130904301da12244169483021e1c4c492892315122bfc15182d7245e2cca416c0ed0912520c0768489245a082c4168a92a0d31ccc5b1c2c1026e41a41068b6301da5214a358eb301da2aa49c0826d16463654a47c4f516ed5216a4280ed1d6641a45b1948f171d51e61b7840928f1410e2019042a91f2d8c160813720d208345a6948916ee03b494e90448b0312242b1931b08021f742c08332a91b4a7481e4c4d814e313240ac1e903de05e440a548b89ba522a8edc4dd0b8e476c78754898d065222a45c4c1023e0eeaa44c4dd01ca111c13b823109ba52242618f0f215d522637185c7215d1cde39b81bea90f026c9325469902e09728e0c2752725222634e836f09ba0b04300870d0e160f7425d84c30d921b1c170847705e60ca40f78ef90a3251f4444813301ca0db25b1cb63290a47049068295052641a4a3451c18eca426c3e587d9207640f45a5888b238240fc542548581da1224a41d29d286d03e606e80f8a72309dc9c85219a432040a5b1d06916c5520606a8102a8fb137404885c5037e14fc1dd50698912101c834545781ca482a95cc0e5088d2d8e45692b907be0fc42018b62a32718049c64b638912043c5b1836f0c024e341ec8b21012a03b48c9943696c712245b1922d286d4e361b7840925294ae62449069a45a082a6cbc36f09be171c04886e10dba0ee42049456997f137c2dd836f081641a42f5910d1b2e477a3d0c76721361f043ec938d078d0c7665f92b9097e51f404a848901da0c7426592a6863b2cd48fb85f316020f742b4831d0f42326aa3ec10f091203b4a3e8138a573443495c8cbf87be0ff42018b3516024b7c04a8cbea5bf03b4087882502714ae6886810f290249ac96f92b923214b7e54584cb25bd5206886848928fb426c3ec84f323fe132ca3e547f897e0ee42079457898612fca2b81328fc7122408787e301360fc4076813921361f648ff947da8de2cfa3f1c3f1099613cc3ec909b0f7a1f8aa3dc49b09e549be34e82af0e151f8e1b5809b24dd0b5e2f787050fc60b5c99b51a7812a469aa3cc4dd28f12da626e83df07e2100c5b48b2906de51e6182936b02460ed2994d47708ea4ca2549c3f108062a4ca3a8a7ca65317bc994547786de102c820547586de1f8aa39c40b21cd51c650683b4a8df1a0c07291630dba130c94b546d8ada0d82a35ca8526022d32a34c2c1026e08345a554678ac6315aa32c6c12801518e2a785729cff0a0c73f54618d821c3c886545f85723b02a2ec5370859516e72d81811ce1516617c891aa8af0eec5dbc03b176d4c6e200820aa3d33a6c1638ebea37720648f48822a2e74c6c8dd849b22e54a6694c879ca3a71a348e945afa44a16bc37151e9a21e44c48f44ef982ce058c12f461f9df2187a95ac0ff256907e62b281f90c3d51566cb842ca33f1a0c8cf53af81ca1a0c9d78c34a8a7013c0bf54518a6e14d489947c58f8a1dac09c4a17a6d6089450b544f85464532a26c4771e05512e26081308f4f0a54171405180a21e9a9fdc51927ab19f4912514d899a453298bc6430e41454e34686b5220637241c19152a5bb011400e528789064b72924c4d3249147a698b91f8a3034a1c1da480f853a03d48c044f989f2203a87fd3fb027903ce87f80f2a23b100c062478b8d3a0ae49ea430f8d0a0c3c22340f3891250dc3ed90f90fb21e2c84d84cd021e0a6414880f298930a448f4472da23a50da332c0910255160606a930481e71adc88d8c4921ee0a3c09e828d0daa19942c080f300ce1cb40af544989a2207e335911a8ed314ac0b5406d80da0de2186c1fd059900fe186881f26c64dec01f413b8ed204ea945c3e1251543be24482a10d1a03b48778b9f287b1f64a1e9058a88f1224a1b518989a24622a22c1f7059d510e23484c4a883134488d543f8aca15a457d4c5d83fa026c62e4f3d88063cf2a1ec49b23d950ee26e8091026150e62df8091077150de26691eca86b13346e4c4891b9150ce2f89400a56b1a7495a5229889a48a2a18c60128011cb6396819aa85f02cc1ca542d8be61922a15c10f053248baa14c271284f07dc166542587c6429aa09c36b2825447e360911ea4eb49d489a54238be218045ac47778d3e1dda85cc1a921711d860fc856504e21d82a10c4d32235507e340867b0a3150762b286a8a123424435554198b2e0de2a0bc1fd059d50561f3906e9427206484d8a12a8270f9c1e3423f847e11ea869c2f321a5492e3da90f92495503e3a380c2a81b1e6416654018d3a0ae438653ff8d3a0ae496b53fd810a205a9fdd09d01814fe604a80c0a7eb13a49fa53f78b3e1b429fac36b01360f9c8888139089e4fbe3d98762a7db12442b181091a761aa29f5c69d05721c2a9f4c68f04ce)) (q (ReplayFast.packedGroup 6 0x24d28e4c3d325c1469e2478459067100fe249803ea2d7044c661c4d91985459e2ca81a0a13313bc089889c99db33b4825505788b6303a825c489041540363de910f07953c5624882730d553bfe77f8f1503123bb27e8ce491c9a064c72a47c58226053a378c6f1031e063475846f19d26064474444a58402179c32444a389ca132c94743cd8d3a1c321e5c3cb0792115c911413f87e2250c3ec94bf0f8904f609f813d08b2116c25184a5079a459c378444d8fb211326cac297230932fe0fe91b125f530f633590e096e7043c14c813c96d313749164971821e1aec8e4820a92d70a9c14c8ad8889b04fc09e844d28f5250e3de909b290d1f1650c820b092e1f1249ac4cd143124ce04d909b0f7a421c14a870b0ba64992224c3f1210e1f642244097826e055c19588ad012d24c67e8920c8e4b0acc392488988fe2da22f1c4890bc50e761ce92ae8a0f058c28347ad84da4782199c48d06651ce61368d94893b0fb424e470989064bda383c69d256516de242904a87430f843d640d789a630f204bc48b01da0cac09b8157021e035c04b947920da250c04a813921361f64a42409781ae0cac3f180970e0e0e842db83f1295916de84d87d9143248ac5bc43a18fc60cac04b870721361f643b2914501ae122c076813702ae103c1d084f307e224dc49982b30e4a17c410192d70d9219342db91348743122c1d08b788e0f043c076926b241a04e48068295013624dc4998a910d3a1c1c38584bf0d8e1b242fe8519292a28ea04bc0d7021e122c076832b026e055c3f1871329121f643ee909b228a04e404d9099126224d4a56810301aa4dac04b8b5681af122c076832b026e055c3f1888901ae250c65f87390eca426c8a287d9143213345bc896b0206035415986010e121c2c36492748e730dbc08780ed241a04e414a809512e1035e08780ed01ae04e4806809b16e5035e84d87d901ae2c245b284cd0e71035e84d87d909160fc406b8a19099a2c92806c10f24d604e404d93ff1521222608780ed065604dc0ab87e30e2632fc89287d9213649ac09c8095013622245b94cbf880e100c58f488985b2122c89287dd0fca45143a78889197e1804a0084c3294532fe1b7848b0c02040c1ee80d5140611d48b58f0e91131c4c16c888915492dce20c94ad0f4125c6300896fa4c61c2a4a1c71326511e8602f83ac8e7b193c1d286488e47121c06b43a1a9024daa06bc40301361e8204cd3c10741025e24580ed0fca1d3c3ee914509ba0dec081921901ae036404b80990e450cae09b81570fc60cac82b873d0fb241144a1894516f64c441538b7308921c5465f8b568e7b415c1bd87e32136469c39e94c320191cf684d9313246e2dcc20187dd0fca45143a79211246225bc4b88b8d16f6025c04c80ed2942040c06b87238e461cf40fd80830189469e82b813702ae0cac16084dd26a216ec38a86dd28fe02441b650578fc6415c8d387d91e7a4feca3c9489891640f410583f116c14036919900ca34f426c09b815706561f8ca4494c4a0af04dc0ab832b063b16ec38a831ca01b483c5b3432b8fc6469c5bc832b0fb24d62195c7e3234e0caca60900d2136415ca61d06d012a48c282bc7e32626426c91b90570e2e04dc0ab82c101da410c155826126460db28d3c7e3065653048069479234e1f6479e93fba07a2c7a8d3c7e3065653048069479213648dc2438717026e055c076920d241e410c14a826105ca07fc52d432b8fc6530c1b7840b06562de498991ed0fb2426c8d35237a41e2c9a195c7e3298651e482b813702ae0cac9fd51a7a34e48c2195c4eb084613742618c37081609dc07c80e50dd604cc043808d003a0cac2f292370d96197c11653fba232108c1b7840b0bd6137416b811d023e0ed41dc82f10b5609dc37593faa0af043ca62909b0fb23cf453d8b2520ae2c9aa62d26b241e2ab2a61c7e3201a53061f8912529731f6484d9233813648c608793a8a01b2d9c9558b64a017403480586072011416607a90588893026c1f894b90416126c24b8449027a48c491947c5889a1f12a5fc49b14311f1604d87c507911e8618f87a0a97b16fc1dd54bb87e2421aa5cc3f11432421c3ec54b78b7e103c1dc51d18bfe0f72607d1d10f291bbe84d910f0dda1bbc2528c0ea96b159c62b54b3a28e040a5b9d0450416101c5b954b185ea0bc41dd54af8d6a1b52a56c40716c10aa65c882a91555098e13182cc89431bbc22b84a0a95744c4a1b497f8eaa451484d87dd12fd52a63aa8108a94f0dbc63d4b79899a13245bc54a5880e1ae2392c7130e4925fe9ac849b23210aa624580ed05521a544bf50598d2a4162a51c4dd02060354099807d03f60312948d291107d528606c8102a90b50dca42543d84d2042290cc0ed0fca1d3c3ee91450fb2426c90c50878f7a426c04d813f027a116484351bb891650da874c48923752e7e5cf80ed09121a34874943ca7bb1b04a0093d70bfa4f72a4fc5530d41526e2b7949aa93b00d485c527588ca310493a549b8ada1462a0ec66b28395266133829d0599525e1b9807aa92b137404885c507720eec1838418a927171c0de45af8b5e19ec28c86810b5d2276212889ca92303b413990f4a8cf07f4a33541d84e25072a42d0450416101c5ba4ced99da1f62a35c3f11565510e20184071571186e2b1861aa58f16ec20783b2a53b) (q (ReplayFast.packedGroup 6 0x125c105903d1e7a0fc45a68b01141e2cd2493c7db0ecf43e4a2044978fba451424b80d5124d125e4178a8b0fba45143d787cb0fb2426c56682730ece447459f849709b22c042019351241648a23b3c767159944763ee9145124e035456687e50e9e1f2c139811301fa0adc0a9809503ee326c05d845b00fa4a1c09984df16a5249e566827302011f06051914e892f03943ee87cb0fb2426c56690c50f0a198c29d8a151e2a2a2c3448457092e1d9e89689ca892f136424984230fb643e43ec87bd1252249c277811301fa0adc3bb91f102a62cd404a83f1078e125c1b484c523be446c5a946ef81e21eb2150c2a10ddd0f2e3b588410ece1f0404d85d90795439e15086ef2355371e249805e975709cc86f4aa98e2a4ce2553c3ed01792a968a7847a953b53248ff4a9789be4f4a547c07d017d2a161338d9494f3120c221c66b0d1a110a534cc8d0d9e327a500c6c32449265e26f868301ca111c8b1946f0dba0ebc9e0496f8cd645f2463d1b70201231699b896e8d3707dc06146978ba61bb216bcfd1143102ae05582d7154a532c5348a9d04e6124434b869b2a022a9c360868908ca137c46288c7230e2a5c82287dd0f961aac33186e3209a2802416cdc722590b5e5548bab05ae2a72350c0e101ba4a0a16bcaa515520b5ca658ced14d10b5e41683df022602aca808aa709be0b5c1fe8a8485af11d423590e705ae154c36186a08157540455394cb14d22a745528a79152602ac554871f19da0ff44168d97150902aea808aa7299629a453c8a93153a2a94a84899709be231446386c101560af4825870d0fb21f6c2e986010f7a1ed454793d70dc62da42cd8a8509964cec1b5942e94f3532c5348aa504e6542c3f2879f0e9e0b3414a8a79223a491404a80c3015754244cb8a9d2a022a9c46288c707be0ff40555245952e532c5348aa504e62a74a8489970226054c07484f4a23b532c5348aa504e6437c5544a79aa161f943a78a9d2a12265c0899501154e49148f9807d223a29e2a85ca9d2a022a9c8228f3d152e47cc53c40ab905a02ac5425509954a532c82e8a68aa0f1b9c38f550581ca430aa81c7cb250d16462c88378a81b4514a065501a99629a41488a9d29ff133424591ed29fb1f943cf94fb84de5112a7cc0ed04de417aa7bc10f05324532a79c74d0f3932061ef8c80a99753cca658aa8a9eb043c8a654f385662a74a658aa905262a9c2e6899701da122ca1b87dd228a326c55254cb8b9a2eae4cb80ed1d662a922e6c2b102aa23144638bab154e137c92e9361006617325d5c8c7118a0ac40aa888d1756453c7db8a009757231c46282b129962a5c0aa87c5153a01ac052812b105a03545d58aa4a997055426c8135a99604d2995c4dd265549ee26d85c724f553c626d9340a9df1374a2583baa8c714cca3154ed82ce058c12a54eb8fc60182a74c52d0b912bfe27584dd15fd539e15e80af0e1a12fc26183dd08ee054aa72d28303b64d228ecd1d923d91e962b287a4a9c7099c88046f98df207ca09dc2990275538601094df8b06019404194dda17e066aa6dc8ab20ba212a85bd0b7010553666ee8f34a40701b4262407380e6044c05851afa40646ba96ac16302ca07b2844c4ed0dea4b52841d07d079e0de2823c56504ea42227fcc54d210615e27f9cff3208e3fbc3038ff09fe73fcc7fc86131ff9535e7e58f1b03063d2282fc48520be4832a6ac0d524b9534e01492f9a5460bfa1cbc6c1072d16d62da92f892870fcc4a154d1805a4f82a67c7bd221e20a422b86e8a99b122c8af54aba95620ca175c1ff05d530be1588c2ea43303841589218a66b0ad40aa8113266a04bca65d3612533038490c51cb856205541715071a0e24e1a339c48923950b2e94c82ca89f313e4339539b899a122c94c939aa99340343ec54c78912462c630530d856e4c32a62c0f104da0412a61c68d04e6039a4b8d21312e14b8664886fd1945496e970870c8157044c36084df05ae0dbc2348429084e0f541eb92a1015602942e0801d011a0ee28aac3e3270e128c3ec5139a2aa111c89c83af0926496a2d3c425084e12e425d85a6a79f160c9e747318ca603243984c2188ce092402a4c1f9842307c23d4e799cf63adc13d828b1cf1479629891e49cf709ec1418e7aa983154402a54bf86b6479a02ac05502fe014c23d50ada15a05aa692c1cf03a234929cbc353272d34961238d2504f1521e0d586769a4b51eca43854d1a4a18e40f683c105a61e0ca5154ad816a3782a51ce9b1c3a02cc6f454a1801a001402c5487848e09e41689486a92b14940b5876d291343642c1815aa90f091c2a682b3290e4e3c1ac84ff0aed521e123854d05aa0acc326938f09fe15caa42c60b27e151fe30493f0a8f7092ca03547986b6017a9bad3750ee150e6002819d02e14fee07e83cd0986054a9b6c2bd0c0202bc9b6539b84ca3652984c26526114e5e2988576a6a3123c084532b81224d82994c2b126554c4615a8292a61b03f405792f78226054a959c0e1011604ca09dc10f02754abe76393971d5149fe1ba83dca06b183c30a903499d70f946755275a4fe3492932c5d92019498e2e9933aa46f0dac1f1859f261a2862918d03b1fa34e6c06046f18de23f42916d22d1f5618347d2522d8c22183c812522b89ba0dbc2059438a4471b043878d7ea433048c2e651e187e2) (ReplayFast.packedGroup 6 0x25744a6896512820fa48ff872f8cd6249a36ac6d5120e25744a687eb12c91b5610682f105ea1cbc4a8890b12da0fbc7a186b7052213343ed90f901ae1b54490859b09aa10641d9472f88564c9c178827309b2210c35b829101ca111c331888f0e5e3f6a447d0e11845210e13989550b022432397c72f05e24064289850122c208641118e431f8a3ca401380c926ea05aa397c2f12032149c295903304463ca21e5c6b709ca0dac1e545d78cd63752088c0d9041a04444858905091210cc42b85d71222318441f9131225e23e4251888e8baf242c5f7890d05221adc17890e10cc619ac1f0890088671224a154111822210cc106837b07d2002c009841300ba0eb22e6c2f107c222fa2b0c0fd25ed10ce106811107d2036400c80130ac224842098f3d19da1f6c24b90f9086624945f7870f10b202c404d8e3688671adc14884cd08651586106811107d2121c251820b0fba22ac3d791b288671b4c33182f1124219ac48b83e181ca10ca088c1111236128c44d4111841a0dec1f0841312a2002c2848501002615dc02e85691b8503be620893c81d7254443b890b07e20a6422640d991de083447185d711ea173434686bb09120fc442182f105da002c179801300b209d482587d90fba443c3e587af228a1ba435586af2366326c08085dd0bb615742b088d508a603bc07583ad06c6103c24988d911be455433380d902221cba2ebc8ef11c6122410683f11cf613bc17985d709e61f743e587af2366235413a92a70d7203a422d88b527261a7447591d5177a23c494388de9cf723bc10688531b2b026c96f4d7989263102679c66b11bd175e2668bef11e1175615d93fa8b9b083447583f311de23d435d85d9243620fc898904b11c5128e26e82f105ea0244a5e4421855a173220fc47f20ed027e75b8e7b1d4102762cf909b099a1adc1f784e5021e04e404e809f09464f3491b841f084233cc2ea85d700464b62518c7d9225d24ee1418ea892730acc9914937a5224542497c3f107d524ae269891381da4fd246ec6bb0d6e25d245dc29b0d761764376489385e20bd426e83b290b709cc3469286841b083446e885b1276224c49c892f099a22ea449c20d11ba24bc42d893b112624ac26488bba98e24da449c20d11ba216c49d829b125e122c49b82730d1a531c87486ab0996198c449891301ca476a42dc85b17de083446e893704e624bc24582f112721334a1b87db0fca43e43cf8d95223622ec331866b0f1624ac25792b890b724dc42d820d20ba23724b7c29d14610a4e33584cd0912454a11bc48912dd0836106885b02aa45ac11b420da5a6083449c88bb0546043c8a6892e846f083449c8937125619ac28985010d0e4b4c45d801b042603c4136800b0a12004c0bf80591b3235e411b905f1b760ac442d420d925e4b4c45d8937052624ec98087ed10b61324495820d22d50a4e96988bb26220a4c360871110b60a548b1810f0e4e24aa969c92f04ee24dc156820d10b603b4759893b055e0b8c0ff8892a54b13bc07e9022841b08340aa885aa4fb12ec25a847aa37b121c8de4c278962309a79bc0ed1e6d1afe2dc86bea3571f543c0515d8d3a1c7a884c1a30ce9423626e8130953b02cc7174a5d86d2174c9ca4a598372188c5ec4a5581663462527cd411a8a0a0c6a44a478bb2533a51ec3ef0bb22a72508c32f1421283e07a826521e92816a068108894307f414f84a123552806057927c9313158c202915d1042208c8468d35141d1eb60c18f868deb19ec50043d9949e122c3d68a0507b200541378a590dea04dc07e8113144a4cec4c48152944b07dc86f4989812a07dc9868a3d07e2288410546f594b226241ec905d00290f663d68a05055a26245238a5d055e0f641e685d3027e4b4a1ecca4714ba1eb450282ad131244241ec8a25254a1c4c52a810f01da12fc37a903d0fb2426c09c92b7012a28f48369394a54b1eb4502869d24de174c979813f147944263d68a05055a26243f18a5887b30cbc3d68a05148e2974157869d055a262408780ed09161ccc52a931b0fb2426c09c8095256e28f49cc860125e60dbc02f83d90ace15ec6a84a478f5a2814156898901da3acc52c4a31821e1c9a3d6ca59149e03c49c08a252212291c39c8493146240ec3ee84d90f59442652787cd84da4a92150c2a12211128688787bd0bb20fcc25043cb8f9a328209ec5d90796026c09e546f8522460a3b3c66b250e1d9c40d526985621f1224fc3cb241d1276335917888bb127422e849f256d49662478102a49b0aec8b84f3f81360fb418f80ed24b24d4279bc48f24993c4e29d92689e0b0d6420d47239cd60644722444d81361c8ca5d844c9de73bcc7c28f3f03023c4a779cf371e0a061c7794f378306063479b47079b0e35bc0c08d5e8bd30abc8b885e90e0d5106157825c9e833d040c78f30a87b03542db542f9c8a063c7354ef1831e3bc29ebc48b27a703c4a1e414d856a1c9489584c302994cee52e82bb131148868a39308a09f0e9c8274367898a1b041b3455988f6092c2ac40cf806e033c91053398fa6178299bc6470e41491601593e0a13f009c84f520b808e01628f8c42f1da146de01b8317218a10b28d3c031253d45f6774911d9dc21a9475a4b35865e016a398c42f004e1cc2131c1f704c5125e0fb84972922272a507d1a726a1125e24882c1168e)))) (q (q (ReplayFast.packedGroup 6 0x3be03982f1055a13bc06c93ad0a0214242b98013001601646b1841909be4d8484c817f0a1e180c0aa82f501de052417392530dae0eca077c07301d7055493440d980e605549c4407383f203640778073026e0a642f1407381de07e412b80eb00e603642898501129a219c0fe80fd0b9a09cc24990df127a25645f782bb12aa1c8434392f722e219ac0e98fb281df07e412b80eb01b20834077894d01362dcc84d8795021e0a6462e806107e607f414890ff293201f408840ef83f2230c0fc8257129a036403980eb03f20a5c133868f041a128418687990f96219c4ac8bef12aa1604943847d01dd07e612b80eb01b208340fc84108d6707f413382cc88230fc4244820b0fb2426c896848904161f943cf8ced04e61acc1f4800b0036006400984108d670a44266939b197e5402208cccf11a22fbc46641f981d6122406c820d07e2082c3ec909b19da09cc896841104ae07e4437896917de25920fcc41101d6122410683ef04161f7c40481f9110221fc36094010ba61e920fcc0fd01d6122406c820d07de082c3f2874f0f3e104412b82b725ee025435981f917de1c848b881fd03a6077c16682cf04fa3d6a0fcc97503fa030403e81f911611ace075848901b208341f7820b0fca1e7c3ec87bd0822095c27284170d661c7c4948cff201e07f41b584cb059e0a0413f87928d6703f497b809517de1c84492926322e1104607580d904ae01cc26682910d6e0bc487086630cd610cc4a08273197d095e369820d01b201cc075841104ae1acc07e811309de12241f8820b19da1f6c87c86d505764bdc04a8489103f082c3c4c7e50e9e1a6a36ac42512ea30dc266881f09b22522359c0fd09120bc417a84df24464b1c359849707e20dac89787d90fba1ef48a282b725ee02541e384591b191b4e06c80eb20ba095c06c80eb041a01cc208848907e2082c67687db110243e436a885909961b4a36ac4a329b51b4e930887f103e35e443146b389120a6c3468ced298e457c1f184c9124a47cc48b425781d603641398257144a256212bc07308221734249893d01b203ac13986b30532219c911895509a2095c40f845b106634d464d46b380e610442e68493127a036407582730bc6488c4aa829109a20b248d1881e8bc701cc2e68493127a0364a7c88668b9b03640758273041a00640098a2512b213b434e92a52046219c0ab80b10532026c70a82451c311046075807301b2083420888c304e6173212bc257103d173624884e505e20bd42c0895509be4b1c48d836b092216044aa84df01e20a5c347806110ce2fbc84c89590d6631848c1883910761e248f98239127a0a1435845818d1e0bc454287990f964fa49438663086624f2208c0eb01b20834005801b0032004c244841107e2082c67687d90fb6234484d90f9225a333c5f788cd0d6e0a44266881f0da6198c2e6443389264de2208c3e90f3a44c41f8904a87d30a5c131425784ae4a1a0fcc2f105ea4d0425784db0f1625d2088c2f105ea233445c94f1110903ae4a8820d07e203644a8820d00e635e44a290450fb2426c8968877221e1ef4264847f01d625cc35d829b25e222ec885845712ba232c07e82b725ee02541e388ab06d6128c49040eb81b225440398d79128a41143ec909b225a21dc3f2879f17de25b414894fa80e7036410681110daa07e403989511216121c98d87d92136443c89688bb10ee2fbc4b9407381b2044436a80eb07d204449938c23111e1b545f7807307d7219c030891a87d308340fc848907de082c10681f90fb2426c8878c6109ae09cc8968581113a215a0fcc90712ba253424683e919da082c4b487d9213644b45f7886e81d704441f5939f0822036436a80eb264e0bc40fc89071282247c17c8569202907e608883eb273e104406c86d501d6178c993820d10861b040fc85d311f224142198bef10ad23e61788563202a2444493938505f21f743e5940111f222fa493c00b0036006400991bf23fe50043ee88b90f9623e63478267191d07e69cf84110bc64c9c10682f10016006c00c801311f2158c80a8911124e07e48df4927a70a49c49454911a8b224f247cd39f120a24040fcd1ff0fbe20240fc4843a73e104410682f10a1e1424301871f2056405c2ec8bc687d7036408886d501d64c9c106850f0a120fac48089410ac623e4301871f1086252247cc20d01b21b5408880eb0bc60fac5f7893d2856218a1f5c6d501b20444075820d07d6241448383ef11f210cc42b48f9a3fe1f648878c61113b2fbc48843eb81b2044436a80eb0bc6083403984c907d213cc3ec910f18c20fac993841917de1c7c975896887d7036408886d501d6083403985e309b60bc417a84190766166ca15946710dd01ce36a84db02224c9c611888f17de13b43608867113a0fac106801300e6106404d8e34911f143c284894d041a2564301871f1087176481840eb841a25444ae894507de47fc3ec910f117625cc5f780ea8fd710648c046d582224c9c06c820d0e421b543f58843121625b42b382911ff5210e289850101b2044439086d50d0e4c9c4218c2312aa30e449e48438a26140410680d902221c8436a87eb0d0e4c9c17883ef108624344a3856323fe406481987dd085e09cc9824843841a036408887210daa1fac1f785e3264e0a4426684f30fb643e488d866b1202158c7fd47eb920e) (q (ReplayFast.packedGroup 6 0x31f4316841487630cbc02f415f865e0f4420c40c98762320c0af80c90cc631b425d84ab0d7a1b8a1d8c3b118f203241ec86cf18d50ec6636815f0762320a0afcc6d12d6057c63340c9819231b46778c7f0192108c64186d9235d057e16d8c0c819331e463f8c6d12d6319c1128bf9004a05643b687710e521d440fa8c6719060b7400a8c7f044a08646318bf9019231ac21192ad01b609ec16687990f3a1f2c8989045149a42449f4868b02bd343625e84ab026531b662f8c6d031e31d2636cc6d030230fa636cc6b12d6319c5d09407048631b41628277002925ae4b5818d18bd30ee015804909c125ae4b58c3b181925ae6358183187e072463682c3097a12ec23681cb02a62fac23484b9039a0f7463e846b204225ac4d189af0322176463a8c830c8626a24b5c09b12d533be31e8c82996b1b3c1ec4c8f97a231760918c0c98770b846414c3980561094214806b25b9105620a909518e528c65188acc986f0e346774c21870e33d257dc403080e2bea2d4c4230b51301e122824724f92f1e55b8abb0fc6267a57cc3ff080e2be25dfcbbf1c02405c1c3901a977f2efc81483851c0d2efe1c1838d1c0528c624b8b5092eb1f2c8a291ee92e3003400b801900d6431a4a4c69921c924f604a92f68edf1dbc0b546338c664cfa497c479184124a614c8970924f123c82148b989a222e2488c49129891cc62938730920f14942be4905a3e6478a20fc4cb083d227600c889c9203149c84f48f9805e49e246ec2b92569147e0da851e80f301e4a0c45af89b616ba246c48d231921e696a887891a303c465a417da9da05f2466c4df177d0cce2008332918713949e648bf8916452245dc3e7222122e624191028bf717ec93748b1891645ca450c425186d227600b90a491270394834489181ca4712447ce9b1d6a061c738484587fa48c2421c17904b920f626e84d9085920a601b83bd075e4d9c94f47ad9a8620a43d68e449053061c38347ad831a398a379c6f30f5a419c0c98d748f5b35bc379c6f320ca06246d246f3830e418a36ac6f30daa3bfc0c3818b1e0d1bce3798f41031a064479c46f39dda3bac0c98ef48dab06040c287ac8c4f189c36a860b0c1e3b7236ace950c0e3a4a369cee71db6182477245e393ae279433589e28b0326b44d2866b1355128627f9206893f1804a734487857a180405788c529ce1bcc92d444388862552226d0252052181c81540eb81d6240209ec3f302790a161f184cb0896115c2799271105108360c981911ab90536243928b0f7a28c20a4c4cb06d620f4a6786e90fb2112c27940d98fca1d3c05e40898996022204ec42f1c7901ce03980d9013a05244ae814d10ee25449888973207a1f648879151055a232a0a6c0d912a203640a4895d041a0fbc0a6849f12e5053604e88ad00e5052606c820d00e602740a48951029a22b44b9414d8916137c17882f5054e483c84d87d9225e248460392c707be1134485414981b221dc0398149013b0364039820d12da2544266809d050a21dc1568155119605341f8893712e50a1604e80d912a225b4039810f099a44548a689730546128204ec0d912a225b4422820d05e20bb4287850112ba160449085c9013a0a122e6c41d08fe455204ec59f099a1adc9ac80ed0fb21f6c04e8c3a850b03644ae896d0d6e254410684cd0b0224841b58ef712e6167c280850f0b92144c03984e5003621dc15682b51416084c233848b188244bc4a287db21f21ac4650827f050a3eea2c0c20d01b225444ae896d00e6160443b932b115516061f784cd29722862250c7331195110e335893c88231aec15292f0829b1c4c0a6429381da417a06cc0d91b2a083212bc3ef08323b6a0fcc5690aca241a077c9410cd62592075c66b121903660fc80d900e6083407780eb1096002c00d801900260814251885907ce134c43382570d72333a12bc27711cd03be0fc80d900e60834440825701de1c54248800b00360064009886707e2082c3ec910f23fa454414a8ccf04ee0b92077c1f9041a21fc43388810d1a124417884cd07e213cc3ee87cb0f5e09d48d9928701de1aaa12bc20300e507e606c8073041a07e4101815526ca0554156811309de109461b88dd098e136426e849105620b8c13082570d1a0a4c4668955124a0a949e142938526230c49e82a508850a4e20882a5117e0a4c45c44118d1a110c97883e3122d095e4ba88d112b224a44a4868f04da0f8c335943483f301cc0a4c7150223055461740d980e6083406c886710de0fbc82582750aca1224005801b0032004c3ee87cb25961abc667845b0d1a2204445887f099a157a077c66310ae10cc43140eb915a21fa06cc5010a1215cc03980d917de03ac15a8a0b0036144c156821305820bc4005801300b2358c20c8893212a03bc8048fc104f63fba077c8a1287d03ae28785010b924cac2e540d981b2006c2898073055a084c0aa811309de14242808013275a15cc0bf80eb01de137c92e924726c2088408882dd0016004c02c8bd8822314042848573041a0bc400580130dba1e0c02c8d63083224bc68640ef80e60ab400d85130426055408984ef0a1e10942808717186e13742e480ef0f8a0ba40ff81c511223d72077c2b100e503ae03985090a0215cc06c851302aa03ac38b8c410d0e45f2075c073055a13bc06c93ad02aa03bc171814901d5) (ReplayFast.packedGroup 6 0x4cf49388a18a12b0f5c03944458616111280dc59f203507a60b1816503d1403680682cca0ef139494750718962130c9db50698bce0bd495f8072a0cf07147b35065974e41122bac5310ae9418e0148c6a8e631cc43fa505f8b8a4ee25e6c69d05762f327f7c2bd02a24d240398eea82a30af424f80af08f20542385c70b1fde1c3241bc8370b6244d2821c2bd03dd408e87d9436a04318040399120a0370fec30e501584ca475c984500da9e602ea804d401249a3fbe36087209f8320aca574eb78aca326c22d90d698cf15fc6334cad86ea1662638c69904b1230e1f388c2967f4e5420b4b3da28a4f4a59cc2050b7231c2395c2b10e552cde34e92f296570a8c6564ac389123f4227cc29b052213e2540c68d23810b9610282e490bb0b7c75b408f811e2172514c3dd00e5270664d845b2381245e1f7900c922b16cc0cf81ba874f0e9c0df47c19f2a0b7c7454693922a245c59b87c1167e1aec59c8ac30d2627040898b2b05222cf451484df25662cec54080f91af12cee245910b04ca03c4968883a96732ce44e081550f822cfc59c89c1055a2a041528695166e2ceca668b3c96772ce44e08113122e245492e921911452ce67e087c196762ce459e8b370f8227043498ac3288e1f6484d926b15020abc13b8a290fc6339a59cc7c113821a4c4568ac28f831f045618917122a3fbc59c8b2b0522447c59e4fef96761f045618fef1502245c48a8b2b05222cf451484df27b93fbe1398b3709120a5c7e8d10d22260c323e0c1550f823edc51447c1922e245415a811302aa053c3e08a0a9f8b080c6384fc1967e4aec59d4b2b9f822cfc34989c10226121c5958b3707e23f1459e91d516762ce4139904b03fa46c27e2cb3b0d2627040898fc1167e121c5958b3723c21f943cf827328893f067e08b2b166e0fc46768b3a9f831aec34989c11f824c345404fc1a9c62cea349d05d167513e635a94c3099a122c87e943722be1f643ed86910d26443c87c86ed295e14842bf84f89b8b442c1328dc49adf06146b74fbb837e06dca2892889ed3122c8ec4f4388c611942ad4f418bce07aa79ccd691b5a06346c84f0785e60bd41ea80729dff4d1c4ca82a513cd179e2f980730bcd3bde27293de9deb14cc29c937c8423084412f4eeda8b63a6a775d28302353b9e24484f29dbb11b423582589c9b13ec87547239c9a1c8c7314e4d9c9a3ac40c18e549c9b06140c58e4c9d5334f40c28d3e9443101c510903c9d43101c7e8903c98ff50ec26184b12685027e04f8e7918fe09f473a4701897e1c041ee4e9f899a035c1fd92929cf71f6481d40d981b247fa721d3ab207538d68a288d101aa244270cc52319f61d7c2d24e1585320a5c4cc4e078c12184474a4e0184e609945014dd588d647226e1c3d302a536563448457226d35e607e82b7250935d6089914f24aa233219ac48f0f5e451491f83349abb181c9f84cfb8a46008c17f4cef9a8602dc6944245848a11ea65ac5330ae5323e039935d0c05320e36386c922424d7a63fce791d3d31d67f48c751f7131f60b1816503d531e68a2891098eb0a2c7b34c7387f641c4650477782c214fc3a987770a3131c6389933098db043ca274c37a8a21924298852f226530866108c3719f531ae29290ad0b45319e292937702b1318e32083ac98bf109c211868698bb0d348e34c3189923722601cc031a1e10bc67a457b86b215ea0d0c58d035614e40b8800503412f16618818f19a92e6e5cd818f178930fe3678d0898430e146104c2b8a5205aa606c14702ad2fe62c293c90c1e15143c087d50bbd25ae4b58cd897d71b3c5da4ba1850632125abc26f14c125ae1418cb68e634364a014415805e0162064c0c918ba2d5a064cbf90e62319c5ab8ba1019230ac01a841518be0164024896a8e632d5c0648c2b097612ac10a822318c631fc28f86e318d62d5c0648c2b0a3e31e436783d908461cc4638809121b52f469f0941b03d92d5e0648c2b174200bc5e8841518be4f840598bea92d7061c61f472980fa343220acba1082a0324615872902c230e46864729a9a210560648c2b097612ac394822718fe105433a853918d61b8c65a8c78882b03246158729044e31fc4b5802f02c212f425d84b9084a108c21484ab035e06c403d8c6b0dc631e400e86cf0092105461f8c7917a2319c0648c2b097211ac23684ab18e20eec1c6821b04b6318c11a8a888e53032461584bd09561ca45fc8beb12d6319c0648c2b097a12e4211846908da19d433b90af0a7a31d46388c7f085e1a940c58c3f039a0f740e48b5702a6026c4ed496b819230ac1118c7f04422fe44b58675215e14e410a8c7118f231ac63186cf0e6125ae0648c2b044212f42558729835e04ca20ad0db0ea60d341dc40c9981a032420a8c7518da1ca44b58c6705b612f423681c902a6055a636c41518ea063c62f40c9974203240b4804518da27d40db4c6d882a31d40e58729830a30fa35ec03128b9105635e841517f11af65d084231ed231c4295802900be0cbc1ac816b18e61dcc18d82ff070a323a20acba1082a31cc345c35900bd10560648169082a317c0db868b016e2faa345d245174110560648ba108463da463880290a5605ac3ba87350ee60c6c06a84bd095610549228132882b0f7c63884b908d212ac5f583d7016a2f440d98c7907660e0c17f947f065e))) (q (ReplayFast.packedGroup 6 0x92c23d47a98c8a3c122acc1ab1b6e40047ca87a90ab23fd45fc8ffb145b06245164bf98c2e00ac76f86771fda06a429183831ece160c2d187f521b24f3c57dd3e11c5d15660158ce119c642e47b38afb1ff606240c98f491f96012402ed20b00ba0d141ab855895f7160c1ac84e10836104c99980490c0a18ac1df8e2f1e92400c9e791ab0bc128b67a487f3809210523d4cf951b6e06ac6708ce31e3606340c781811f963fec7a48049280e51ec12494bf1a25138601584e08d2302dc717467587fa2bea328d2791e910e7e07c801c835737f48b981ab1fda0e7c29b8db7069a3fd432886752255194678d81ab1fda36dc76f8ffb00620614a0d8f48873f06ac7f691731bfa40046db834d1dbe442c7fa8ffb0c26146c1cf90db225614fc8848f6701ca18ce03285831c7e168c00f90c8873f3fec8008ff50c2637f478d81851e920e7c0df865114590e7e05a918c835745cc6db832f073e18cc6fe8f9519f640048d183591ff614741ef802305de04440d58f6702ba019485b84cb016638bc3d490030c1e16142a293c917f21df43f990b5214615ac18086910326199c6e441ab8a7200bc0b8c1ab02e1468e7ca8dfd01723fd267dc32f2216148c67d831b017242dc05987fb1fea019471791a31ecd18ce1cf8db70c66400441cc5390ceb06c433a46339b6e45cc1978dfd221620e47fa83591ff633ec18d87fb0a4642dc6ae8063200618cc717483999f60c6c3fd8523216e51fc03280630f87400c41c8f66873f36dc6fe91731e360e7c7ca80b91fea0d648bd47a98c4a4cfa1cfcdfd22e636dc3d4900120ce3c6c295832f216e0e147fa863f068a0d6420b8ffb0f863d9c8d8839f1f8306147e0439fa00614ac6fe8023073e38ba8d8c1cd235f06147a447c3834e071c3e1935aa16f008c85b47a980460cbc8858cfb06361ea43fd8743010601940318f671c5e468c7fa80b9038a3e528d1c35903be3fec6ae9002a31b072c717517d816648e4717517b831e3fea8b6cf1b0a56008c0b551498a964412895c0b91f2942de85b82fea0cf019403190671c5d442e1c3838d1fea44061a68fec9f83072c7a4483983be38ba1e5c02b02650b660fb81fb15c5044616c883922023f0415b8fe902224c3407e811302a602a41e5912b04020a6c52843cb958a2b441f38ff50826442c7ca8db706b201647fd802f0795442e10080149f83440416c883922163f04895c1f71f29442e75f815515d2299c8a8883b228a31bc5724fc18402080c7e08014a20320e49ff82d9107244ac23c8a0b1f82299c572826d19bd41667f6910b1bf90ba60ff82e89073452416c905922e220e45718b8305363fa415b8b830d762b8c055916d220120e682c917110724c347e04839a61a2b145338ae922a220e441d90f90f963284573899715b612149658ae4a2e3044c243516d84ce2dfa8a4c4171fea45245a083e716b1452620b8ff507fe45f282cc1551d7d0b6616c91489f8309bc66fc2791f952ce65a38061170d173e5418061153d0f2e0c78f1a85b30f2c16c810f1d7e3f045c382a70d7641642e742d98796279c4f182751f960b641528b2b84ee26521e5c3cb16721ccc66f8b2b153d337e030917a967345cc43288670566320c2b78b3913050f2e8a483cb1d7e337c7e08b8721520a9c2e74fc1a9d64aec5a34cdf93c2270c4f183ff1fea15947fd8b6f1b6d173e7f482ab153d0f2e45683cb22923f044f089c322e2173c41887cb07fe3fd420b89e3092224e40ff92f30c0209847ca868922da400a1e5d14907963f022e7c5cf224240021e5c3cb166f2d140308b8487970b041e58b4100022dfa1e5ccdf021e463403084d319420f2c415909b24d62d6c59b8a9ea31b2d0c8be8b3722f745ec541517d882e2cb41f98ff4a2f70a8c13682d8a2e7017c6db515389a652ba841d083054e0a64577508393520a6c4f64fc1a292454c2e7859b1d7e07fc7ca8fc122e6420c6fe5173817202cc7fa8e2f1b6e106c99f83592006183c7fd50838b9e33846718085024e047c86a93a70a5a13147fd860f0c32400c8418ff49f832e0c5a089e11702134c9088fc0a2e3279465089c2a2bf043c9f75153a002457c8b89153168e200c5a1517193c245ae2cf89c2a2bf27945c480ed1d662e128a9c59f00c22dfa890d12107b145260ab8ebea17f42fc9e451219496167c51545958b2a1b2a421c48f0f5e451489046e58d3e210a16cc6e505b121769df82e68dcb217416a86e485b33aac7e582d91f8d44de4c4845b27d9217642e8fe8a25f0b7416d8ebea243480492c4dc389de370a88dc6d92822507a889c09b284544461f983c8922f1b04a1845d98bb2245a885c38d2001424634782672121423e164908f1e2905261f181488bc315242f050838972420a62dcf0718b5357628d8d5c92e300144b8510385ba4c5a834c69d288141463069050925f11b44974c9d83b63272827c2f320d133ee1c68cfa98bf14bc62f489d801a227240ac037209d07a60f48814891b10142465083895a420a2f4c7130bd13cde0b294e49a530fb479b4a559a5229546a150ff816634da87ec2bd1905127e34e849e9c633e6c0598e30a1f72c949b58b4ea0d314042899068a1d7099455550e585e60bd45144c83990645ea86bc305076d3eee03e8fbaa15b0ae4a0094ed2041371614f8dc4a14b09bc084509f87c6) (q (ReplayFast.packedGroup 6 0xdda3b3c49104e651243b3883308b645da7dcc26914c13c161f990c09dd709d41348a6a9c5703b48ad9211089652a26f7cdef281629ba710caf5054e26b26f7c2a71bdd37e69a48eea9bdf0a944c64ddba3720422122c247048904ee076813a9b93198c78a4d7189a61a4a68bc0b70172345a238c4d108e1358e197857697f309245fc4c3788ca30da67dc3e707fa2b42671c4df022a131266ecce319ba33ea6b0c4dd28e1357608982be9a270bcc17a909499c7338c6ed4cfb9c4202d47c74ce39bde02dc6fc4cdd817202cc7154c8f89be2a96552812a95f7044c45148378b8620da57cc3ff168d2a96099811302ad295e8d5905094531b049a24963865e106a40ec047103923e6a3c8839a416153a177c2ef1b11204625788108f5312bc91e475f89624a32173c2af05cd081e28982f52042081a348c02b24f1194e2028af88c73019485b46339ac64bda316cd711b6206146b045ab89de2a922d1d14f141115d68a7815280db049c036815c8ab3197c1094547902e096a270c89121b50f0e3948bda873f1034039949a862f3374668842f17f90c0e0bb839e80bb0124015805c85df35840c08d70840f0bcc5144171865e0c5a0aec127023e1312049c17101260f0c0ae41ab8a9632d20aec1ab02e2024c78d81cd1e9206146348ffa82b700ac9054093835605c4049837b2002056c7fd851b02ba37f41038db7039a3d240c58fcb05de3fd41db86130a7e442411086331ecd0bbe0d581711b6e024c800815b1ff605746fe837b03a6071c7178f6700c6500c3bf87412166008c880805e840f056c7fd81ab02e246c478d415d8a360dec0e38f6702ba160c8d88f1b035e2e6485790051fda0bbc0e68f490a8e0c0a0adc1ab02e2024c316854b040e3d240ad855909c244122acc09302e206ac1038f4902b637f4800837b1e361564a708f668ab305c40e381aa89c336dc0888353076d056e2a5862d20022e7478d81c71ece160c6db81d31c5e056c3be84e100521562270cfed06a615d2103c1ab039a05c20d5c1710356081c1e1c8391b6d081e78d82071ff6168c7b391af1b6e400c2c2817101260dec45783c2840f3c6c27081ab200605c4049837b0c72168c7b385850b56535c6db8207078737f483383c2840f081c92282d103e516ae0d5852d02e218e4801809306f6072c8ac8e2f065e204c3be877f216a1d042a48dfd075e3fb4014852b05fd168e0b881ab1e36024c1bd81c51c5e1e0c6fe90670042020c39f85591fda0e9405a8ff48ab342ac3b444e18356400c0b8809306f606cc0d38dfd1ece419c2c283c3a9ba1522181c18b1f96088410a84e11c7d06ae801900102e2024c1bd83c31ff635743fa87f721b242d40d58db7005e15647a483031ece204c57d4303a21214f429f90051fda062c1818fcb044238fa2acc1c11ece204c8c641aba006024c1bd8d5d0fea43640b88f1b03563d9c4098fc11c5d152601090b283573c6c0d591ae8787400c0b8809306f60f0c5ce85331bfa36dc8848f6700ca4f243bf87410106008c0ba8fec89c33ee4181865314ad0f0e800900302e2024c1bd8f1b1b6e13846fe80210786537c7b343c3812605c48019001078636da270cf1b0a4a15fc1bd83c31ece138471788130f021cd4a3f85a31fea18145b744e18a4a011499984e1065e0d4c7fa8fed28fe00a43af82fe87873c6c292857f06f607140e08e2f1e9215241458ff50c1251fc1e193390fe90a2e3228b6e835707040b8cf9502e23fd414585ab03550a2e78d8f9522f63c6c04981ab05163e542ac86508cef0cbc9f145598c46152c296858702c6258c0f28558851705c47fa8f9503560a2c2d5c51f0f510a2e7ca8f1b22f63c6c0b88ff51f2a1a447ca865102e23c1c80181ab1b6e024c1bd8ce119c6075c7b3828b1bfa0084516428ba80e15440b1852d005601ac9998817068e0d6c2b9847b0b561a64a4d4171835623e46db8093075637f41d28fed1f2a0dec0b8900302223fec28e828b1ece019485b832f0ced0a2e0b890030356024c1d58dfd05163e520b8c1ab11f214e46db802f01260eac6fe83a51fda008c1bd8a2d02e23d9a516c065217e020a47cc1ab01260eac78d8dfd074a3fb40118f9506f645b43b987410166020c71780651ece075c32847c3805e4f82145c1df153906ae6db828b03561f0a33bc8f90ced1f0e7fd8a2d1f2919de0c48f4883570a2c6db8093035619dc2a58111272e0eda33bc1ab1b6e024c33b864d076e0d4c2bc46779f2a06ac6fe8db7051600bc1ac917c835736dc14581ab0ced04461ac81108f5302e46fe428b9b6e3e541458093244e4f843488ff4851740047ca8f1b0f5237f43e18f49051645ea3e1c1811f290a2e6db8f1b00423e54292809306f6501c0c68fcb048608f47f48fb902d61dd439a828b016652143e147a99f2a3c6c6db917b1e363e5461d865183023d222acd06d03c6323a0d5c091012504463159148812706ac0888559036636dc01580928ab3147c6db8f1b1f2a45ec0158ce119c615641a3835b031a06047e58f4928f6482c23d4559805606043284111835604446db802b0ab21ea40d78093a942024a3d4d0011e3633ec78d87a91fea149476f8fed00520e0c689832f25f1344e76f8fed070600ac8f58f670b0619d499986050c5a38bc2d190a120051ea63d48cfb9ff606144578f4897f3) (ReplayFast.packedGroup 6 0xe4c4008999138e10d44f148019002264e8648b869003133488a91a2872709dc13083930cca26544f392fd0e76198c2f1856901ca416a332c4cd1ed2511c3ae80d50fba1f2c8a293d71936263c22d9229250e198c8628992872709dc1308107099a1224a1b91150fb2426c93591bf15150ba605282051001054604886650b7e08840df4107a5762ce2052c10702aa3edc052815112b625746fc4151820e0544158815505d1054608381551f6e029416a87c5012a45644a8894f1bf102960a8810726560b0405283928843059404f42d18442055416a82dd0f8a4a649f08163260e2f620a8c1072656115416080a5084200043848692814b041c99582ad02aa3edc2b281fb02a2029420383ff1506246448d90a1266a2d1a0a8c1fb08aa055416a81510f8a22341ef865327c2119ca2640a582aa285c16887c5111a4f84233846d08ee11e46e58dd1082e4ecc98380a50b55285e7d28fab16de36420a8c45502aa0b5416e87170f8a22349f0846708ee05447cf8f030af105460aa8150820f09dc083439380022d2a17ec9e500c22d12149d03d05fa473a083c293020e4c0c54f8aab0156098454d41078526041c4f489e313de1334a524107852603c4083826107262e1489e926b01aa1d9484d91450fb24d4481d90fa87270a4c078810709b2098493587630eca03943da914518da2dfc9a893d3163211f450b87851686224417b83ff0b3e0e4c0ff8fbaa2d7198c924510581ca04aa149c293015644144ca899b228f40f42669146a20b0a4c05580ed220a52345505105852602ac083826122d6173c50b856503f644128b5c0ed01562a6e26684070abd0a4e149936f0eb62782149c10705262a6a823d03d25de1f7488589bc95372a6c8f089ea95372a6c3ee903c9537124496642938fc603943328c6d238e1a3c8234107820e2a6c54f82611536041c5b6829313c5041e54d8261020e02ac8b5899b1326472435b85650cd6134487186a901aa206c33290f927ee26428b5c107153645ac06a91f1154144162bc9104a3e309848718a94a2d72a8403080ab0ace199416f82db23e22a522b3c0ed093a1a4a083ca9b04c24dbc0788491239245ac06a9201020e159a900c68f04c24bfc4eb51c985be0b6c4f089e523e2275a8b5c665243227846b884910d1e09848b591c90d2545ae35b868f04c219ac943881b21f245ac36851f183f647c254dc26115362de48e0d31323da1f748a293d315324aa44cc4a9b84c24c4c54d429385460a4a54dd20101562a6c4cd8407099a495c8e04a9ba40e4aa454d5207899a08ea900d201240e48663ad89eaa40f043c151919b0e4e2dd2900cc6d0eb64b144ec4f6d87fa3db27ded3a11f79473e2448565239e44328f5d1eb22a147c633585651f6648247d551efa2a212448f5cb3d1075478e81e9147a28e27028f0d3d7228e511a8d8d1b11a7947661108dbea3af1b7411181bea39307ec8e44d7b9b2235a40c08d7a874f0e941d351c98aca167c1ff87d6966f2cdc4f251c7886a2d2a8e2caaf086a2d4a8dfc0ed072146cea2387e30fba540c4c9507b8d1a1ad4335907b250d46c66a1818f1aa1441688282df05b63eaa882d1051dc1355e6a48d570d9e354a11dc48b01da08ec9ac51af891603b4a599358a35b1c9405551ab891a1f728d1cc6d15590b9e13b82e6845b09dc1165199a3da1f6490890ff133135ce0df81bb02de35ca7b6c4071389159e4f5899b259627ba200c40703f6159c2008f6d067121fe43d887f08060fc44de870513a9463610288e6a2eb1afc0b7816d0bce146443c819f1e8206ec0bb9174a31721fc35f816f02da146443c819f1e8206ec0bb806b199545f638b8c18a2f71c4c49c5177a5d227ba103c501040d09ae2b2826b1fb545ce62688788cdf1bd42e38915011e06fc0dd816f033a146440b86e48b3b19bc2ce461fa01e09f47bb44f187e22b4a200c4f10802159c30f516d8e2a497a6fcc2b11bf13e8e3038fa2a2b7059c28181610a2a1a1c115515983f62882421c4031085452e13c822c896312c48a55149910e335a638c20f18e144be06a92e28f8344bc3e0501b8ba6406a523c3e5148d31769b98c5c8e4b080c3924eeb84de3baa671c42919c524be239892ea09f145c827513f842e04aa3bbc2f10eed21e687288789bab13bc6ea509f8996427a2bbc52f0aed38661c68e18a25702bc0399282a217124c377510585ba3a4a880c3350fb943fe8c59150a19342a454f50c1a22a531c4c350bf935e1f8c57950b987e22b02096c0e109ba04b2857c4b12331428e13a91aca143159439d509d8c024e52811c4cd204542562669094825b02340965095a956433a7cec29704ce0b2279fc41d09a21eca641c40307fa2ac2222c6630889158615d8560986f064c0c38e6a8e4b17c41598c7d0e2617c439282b325ae320c2578c36888b124c222430f89aa0c3a246c4050f961ebc8a29457091905460a884169dd30af430080af118938a630093ea8f7f37c43df8fae9bef49ac05547bb8f760e526f7ccf91a220e345f24d29a1fe349a654cdc11a4e0e346e947bf871a3e72351c1851af5139671c91f11dd111766fb8fd9016a38a21f6cca91bdd0c7e18f83ed09ca1244076809b1e7e34a43df86a308b9419e8a0913f14d535c62688d709f8348cc84e8f049a773f949e28546820f34ec0834377833a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1364a1b87d921360b9446589990566025c087920d246645a409c8295152207fc3928685012a18049cc939503de165c89a42e589160b76a1b8b3d0fb90b5636282dd05aa200416a82dd05d6026c17289e713ca3bfc8a0883b01ca2342172c2d505ba15da16ac48905ba0bac17282d5133a266c34694370fba09d407287cb091213643558663218a111c4c782f708060cd216ac2e509120b743f182d5052a20645cf8aae85cb0b7417584d905ca47849c089bd09261ce4377937f13910b96136809b0fc63ad438b820505c60a544bf8c6e85bb0bac1728453132a026c0308a8301ca4dac53b831f151a017c91582750ad20b72229c2e505d6114c4f2886709f61c944f044fb81ca09b434784d9131226dc249878526d6431437782f71386198c3db883107fe4922229c2eb01360394151926b11a21d92172c2eb05ca13ec4cd884f01ca46b424494370fb643e43da87dd09b2101c246898f0f0a4dac86282f722d62642172c48905d6026c27d8727105e1c4c172829508a650da417c48909b250dc3ee87cb0dde469463b472789121364823938113d626f4102849310fe1bbc81c44fb8fc60aca175c2eb0e4e13ec362866489f713ec362c09b0d8913ee39382eb09f620065508aa3100626522bbc09b1dfe38d43b28ce90aed1c9e17588010e4e2a7c98989e324d62cf43b248018e4e0bac04d84fb15422a544ca866b01da24e43899179015513ee175809b10020a8c27d926a9003178c64b42eb81360bac362c1ff23950bae17586c526262de48cc849b05511cae8cc8aac8937468c4f842eb8d8a126c0aa809b0e56026c38b82ea89371b14989849b0fc620044ce899b0d1a09d48d9480181e209b440084f513b92006417943689371b14989809b0936200438b820505c60a5440c8aaf173e266a40cc295286e1f6484d8673241a267224dc09b05aa0a5471a87650fba511c8f69045093646444ee42d581360b52400c09b05d51f5e2df875e8d8b1b14393c15505651b1698986c516f247b43ec909b0e4e2aac93589ee8e4f1b14989872713322de43e0d1ed0ef31f748a293d68e4f1b149898b7923da1f6404d8c6d15321074159809722f62a1c84d810f24662c3c7218a9106d2025484e46c585661f8c362899b0f9a2772362d313013650dc3ee914518de1b148bd80aa8d8b13344e046659326278a154c2a913dd179e7938fd903063d4a0a4c9f1138e05244e9443d8d7610f22e7c4e922be48322bbc9e724d62a8a27dce350ec9033611880cd0455114e71a87dc887b47e471a883a873f103c86b403f80be4f84085803e872309d47c342e99b0e0b846d642dd8af23692159c09b0566339a16dc09b071d0b5642e82e285a7026c67341978316397a052cb3913cd026e04d80a502aa065c38a8c2e85a33dfc1418f5a832f02940aa809b15f6022c92e8225032e4974112815515f6137c84c82d10dbd065e0cb86dd03664e2a0cbc09b24ba088406e815515f6022c16a82dd0dae1f140dc816522550296052809b09be2aa438a85bd0dba1b0c36284bb184e4f941028261132e16d4112924704464c4c09982d3263a01f40b285e70c9a19241ef839f0aee154424a81f10a9e02540748ddb0179065626584c90d2505ce5a8939d1559041e2e3809129de50ec830843d23b9029608382db014a098417489e713c627844e186bb0d1a07ec2b2849107fe1abc3eb91d3103220842cd8295221e1de43a581ff243606540cb85d302e605a40f881bf012a2a3a174c0a505b6041c271826105820ba44f889c713d240ec35d83fb09960e440fd848b22b21f64229845b0f8202548878a4725e209fc37489d314ba1e4a174c29305bf00044e24107814a0b7c1308665014a0b6c08382df85b6098416082df05d24bb48df8b4885d346fc5a842df8526000495d8b4c85b7026c04885c705d20b7c16d91d685d3026c2e3809118fe50ec83082dd05d111162e789948727043c15190a90e4e2dea174d1dd02a3089c0df40a5915a026e052809b02aa3edc0aa8205209e0ac46fc87c502c605840b28c7d27c2296204dc2610136054417489ef170a03b404b8391169d0ba60a882df0136029430282e9092211144f991eb072511164f282df014a285c4e4843527fe266a174c7e325764b7c9b78b89222649bc550415181360ba40a88b9113de0984715415185d2026c0a889f323de0e4e13b899a82a309dc04d82e9014a08140a8839300c24aec5a9439381da3acc8e2409b87260294130809b088a13ec46289c713c609dc40048c5a40e19967158b8689f713ec33289e7092247ac595466584c209dc33244fb8fc6041a222c5bf040a02440df82d305be088410a8f0f0ebe103c02f8321812636f413d8d9a81370e4c16f80a504c2285c04d8321138e278c81d880107221f6493784590f7a174c2f7926d13a50c8605283930136285c16982df0d6e0814130810f088a25445a1894f09a60c8448984fb16b617bc46288e524de3bd4a29805f1af5111626693ff23821c9496b84651881026e50b82d305be1814130809b04ee111443389950e121c944eb4445899a1224a1b87dd0f9645143ae93d719364ba44c7884d109e116c91480d5064211148d9409b8fc653ac96f80950136444c4628b2c942f0b4c16f82050122128c2df934b037e0c842998fc490034c0c1c84393814a08140a8827705d2) (ReplayFast.packedGroup 6 0xfd48b984ad09824aca174c063040a07bc04d809109350b4ea76845280c707bc04d917d05b607bc156808f13c627a4203903d0fb643e424584cd10ee21cc15786b700c6271c2cf8ca10da2198c9c889db083a07fc17489d3082e455413f81fb1f2d018e16d81ef055a023c4f489e3207a1f6c35b82af0fba1ebc87c84cd10ee21cc0ff82e90722274c4ed859d00c626ec84591bc80c70ab404d839113b602440ff80f906f60abc34e903d0fca1d3c203887710e60cbc8ac81fb018a025403190b7073e20342e280d50669023e16d82d3011e2e121bbc653162e0fe45a0433ba9da022c042833b0606097219dc08b27f90ce60428376811f03b416982db03de026c4a7895103fe0aac60c833b170e1c5c35a810f054e48446d787ab0eaa112c22b84510206042406a808f1686134c45d85cf16b60da41fa8b1900be0fe419c81931b15023e07c80910b7e227404781bf060610fa19dc1ef055607fc16d82d312a2253c07684e90d6e043c1748b5b24661d8c3b29145067624ac5a1433b8d6e07fc4a8839116da4c4c79f836928fa520419a42d385b60cec169911525da0a9c2658b8b08922d3c9158b6485a70b6c19d81ef17221a741578411171640f43ec909b05a62d3c08792331c862d9404a939888a70c0ca34422d813608c4116816f0f1d0e7e04781bb10f206740ec946886770cec16d81ef013607fc1558c190e2e133488a839e889f53b407c816d02de10fc18187f3287201a431d81ba887f05bc0b694ed04aa083c8ba8f410a0a06740be439fa9da03e49ac87d9213603b44b9810f246604e45b391af012a17cc06a887903e2022c0b6909302f208a40df86590d7d0cee0f784cd26b21f6484d809b055e53b420882db03fe0cec4ae82e924662d8219dc1ef05b60abc16984110d3a101c26693590fbe20243f2874f0fba451424580ed03f645640818f05018a025406a807d27324f04598901b0e190b4e04b82d2866b026c15794ed188622740b68303102e41a2174c0f90c020f3425784c3256645ca16dc1ef055a0cd419d89e50fd20cd419d81ef08222e0415682fd05b6279404d81fb04ea4b7c7e082e9012a2d74836805e86770cd40f782ad05b61f8c1cf89c920761f748a287cb0fb2443c19d89f30d1a21ec04d80f9089e081435d82ab0dd2174c8bb84fb1936035433180e9046231c4372918a873f0b6c3f1833503de0ab419d809108a6113c2df839f137a10fc79e445381220b6c3f1833503de0ab419d89f30d1a026c4ee84c9208a1f6407c910f22fa1aec0ff82ab0b7e48ac374808f037e27542e9875d10f205a41f889bd27c2103c4bc433b83de0ab416d83350fc610444f5833b1392132c8f1433b83de0ab43f1841113d60e4433689dc866b07bc156809b066a0cec25180a509221ad42bb886510ce270c26980f908a64e44331867d0d0a113c10282ab04ea4b9c40d882321f234d43688c9b0b3603a4372851922ea5042229c2ad1386029434686b509ce275c13a928714f2114c40d4577855a4aec05244a3866a07bc24494370fba1f2c8a284a32722159e33184fa8947128c35b81ef05b60cec3f180f9091250dc3ec910f055a026c8ad844f040a159c331866b2126277c4318673243a0a542e9887927c2313413a8d9d175a273413f91548acf1224a1b87dd228a1f2c27dc2752452326a251c2db066a0cec3f18489286e1f748a287cb03de0ab44e5868d12ea09d497489b1250e4b9c06a932f0d25114e87c8431a34209fc238433b866a07bc15682c108220cec17584311386134c2cf86b708a64e443318fdc88a7178c7ee443183de0cd419d82c108220bac07684312722198c8bc443183de0b6c19a833b0582104417594eb0acd0cee16081ef055a0cd420882db0fc6451c16f433583de0ab404d809106760cd421880e5113a4f0437593d508a6219c22782050b7e023c40b82ab091f1b946b94453886203949b583350676114c91592bb16be0c7c58e4431866a02440f7809b01f2456c0ff82ab1832245438b85bf094606fc0dd808f02de0674247433583de0cd41c8c091013610c219ac1ef08220cec04882db055a4c4c1c889e10bc6275c35b83351036324a1c8c1ef05b60cec98984110122026c27d80ed0af21adc0ff857716d615940fd83908aef0cd43ab8c9a89f707bc19d841101da464c412923316b212745aa43358cd6134426e907521f20cd219dc09103de026c19d8453040a126e2df84a3269606fc0dd82ab122a067407c808f02de123e181817d102e1a6412e445383de113e04d917c867702440f7809b067610c6072830f27824f54856433b83de0ab416d80910fc6104424494370fba451426686b7067627044ec44118136463219dc489286e1f6c87c9075099a13743358335a31210c436880d505ee166c94e42db85b607ba175c00116810b96203841085ab064c6e842a99a5236420f7c6c505aa07bc33281ef05aa0aa4266848b2332126a159c0910fae3c3a0f7c2d505d6136404d81ef12a22a7c5c289e3129e0a8c087926b0d6e1d8c3b290f90f5e451407282b3168645a426989130cc619f43428b5b0da24a842cd859f16fe081438987050c92193458c855d07be123c19d833906fe113c2e742b381ca2a7c9b58b19091e4f4a0f7c2d505d6122c0f7896d155627bc8cd8725171507be16a930309160bac072809b0dd6)) (q (ReplayFast.packedGroup 6 0xa7489687630f1a0a6408792bd026e0b0435b8291051a0a3c0cc8157057239e214ec9ff04ca0a7488b83d8853b4af44ff829d04ca226444d911f149620b41864393852204ea1c8c27514990e3e45683d886ef09bc1664335832a4452174d22f0e35038e08984d901ca03e409980e30cc60ba2071c0e50226136409980f901c60ba61f0920505e20b7601b8d78854f3cf4201910081c7039408984d9026601f407c80fd002a13bc34183d91892226414882732306294434e82bb25ee02544b880e3143e0b7489b881b1042292c87c874b28422a9c1538a2a85bb09cc2b486a881c7038c8698bbc854f280451b42a584e651ba096ca4109160a9c4c08113112e2254174801506da0ab44fe82dd1492454434a82a521fe20fca66819522620f64846812d0416021c6ba91b485bb0a9c4c082e9002a0ab44fe848b26220b741ec42e989160a9c4c082e9052a0a5c4fe80fd261a4bdc51a809505d70fc440f42e989160ba43ca879d221e44c481d903d1e7a082c8f68693148628741f88499146a51d49c6869714910ba644b889505d20a441ec84df05d629248fd8a4514860c76139830c85d70a9c4c086bb167627f49868a3507e233b452242e9859209cc52242dfa5560f62153ca4505be0a9c14c8014854f0ba41ec84cd05be0a9c15189fd0e66478c52142df85be0ba4a7a83d885d30a9c2448897112a222c4fe911f2336290a16fc2a7112e225400a80f307b2447c3b08a42854f292434682a723fa20fc89882a7222a112497681950fce3cf451a8a43012a28741b791f683df07d40f781fe85b70244a4942d389ae19fa155c60d0c123732149d22d1f6240c430c902a84d705e412d422d845a3e7c7d386091f5108b611686130c1a3eb2116cfa31f4107fe61986110c2e40b20f7c60f0c32409a0dac1b5016602dc6fa41b59c4e02e46ec41738cd613ea0a4c6b5204504f6256944a820f1b1c9ea40998dba06d404c409b8dba12c40d988a280c7041c0aa80630292222c04d817303de253c4f18b8712a236040ff8c1905562dfc35d82a7241e04f43b58b5b10821bb42e980f9052645ca0f7c17300c60524445809b1b0207fc60c82ab29da03e4149822d13e221dc4f481ef207a1aec4e387d9148e443c4e99173189a174c19c86e90d120b4a116c09b00c607fc0a48c19052603e4083888b065624140ca809b1b0209ac24591ed0fb2426c04d82ab29da07fc445897324662d9c8d7917301aa17fc2fc941f045909ae88a92ed09962d220b9c0630292222c04d8d8103fe0aac0b9826b2576219c4f081ef13860ffc13a8c4e84d725640f780a482e7026c0a482ab020e018c0ff8d8105821f8c13594ed05be21bc0b942938116424c0b692c284d709d414941efa9da05ce048866e82a34dec9b181be829305240a8810702e605544cc4173820e05540a4815100c6026c427884d132a137c24888ad133a1a340b980ab233a1c542de8aa90b6a2fa414a86c3094a198c874926682e71a3481e87dd0f9609aa0a4c10702920544031817302aa278c4f89151091620fc8cc91310996132481e89c713b60c744f44173820e05540a4815100c6026c0b981ef1dfe10f20f7c09b05820ba40f7919d0e2a16f414a86dd21d240fa0f7d38105be26e439c87ed099227620b9c0630eb627b438a85bd0dba198c64b415182a204dc03188ad0cca04dc77f905482a304dc08380630fc605442458097150e132c456872a82a3041c3f18063115a0cac8548172820f041c0a881ef0d8a278a0f7c06302a2041c04d916d03de0b044f0932b05d507be031810702a21b1404d838f03dd09ae24890a283df265404d916d0aca07bc39d89e683df1c441cb826a82a3041c04d806322da22b40ff838f0d8a05440f782db13d22664174cba720790b6e031809b22da041c45681ff071e1b14171815103de3db414a8205275e0652102c68d09124d520f7cf6d133a272c4f689f10996122496784f2820f026c1c7810703de05244c9410783de052404d806322da041c05592ed1559041e85481ef0292018c1c9926b020e426c73d8b5083df018c26f8149026e07bc10282db088a02442e381071ec6418437194ef152a035433182f70906217c3e48436840b122404d806322da07bc055840704161f6484d810f03fe1ec417141ef80c6052404d916d0582081400081ef09be4c045a680910b8e041ca1d8f6320c21b8c3af8b7701aa3202102c14900c6081485482db89be2ce404885c7020e50ec7b190610dc61d7ca778b71268e035433183df05ee2edc241843708121f1c8438b5e840b12248cd415189be02442e38f6320c2054437141efa1522e0a0a4c8ad00c5023e33a837680c7023c0f782ad00c60b6c4f7406380c607bc156808f05b6278a031c063040a023c16d81ef055a026c17482ab183253b443b89c707fa03e40a487a10c7618bc209887d22e505260f780f9011e0b6c156806301360aac17489c720761f6c87c87b507fa081447389f10d6a21dca768c19099a0cbc19a89d30292176c2e985dd07221364072939101c61e14331867d10f20bdc368897120de166c40b807d091d0e4643b903b0fba45143ed90f909160ff435a887510e2276c77b839104fe5334344845b0676040c22780d50e6d0e4607c86b50c0a454c81185210cc619a43e790930fe221e42b593e118c636c219ac0f90be6) (q (ReplayFast.packedGroup 6 0x122c00280cf261a0bac51f40cf820e025c24580cf24460f64a1b829129f9033e04b8295020e03f497b80950916033c98682eb1471033e14a810701fa4bdc04a9158812f025c00a80f7052e025c07180f7019e0054132810709160414424884b27360f6426f91fb1fa22612082c26501e2041c245897f0211033e0898107091604143ce80cf226209c2082c097002a0fa407b40cf81c61b0426f8097002a03dc276810709161e643ce914522624c2482280d5025a323c21180cf0d06111a07bc0e3012e0054083848b01ee0f64a1b82910fb21f6c3ee9095213643e43d791450cc644b44bb8113090e27ec1f88a03289204b426c80e5218a515c4fb40f7812e005407b897720ba280a07bc107020a27e481d87e50f3e1f64265811301c61b0404b801523aa121c15e80ab152603dc70089fb24b632fc16685d3050209fc46141058226137c441888501c6025c0839461015640f43ee914501ee0af408292f701aa119c236847708f204cc44e808d0b55041600a82bd14064bdc0748bb881ef041c0558097002a2a4c26f8883110a0254750807d0d422a92071c097000a281c0028a5b002a0994078810701c613d409640e389b200140839381144e124c39c86ef26fe125a04bc005020e025c07180f7140e0414096813507b231b422a898a826b041409684d904da0014083845513164a6c89e866301aa0a348824105800a041c82292c50fb21f741ec909b228a49ac48894d5131503de071810701ee04b482287dd0f964514456817307b103de07b80e3071e2214083848b099a50dc3ee87cb01ca1c94055875d19264cbc4fb40f781ee038c083810504ee04b2082c135020d03de0718097020e122c07b8105025a04d682292c50fba286c1ec410581c6041c245809701ee041409a8493270225ea09ac4d901c6041c245809701ee1bbc3ee944702a90416083848b14164c4423383d9286e4b143ee812d09b21bba07bc10712ee282c15a931108f203dc3e283d9193a50dc35b809f0fb6084c22a90f90cb204b43358e8308e1038e50180e3012e0a3c08284d9130e229c45582b50269041609680e3012e041406a8107130e4d5c21a8a2e820b041c82287dd228a03c4245826902090a3e0028a5a81c7001452d8a0301c604b4083827798da055678683d881c743cc0834097858205541b680e304ee280c0838097020e4e74517427782aa0b041b6898701c7136408387e312ee4e044bd84930e721bbc9bf897c800b038c95d8005025a09dc24980e3020e288c9098f3c84ef001409680e3020e461c16f40e3820e038c002812d130e122413b83d9286e1f748a287cb01ca0a3c2b390c4851f038c4c3827707b2041c26688e884ef09dc00a80e3000a04b44c384d9020e265c8f9871512f626148d58f3c84ef001409680e501c61364160827707b21a0c6478157051b44e49404277820e038c26690c084e350dc1ec426385ee10ca071c1070226001409684d908aa039400a813301c6229c45288a911561aec59d8a0301f213e41ec868305ba0f82071c005025a115400a80e304e6001409681070d7633b4a378b3b08060f648f989f684071b34148871d1d7d0016083847f099247b43f2879f000a005414d81f706ed001621582c106da098c00282ad020e132410189851502261a101c005055a261c10187d9221e09dc4304203a08a041a002c00520ca041a002c28d020e02ac8228107099244544bb8113110a220c1018df90006001446683d904e2280a146c107051e4bb44bb811305620a32147c695020e11fc26482e4851b1f149948095147a27ea138c68d0fb21f7488787cb04e2098494342718f4e4502131d2e5020d07a60fe8392820f07a40838015052e098c4ff41e9820e005444c81e9113609c488f83d90522098c4ff826501e20b243cb879921f245149a88a1f149a512409684d92215098e1318107051a0052138c263020e0054525827113fe0a3614e8273149909c63ad8a4c84c707a408380151132226c146898283d329440f489ff22a221043cf8107002a0a6c13141e994a2041c00a82711499041e147815513064af41478155130603b408782c106da136444c889b01ca2934030936f145627fc9b5830f113a0abc0838a1f0bd20c7c5258a37091a4a842fd8765079a0b8409c9167012a07a2147ca4d051e293417389ff061a0f6440182e31306115409642e7855a260c1738a4c851f0a3c528430d949a0a3c5268a511d8a260c156925d13fe03548a88c7910750b9e1478c8a85c719ac97e428f9132226c1478983055a115499a931113fe04b438983d904da1a3c33584d10d6e4c9494380d510364d5c87c91210da10a3e0308a2b26de27fc17382af04ee1c4c1718a4b051e0394096830d11160f62186c0ed09390a3e26e812f09860e441e681c71d5909c6138828f28de0f6214ec28f07b2293414e876702590a7652682c101c50a3e526828f13060a749118a2514a10a76526828f130603f408982c114964f2c86f8a510d3a0aec3609009053a054c04a8c9d090e17f42fb8a3707e60c34167879b0e961a6a186c4df01fa044c44c889b04fa03242d78dc2853b292c26f80fd022613bc16082bb0d8240240a985d3012a074c0fe830d25c21e542628dc30f7a0da41b79111146d0a3e44c889b257a0a3614c912d21361e5414683d9223e293418e8a4a851b) (ReplayFast.packedGroup 6 0xaec07e825e81d718fc04b40cf824601ce9a5800480c706e4002401b9ed6001200cc0950d35004e005816525b5002e00d8063003206ec039800b124a23c462084d90926255408382732076243449387dd08b61f2c3d7914528ae3c52005c0cf209e0064620849300e606ec03182ad099a002c3ae88d4801706ec00c806300e60ab4a2387e50e9e055c00580131882124c02d80cf20ba0a746ac40cf80e606ec00c87211882006400580130926016c047841b1b9501ce0dd8073019e055c057801909aa01cc0dd80cf02ae42640898c4108ce13ac17981530e022282067c019026a4412031c01b12da00641788c4108fa254426683e10cc606ec39688ee80370064178868307c10066031807305ea06ec08680cf003223c447788df11b219ac20f88d507ea018c0dd801911e223bc46f866b019e236428985010d0e143c2e48721228623aa00cc0cf021a01cc00c801b209e17cc78383df025a1f6407780f501e603aa07ad09b00e617cc8728095209e2dcc43b40ef821a033c00c801b209e03d403985f305ea0fd407740f5924203cc42c40ef81ea251420f890a80370064067810d04d2018c0dd85130a021a1c03982f10a1e1724390801b12ba2504077891f091203cc80f9037070613cc43787dd1dd21f2c42d89688037033c00c810d04d24bec3ee87cb1d3e2484a0e869280330434031801912ca25b413491e28033018c0678925108e251c4b6810d00e60bc4176800b05ea006c00c8013209e0fd42f98ccb121a3c1ca75841f05f2199c7688ecf0c7619047668f2d1d9503d6086826909123c1c1ef84f30fb643e4a1040eb8cd6218a067c0cf0a1e140403182070b96166c1bd800b05ea13740488277230203ac07a813912b903d6289850100c61a1c284857103761c840fc903281d70f7c28085090ae206ec0318721021a09a417880ef0272122407a80eb1ff64064702802309e6315c3ef88090c36174c51690e51ef2076c80882c519e623c2134c063099213344a34139821a018c0dd88ef16f2242c0fe94b4821b043409c820784d2001209cc063037604e44a884430a2614043438721021a143c2e582770af2308c8194139819e0436156904f12362544031844312aa06ec28985010d0e143c4a685c90e42450a07ac0630ac603aa077c06301de2572031c1bb00c603d40398139055a043420383df1e0e174c2f988eb10de25a41508940821b04e403182ad032a06ec07a810d066a25cc47a8299021e202ca14410d8376018c07a885311020a6c0864139851e0012086c06301ea21dc431888110ce13241024063800a0a3c002806301ea01cc17a82f3209e02bc986871f07ba344c1ef841b04e204340fe813900e60bcc17a80af07ba413c178800b002607449d980590c6504e6289801b04263e547bf82d104f607747cd410d92ba2534676896881eb0abc38786c100e613ac21282f509be13140868bef115a001407a828f055903d615880730a2e18041038f07280202541ef82c10fb2426c09c8b7301ea22d2160d04b23fe2512158c0730016006c00c801310ee214c4378863208a1f943cf80152862333a157c073055e365c00242af97de0ab445682b1055e0ad654b8004856301cc4a2887711de25bc71488ca855f2fbc15688ad00e6002c00d801900260abc429886f1eda04b43f2879f002a38a466742af97de0ab424481950d8201cc275842505ea137c262810d0a2e18041038f070fa202541ef8295174613ca156c3eb12a10a7603982f505e64b0404a800b0026016c178815710ae100c0679157017a353442c863b071a354a147c5c704d10a369cd80aa84d30244134427780e60bc417a84dd01224c2a138c07311be238c47a84c9222a214c49b930d116909a626e94b0837b4c340ab41bb80c600120aac1bb000904d60488004825b065450c410792aa0ff449240cf80e6102c2f98f06812f06f40024015852e1aca002c097019e005400281070916222c1ec94370fba1ebc3ec909b025a03b4919810f026a04e404a8733020e222c1ec84cd0d3a0abc51d8a532732464c1b78401144504d607681070916025c0678015000a222ca4183d8825b1ccc083848b11160f64a1b87dd228a133415689851382261a002c097019e005409683d9000a0ab44c580ed020e122c09a9436825b025c00282ad131603b409681358fba451464d8a5a819f033c09a8154825b001408390451e7a04b48f98a2682ab001408381f704de0b343cc879d228a44c4080904520763cf406a812d14664dac5134135819e041c09a80ed29ea43dc82e83d921361f6445388ab207a447c5294135819e025c09a815504e21f943cf81f704d109c6083848b208a50dc79e812d07b247cc4bd4269859a09cc4c34155812e1a7427680cf022603f415d92f71df232740aa83d909be1b0491d81d304d207dc7ab8c91050641f41e98f7d0b5e15542a58bcd1e6a3e6410a8ddc84d307dc7c64155820e122c266829103ee0b2a09ac073093e212a071d0ed286d033e14c82950582025c083848b000a033c4c581570d3a038c4c2910d0fca1f7c3cf8809020e261420381fd10962124002898b0582261c38582730ba617dc2fe94170c3a0a442cd83d9283e041626f80f78d821b8a071c0051316025c083926128660f644c384af09861334139812f01aa3da2067c295020e025c07e92f7012a)))) (q (q (ReplayFast.packedGroup 6 0x109c234846b08da12ac22f81bb026a0eec101830f084a088410d85fb06c61fcc2fc45fb88d611b42a885f984b61c847758ccc876712e425583b30a3e0ed22fbc703293d17a626f8c2c82fb1bd40be408f87be06e4842808e8bc7207402c45dd9f92062c7a345db807200d4095459188da11a421485908b9f1a4493c85cb805e025a075c0eb036d171e3228637037d0f8e1f186da8b8b0b3499687988b87122c91091ba8b8301e49b4806280b7011402d45bf918e0b32268c26f059a1e548878799228a134422d87f889a309bc084844b0ff109de26882768b7b1ad461e45b989a241ea2dac1bb27b116ce01487688a33058c28c4339814e0ce22d8c1670cb20a3a2d7c273211d115e0dd84568607058c18145ad85d6080404c45a38b4606da2d5c2e506d9168e31e80968b3b03e400e45978a2a1a1c117459180ae00722c7c13507a60eda2bec1c9039e015a2bbcc5518b21b3c625450f897612e42878c3f19a906d60da8ded1c3e02d47c244e789ce15dc6eb80b91c2115de05b94ac8a2f33bc6a744f180d2145c27845758706418a278c4f11a5d15c67488e9507063a3a2b5c3ad09e2345c69743cb9a6202dc6c3405ba42e0f2c02d456981c2037400e456381f209e22aac0dd01c2004a108c07502ca004c16882108a9734fc6a181811a79151e10183b68a3301ac027801c8a2f345c034451397262e54262450f9a0e341426245098412452a1e7c3cf0b21141e0c48ef08a030abc38644f5831a363a279c69307fa0f9c5aa44f1816e02d468f43a98752209a275c69d04bd139e7488de70166386a26bc3fd07fe024226ac4f10963101c1f98ad0863b1b0415e9129063a1f442e08dd4840f081c34944a58d763712251c48b126108b604a909e829312240a441ff8a4615f20a5c2e7029507be11681ef0c2a07fa24ec1dd0669126e2ad828e893343c4444408d82260234846448f81ba44aa246c113089d0fa638f899680032b1c0008aea800b0fa400243398672001204dc09b00090b4e169800482a30544002400b80160012241d4b700090ace1598004874f0e9c002439387260012238ca2900090c7e18f800488af41c4002430f861e0012186c30d000911569a2800488a724540024451a5660012227d43b00090bae1758004889349ec002444591260012170c2e10009110e8ed8004887f51f4002443d90f2001221bcfb7000910ce2838004884b3c3c002441fa63e001214ec29d000910462d98004880316c400241b1836200120b6c16d000906a60d48004835f06bc00241b383660012045c08b0009068e0d18004834f069c00241a5834a00120cfc19f000906760ce8004810b021400243f58b5a0012100c20100090f4e2df8004837f06fc00242d98b860012167c5b9000905be0b78004836f06dc002429f96d20012101c5c70009039e1b484bf23860e5204cc3d3000902460dd8b7f040627840738ae309220014089809917061b0416780910b8e2da47878663044a087c1139241037e02ac0fa829f21210b3e5718b7f040627840738273000a044c26f80991706252c24382bd05c2105c0dc80ab053e09e47e6420396fe080c33180e7000a2b8c0308b41059e02ac087889316d6120c50993e8859f039c26f8099170600144a582e0840702645c180e70d8200145b483f481cf2e0410180e715c60a4488b89e101560a7c04c8b83057a09e47e3429f852e2b8a101cb8101ce02645c1800515c6252c07c8291222e278408982bb01fa4bdc04a82d905e64c3416792b30f3613743a581b90185039e1378ae281332b8c04c89e1225a1dac4208c6116fd0266571809909be136426e8b8116d610445a0409995c6026498680ab053e1a5413280f101ce454441d914526a22c5c8f98b6b090a4f4a04cc00502264acc571894b0132035407280dd16d60bcc24280ab261247343aa4099883e001408992b304060104571894b1e1e04cc0428335052a0adc055869504ca100421280e72a0e026433192fd16fd026604c822e81cf1aec5718b810522039a212cb630426143432f806c880303c4571826502320824200441f800a044c9598ae3129644ac06e80f9023202ac104826501e2100698c84008407044c002894b1f6e080c0978f6b01ba44ac1b642038dce2b8c26f82031701104665e8b7e88030a7c9a643f596fe01845a042db85b600121f5c1bb13510fa626f8f6a87b3154465a433b89be1b8a090c1290241002e005833a87a7002c6b9439f801631321cbc00b27050e4e00591748723002c69d430380160c0a1c7c00b0a8d0dde00585aa86db002c2d14335801615d218fc00b22350c7600590fc861f002c82f430d801620da17ac00b1ae90bce0058d7885e3002c94242ed80162522175c00b0d7d0b9e005914e85cb002c79b42e38016526a170c00b27b90b7e005911e85bb002c94c42d18016205a165c00b0b1d0b26005906a8237002c08d42c18016477a06fc00b01bd0ac60059134855f002c89d417d801605f2156c00b218d0a860059078853b002c826428f8016146200ec00b003909de13a907a84e3346c0c18d1c84d337446b481911b59081e4eb806116d90236043808d0016453c44641b983f206e41f383f1168107e61f983ff080e2cb20dccb5907fa2cba09cc46508ea0d8c1d28364821b046489541078b7a001207ad31d000903be34e816302ce) (ReplayFast.packedGroup 6 0x33ec562418b9e1606440c544b189aa12c404846139b4a321c6af460d8cca184c3068f2a8ccb3c8c3038f24893b077c24e465385621c32322c1b91a9d18fe0118523071a432a31ec2010e4118ce17382f089d70b44275461b85a2097a22ac45504061ea22fec5890d9517ee0b0816500c517ae043908c88170e7c63d801c8593108c205836f223217ac16445cf82ae35622d3c15704f23bac75545998fc626b22cbc0f90aed16461cf8c5a8aef044c17940d1824e4334068806c8a7b119423187fc8a4f387405a8de88a2717cc05783da8a1f059c2cb44f387fa03143a587df207512f63468c308957100ca35418b8316356a241d0bf15d10a8e70a89ab054629aa240c1c7012d0f0e2c9858700c50e461488ebe863b039421243178226137c57d82dd025d0bee18e8f1084b7011400e4235885205720ffc1af0846009c3a981ff0362096c25c84ab07761a4c20d823484b7108c25c84ab07761a4c11a86471bdd08d66108bdd17c60e0c5ef41ff836207fc10d84f283ff0e4421180270ea606bc11a81c10192343417d825b0b9e089c0e080c900460e340ff8bb485f716445ed425b8a26334211ac4f3097212ac21180270ea606bc1dd84bb044e1b8c2418317044e108c01387530376068c06483c305f60be411a81ff0b2108d6235846d04b632ec6558c4b046a2d5a0ffd0b30e861cd40ff82830d9e32e218bc22701aa11ac236825b0846009c3a98bdd19a232bc67b8c5119820c5c3678235037615742bb8a7d070e1202241c1af097a12ac9d8426b897a12ac098402784d6009c2118227090509ae13580270846436c25e8221084909ae013826b0846086c241d0db097a10921d9c26d14d909ae1d981a1019214f42198423004e436c1d98161084e0c3c235846d04d50ece211802721b612ec14f81bb097212ac1d983b909060d343908bca8767108c013813521b50e460d18cd90b4e32da03dc1bb266d009e1d980270442089c10d81bb0a4e0e4403d85990a1e32546468c8514d215dc1c68bd30352169e14180c88aef09bc565450f8766009c11082270436149c1c8807b0b32166c0b78161097a109c25585fb0326061c28785770aa20a3c30d85fd033e169a30dcbeb179117f6a0381e31db917ee1d980270442089c10d8527072201ec2cc81bb0bf606a406481bb0bf6064c30d8acb0bfa0a0c6578cb317520e0c1ac8cb08bfb33442fe8bb507060d64669461b858e048c60d45fb83ee166c56581930bf62f746788bbb06b230822fdc383071a2f7c5f08359172516660dd8cbb191233046648ca70d9e0a0c06481a917ae0e340fb8aca8723009c10d8227044212ec25586e30342032429e8027043608841c8846b08da096c219c1bb1dd50e4625d8027044e12ac3718161084e0a74234845f0aa217ea03dc02704360884235846d08663b7412d807b03aa032203dc0270436088421980390b32336428f819908d611b412d8edd097a12e421481e100f60e445da45fd832633522ccc039050632dc28f819908d611b412d8edd097a12e421481e100f60e445d444338866166406444338a4e05bc01382210072068464c8cc50866061c62a4433884e10a42194599804e086c11085988bf71fcc1b1459983763bac29ec53d1975149e013821b065e06bc0d181b1019225ac1e1c3c319a217fc5ed43c38786144e1418cae878717fc2c8431788d611b412d8cf7198232bc6288cf10d9e08d43528aaa804f009c25e84ab062e32340d78132862f0c5c013821d1a1a16645cc8ba10191009e18b821d065e0584289852701920f0c61c851f0bf60d642fe8bfd19a22fc466c8cd3004e148c9e7838325621df22fec0c9043a0a0c5f680b7196117ee2fd85fd050632cc0c48c448bfb058401784290c6517ee66a81890fe6312a1e1c317043a149c064872917aa0a0c1e14527897a12ac2cc81328a271ca425e84bb097212ac29385990a25149e5da8317043a032439485270b230a0c5ea4527819205b40dd8317043a088c0b0842908d6149c0358519071e3bac29ec283194d149e18b845f08d20d8c1af81610a7a147c2fe816d010a0f642c8431789e60c5c5e484f3062e33dc68685990192327c28f8d0f0a463014013832f02c230e45fa93cf0efa42d417f838319fa0d6468487f30bf513ce0d78d0c862f34342cc80c9065e0c5c64a81bb17f6240418d87fb0a4e323425d84ab0a3e1b8c64c86cf0b061684302872119450c5e68685990192058418b8cd10a3e33d429086cf03f6414c3fa90d9279e2fcc61c8bba862f343419784f317fa0c5c48087a321b20584234845f0c360d7c6698c39016e2fc230dc59901920584211846908be06ec28f816f19b218649e785fd17e230e41b144f38a4e34342cc80c902c2147c2798c03085e1b3c2c18b9718722f9c9e787810e6a07fc2d083830c2a2ffc1ac8c008b330ecca4e44f39a1a00d41d981610972108c21481bb0a3e06a40b7861b187218648fb84f306b21664319c0490bf3021400e4599819211a423585990ab6169a2ccc6050c5e34442fc8bf689e712ec25c8427084611a422f835d05c6166431484f31a01186e0dd842308d2117c1b1835f0bfa18660fb81fb15b917fe291838d0c7117f6315856d0b4d17ee67b8d0f0a46343c30a8bf50bf3160c25e84ab279e1e0439a85a10aee062428743b38766103c0b084bd0972)) (q (ReplayFast.packedGroup 6 0x2c742848b1b156e00544db82b50ec20242284c1bb002a26dc55b93bd163100560dd8ab7002a2c6c08986e9163a240c28480f90ac22c6435085af095e11441cb450994ee06ec55b80151636142458c401583762adc3748b1d12060b7c0488b1904e612440fe86ef14ee0a5c00a868f01e242443ca87990cc61e1c8a282391222082406a914a8ddf240c3748b1d0ddb137c17046e9963206ec55b829b18c221043cf94288bf3022c2fc46db83761c747fa46c793760a9615286db136a1b1c4db46db8376136415289b7056603940ab8aa507e204d420982911d711aae33586da854b16bc35582a516391aae355848904e6038a355c1bb0b5e0acc36386ab0d9a1c6c14d890f23761f941f8874f03760a5426c811301ca0c742288aa5082601f40428ff50cb20b149fc46db829219ca363c72f2375052624484cd02920b0c84046ab962a23fc47e84f88b5f0acc28486ab0b5d1b1607786b28d7f06ec39080928d6703e408986a48d5703bc08986cd0d4212bc35446a588a20bca350c1bb1afe465491d45af94ee46ec3ed87b521f2133408982912892433c53a866309b203941f0813305ee0fc403e906f084a29c2284c1bb01e21244347826704660a4414b8a850b5e40543ca866301aa1e1c284823885672c140dd86a116062c2455986a509be03943418997191e44e419d86c1161a1c7c67683df07fa0acc57b46a183761a9426490450fba45143558c8f00fa1a849eb8a728d4306ec5848ab30d4a1a844d994c7161a0ad42b08b07012a07f475046ab961241143ee91450d4226cc47d80d501ba0384488857714e51aa622885968d4b2c2c0dd8ab30d4226cc08988fb05222c242449095286e198c33587e516061e7c07284d907c23e745528a73006e03e417946a183762acc3508b0b01e62c22350c1bb15661a84586911525ca24a42658b0307be2bdc07282b307d11a860dd8ab3053223ec16f8b09160e12243f184192336101ca2f8a728d2f044c277923b188e15821d9c1bb07651a5607683f1269e4ada348c02b005e06fa345c2ef1e66063c7774279837609e233fc0850cfd1a261e98135037d19fe0ce81b68cb3044c19a4651810a028c0ce907289ab06ec26a83fd2171180e0b0816505b517762578f2e8b4f11f45e793128ac7154c30145199f2a2a746fe449b86e64f4220dd021083512060db83ab00c50cb608b949682374d240b18519023505f632c82130d0208640be42ab9b9e0aac1d64053865a11ec029855a88370ac438544158256522c212430185820abc38d42ef9e023e440c08f1684bb12fc91d406d8be208040df806d04ba0c0492282ee860307c437b8f950ca23c6a12ec5f10402018c0ea81d70bf606fc036825d03760c042d3827922910c062ea817702ae27d46a4425d898601bc019825d03aa075c19a81bb0606169a12ec0330376048c7f785690b4e1a7415c82d104ba085c46e406d8be250041008063033e06ec0df85fb056a04d404583010c9610542d384ed26da01b47f7441596c6317c13c822a860308041808ce1191a19045e24301840206fc045813500c6067c2fd84ed0602044c2438fef024e480a180c5f1280206ec2d3428b9dd6337a088c1bb0e3100d61458f93082a0c046d980351ffa04447fb87f303123d1a20ac0351ffa0a2c7c983011e3236cc800862f082a106c1ac867e882b0a2c7c984151c5a02cc09a8dfa882b00d47fe81df006a3ff418090010c5e4cfc145813502a90c0601a8ffd05163e4c7f880b71c5a36cc022841503be018a145c1bb006a3ff424d828b1bf60c0401a8ffd016a3fc46d98481034604447fb81d10bba08547ae4481806a12047fe449b83a638b2145cdb3006a3ff4145900106023d1c0d78f190056336466d849b00b206147fb9479103a457413c449b9e32060c7e44301806a07347fe428b8c6240020c8c1bb181902760dd8562806b0a2c7168035032206bc6fd80b51fe200d46d9828b1c5a06440d18f6510261df485a81af1bf600bc02c804900be1a2c197834d1fee3fac2ee80230a3a027418040359b66064424d80350ba606a45e8449b851638b47c980b31bf50a2e6d987c3032306446d98f1905163e4c031818109350a2e78c86891fee061414546899e32534471e802519b2336c3448feb0a56071404b802b266623e419790010c862f0c7ff92a312010a2e0e58f46832336cc0c88f931c5a0a2c05b8ff0851706447c98f19051606047a3428b851606447c98f19187619fe0c78ff683230a2c78c8cd919b636cc33f8ff10d221a547a38c3b00ba3fdc0c88fc88d2b06145b78ff68d23191c800467f9b660a2c0d28f651c5a204c3c087d520a23fdc3be90ab00563c64800869124f20d4c33f46918ba6336466d8f4703e6060c7e4815b28f2434469291e68cff16cc7f5428b8d2236cc0df828b012e06fc78c8ff7030a19fa348ce2d1bf602d47f8468986a64344800467f83823d1a33ac52f0b6102761118221013a3ffa24dc1d71e8d11ae235849a8beb17d4656418b83163c2c6b78d5e8cdf369c6d0838d1a41096e7e790da80d700ac035825a8cdb295c40943cf8cda40c4817860b1f550e6e1cd83ce8cdb40d47d786070c2a3ec2334c5030a2217242fd4667940a415c16646658cca3c72165c52f059517ae15085eb0ad116662cc8ae68ccb3d2c0c08f98893711a4213849a89ab) (q (ReplayFast.packedGroup 6 0x6ec20d463d837618f22ccc1bb0b3118660dd8618854706ec15145cf8376173a241c1bb09050fa60dd83e8800306ec00044b1837612c23d7c1bb15490ba60dd82e88f5706ec8a547a78376419a3d1c1bb1f710fb60dd83ec8f4306ec710479d837635723cac1bb210516060dd85808e1706ec385478f837640223c6c1bb21611e2e0dd8a308f0b06ec3c5477d83764f6a3b5c1bb20fd1da60dd88da8ecb06ec4284763837623b23aec1bb11c1055e0dd81568eaf06ec5374753837629b23a1c1bb11651cee0dd8acc8e7306ec560473783762682399c1bb15911cbe0dd8a608e5b06ec563472b83762b12394c1bb11ad1c9e0dd8ad48e4b06ec567472183762b4a38fc1bb15b11c760dd89a28e3706ec531471983762b4238bc1bb15c11c560dd8a648e2706ec56d471183762b7a387c1bb0e411c160dd8ad68e0706ec576470183762b9a37ac1bb15e11bbe0dd8aca8dd306ec38d46e583761c7a363c1bb11e51aa60dd8af48d4b06ec4d546738376269a2e4c1bb131917160dd89a48b7706ec4d645af837626ba15fc1bb057d143e0dd8af28a1306ec53544ab83762baa254c1bb15c9121e0dd8adc886306ec57743c983762ba21b0c1bb14cd0cde13c822885bf17ec1d78072859306ec8758af0858b108c0138752808306ec02042b39d7e379431d80b91d710a966ab863b1a9d0a660dd84a909de055c098425786c200520f4c50302c2143a0dec203066d04fe1b780e3a52a0052036c155036e016e29c85c8802b016c09f81bd00da0054089939b23761f943a780e3090e29ec15986730ac1038e02d81bd00da04fc08982570a11016e0de805b00da47540de806d002a122c089848705660fc489287dd228a038c9e98a7c81c704fc0de806d002a044c24382b307e244943f2874f00321582036c05b04ae06f442a806d05be26f2036c257027e0a4400a848b212a26ec33589b509b2095c09f81bd00b61b1c00a848b052242543318b7d0b360394861846328ee36fc036405b827e07a458f805b0156099c14b81f70b89016e0f4813f04ae26e40de81130ac22c7c139801509160a640718b2109be016c24382c908320eb214cc1bb037a1a740f4813f04ae26e408982bb0e16174c00a8561012a2c7c27682c9090e44941598419054a1f642188b210f7a0b1436084df0792334c8cb425784ae07a414c8b21027e4ef458f4299827e00540f4825709be06f4360912d21361f648228b1f16221f8c07291050d0644e48cf4257837a0ad412b813f20ba2c9212bc13f053253d400a41bd802a095c0de810f027e0a648a6912d1652426c3ec904520762c542228b00837b06ec09f8257137e044c48784ab165216bc3f2879f0e9e16ec14a8297062e29fc0de87e1056619ce04a83f10d3516ee12b813f28522c9a2d7c257164e122c0f48b230f72412c58083f114020aca255c257137e2c9c09f939b054a4c3453f449f826601f4042808b1d420cae04a865883d3005409f81fd027e0b8400a81e90956263c089849f0c0a101c243832a895704fc0fe81e90956283c53d44ab8ec204fa24fc01504ae04fc0fe81e914fe0b86132903d0fca1e7c14b82cc83d3095c170849f137e044c0f48b2909be243c354449f827e0b8412b8761164d07a609f82910d9a0b8412b81e9137e06ec170860524a20b240de84190db507a60f4813e85c3127c09f827305c212aca0b87990b5b1f2c8a28eb689570a4409f449f8956127c4dd44ab827e07a4170c13f002a127c17084ab1375165e14c84a285c3165c24f84df0b5a215417045ad8b2e005424486c1221a50c4a0087d90566174c4a14597827e005424f89bd095703b4893449f8c0a0b2424f832a8863074c0ef8f5904fa3e3a005c0fd1fca002a164c01507e24c34159400b856e002c3728c710b59095e09f8257022600542d789090d762cec53d80f9059206ec09f829b0b5e1b9c592871b05220adc7f442c989be1a9212bc13f002a16bc4dd829b29ea4b9488a8b251626132c2228afc827f06ec12b8431157a16ec55a83e9037604fc46985bb156a10c455e84df04ae2afc08984ef002a0b2489287d9221e03943418aa5088e454401b859714bd0b260dd84ab0592320a2ddc1bb1576005482287dd228a4ba40dd8431157a137c09f80d5154a044c00a847f0992095c55f88d321fe297c3f080f9015217e2218c1bb04ae2afc00a84e30d6a16ec26c84dd156a2ac482287db21f22aec21886728b7706ec00a8257157e122ca1b87d9221e45440dd8a5f037603e409f811311a61a9212bc13f0226121c0dd801504ae510c195c4190f41095e09f8113090e095c0dd8015099a132c55e94611561095e0dd813f002a12ac55d8a190d721f743f28a5f228a1d3c2b092e9012a035405e943300fa4f0209fc1bb133e005409f8abf25da445455c84cd0992132c55e8ab5156216ec1958c34827f06ec09f8abd133e005412b8abb178e511c3ec909b24d6297ca1984af098604bc66180d5046e2ad212bc1bb002a04fc55e899f288624d43ec909b24d6297c0dd8ab9178e1c847148256827f06ec4cf801511a61b0416f8ab9157612248cd8a5f280250c42e9813f0565095e302801504ae0aca2d7c1bb18c220fc85e912d002a20ec35d8273298e132c26391451676040406a8aa5026a022c53889b111ee165a284c4870549005658c81bb0dd2) (ReplayFast.packedGroup 6 0x3cc4f686ab13d103ce04884cd01e644545c641bd81ee02443818b8b13d643bc5c7414d8862024407b8703099a44541f540f781ee06f40a680ed193612aa0ded1450fba03dc048935920764494263872d07be12c409a81bc84130ca48e840f781ee1b9410440f7829a098c07b82d284c7082436c84df029a055c13182d38122165c82e84d71691098e0488135027a0ee41ef85968413024410484df0dbe1b043ca814d02ae17a404d80d523d222c2104c0910412122c0a680ed0f2a25fc85242098cc619ec34080910d82458c238820912b6137c810830c841312240ca91ed0fba1f2c9f4921f01550536048839f138a132c1be839b13b227a424486c105a6137c43583eb23da0eac371859b08020ac40a686ed0411053604884cb13d212248f687db0f6a0a5438585d30c0227440a683e304c600521d5c39b0d0627621cfc39b088a27621cdc39b015627a43e68090873721ac376837d93d20fac1398a2513d908264f480ab0d1e03c413987d90fba1e1c3e591450472244410480d51b921eaa186c30d06f90e3e6b486a31ba10d8e302870e866f1b342d243359aee359c0c18da881ef136c10180f6853b348c05a8d3284a30b0414e86e2847f185c3048f8a811f1b943b586f880bf017c26f8351066e0c3c76f803123e610b4128827900623b7c187833706a20d048f9842d28aa094434086e309764774281804117f2301c11f822f29424f8419a808f02ae3d8a177c60d030a3d3c3038f50811f048c0828201011d09060ca8f68811f392c177827b011d08fe120823e84a31a0411586e3097613fc3c880cd23ba140c1b1825105e6055c391430186023c821b1c0410bc50cde35e91f3234d0c3e86d84e112090bae1d2945c84cf099c40742e3833e01aa16ac70b0dca0a4a15fc7cf012108d685291b90d350486100942c81b704d420a40c78b321bd2047c6650a0e5362035c06b00c616242c583c30a1a144428284fd036e1004175830f011608d4a0482d50bf2031c214808f0242057426285a9107a0afc7688e5b1c7200a42d987710ea2036c34384e4857f144403184010a0a1434175870e81a71c3c76d408f89de13b4069877d2746023c15f880a846b1434035823500c6100427e9161104908d60db85110a0a1434031830f05d6162c1e18235024e0b8c59f851685c708d417185050a22143403182eb036e049c045830f080202bc7f781b9082e044476d42e380c61414288850d05d6100438785ce846b0b8c0db85110a0a1434031830f05d610042c4858b078608d459f808f02ae13bc821815d0222340211ac0630b1616240db82e3011619fc288811f0322055c27782e7046a0bc2171c50d00d604bc3ac806b066d0b560159409054101ae0db8135036e0f0c33f808b05aa14440db82e301f201aa171c1b705c6022c1b18511078603e42c881b907590d8e03183f500c606dc1d583c306c607b41c780ad082d0e3e28887b086c706dc045867f06050b8e1fa806285ab0c0c0f6420d8c26083427a8d64858f3b5476b860b1d210ace264917e855b15a4156429f858a4894629877680e301c41cd429989421b9471d841a84d70d8c00a4117881e005203ac22323b1009e0df85350ff1004e0958013005a4f8408b94a309ce009c31d870e804f04ac08b801300be528c2738357005a01640df8155004e05bc03a819f1df61ba209cc19d0ad101d62f184b70531004e1718012809b0374070912a802704e452a812b0026088414f4013827229542ee811700e604ac15980dd0442038411281bf036e004c2c6807503ae077c0268d4b04d60b1c2758278858f0fb4912869f23620bac18794e8856744fc09c426b8e1a097c1f642558c76044209ccd470566098409580e104d60374072804104aa29542ee8073027a423426e85eb0936013c21f81db073e114c0aa81b707a6086c3f582c7056204e4176879c858f09841c78432856704ac07080dd14aa01cc1cf8d430256098407080dd04aa29542ee81db02aa191415982c709aa353c16a841285c704ac07080dd14aa01cc89542d58256039407083d328ba0fd421b821b044e01cc232866105d60b8ca36863b1a8e0b5474d446588ca11d4990443784aa295414fc1db036d09566a38a55022e01cc0958437036e086c2198255053e07942b4801b095e0f3437492ae886f04ac52a8555009e0a7c10d87ac853f295402782550866351a08bc12b1146130c08a81170bb6089c14f833b020e191409581170bb6228c26182270676041c14f8073054204f441641179146045408b8073027a04ac0df841f0ffa10dc2b48645105b011427394a3167e105c36c860108ad19160398a55073e105c322482783ae2952412c2790f211a2e3458230820b1c3c08286e4904713bc0ab481f802227d240dc6fb0dd1206623382d12981205e31481aa901b0ac4374468b848208ba177c2ef0d163d12405c111201d200e2578c2885eb137c089845100360bd2400c0c919ca09f466947fd826a080c0df47f9837e4a240db47f185222df23f4c0d502651f9e0d883b68faf198c3c387b704711f46448822e8f9f45bc892432386460052350c4df0d65176635084af0d650fbe1f785d90fb244923e4c1df03a606da001c1630006003402783348f870f4c10181108f6f08243d547b181f217e2180cfd303063d320ddc1bb06010a2e0dd828a8837))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c19d81f70aae1c346a58d570f41063e0c481d51a9203246a54189802601bc02e940700560c0a02ec19700ba46c40c4942f031e22bc0df418f832e01740c4942f2362063c45781b6831306240c08e54831f1e0c00940c984f6119202ec193092a113c02e81a1013e090c0c7405d889e12540c983c3002606a404f81e3048616d423880c900b90f0e2278495092e0f0c0aa44978352293a227c197092a113c24b81891cc20a0c2498e5c892f3a9400981a91cfd125610a8192889f39940c48eba832f064c74981971cbe06147248215032e3a4c72f81851c92124c9a941978326065c10a8e8b03263a1c227827b04863a320cbce8b0326065c13c444f9d0e3a2c0c7827b03aa3a320cbc23d04863a1c13d844e8327065c0c984951a85065e0cb8c371d62062473141979d26065c744449583261bc424a8e8b1ce6125c13e8e8c892f00bc0248b351ce63a4c0f081e31c223a5c33688131d221e041a687350faa3a3c28e84970a3e004a24bce970b0a3a4c2a28e950c4e414c2ef8e9b0d9a1b9c37444958de2124e0d4801283271bc424981931a8e00bc0c4941b1cc5124e3788eb1030e35443f98e6a80bb017428f81ef83de126a238c09f03c24d4c0c7824302f2124c1418e1708e2293c24a8c3b016e3ae2238ceab03263aea0c7c09f03c211c40c78e170506383a0c7c471013e16d49a98a4f280e063c73f8eba831f064c0c784971cee0a0c7554497a80e078c24b849d0506306c75e805d0cda3ae224ece4701923a0428f805d0c1e126e3258000892f125c0598dde892f0a0c24ac0b31bc911c604f93531cea07847098471182e30546a28049280e12cc7528ea70cda064c751805d1d39124e0098487280a3512243c16302ee1ec2238c0b31bc511966a2804913ea004a229c1bf0b8e19da227cec31c9e063c7464249849608f41218249183e113c5fc8c1b04f63052227cc1d04f6305a225c48b03ee09bc89287cf0fba1f9414a91450e9e429434d80e9127900660fb826f08063cf449387cf0fca03a414a874f00324bda222c4c1027a1f840ab443f895a283216bc07d0116021419582d6886f0c8c1be9040802b0d7402f801488631364921441b864a541220cc1b3025510561b783f4882716b43a488070d361e9404a85d30ba9103e26f840d82ae04ba204c42502560fb6089815687b717cc00043d787a6000215ac2b500010d7e09a817085c30804000413b8f321e6c8a2874b020204ec06242bf8cce0b342258c0e851b0df4191835c846f1d7c212414981aa198c3db40f386460f6a055c1fd05c1024608984df093d0006000809106be052407980ab01e2099411b83e9291d08de07980ab0122000435d8b3a817709bc05d82cd012a0a5497b40f381e6052426f835f000202441f486b30c06259c0ca94c712b505260798113046e109411b809106be000414689610cd22474375920512ce07d426b82610cc60afc0a4895a851b0a345a5809109960d7c5c78001298e2e2a146c09100020a34079811306e6105c07c82f30fc20f5c048848b06be0444000808b02da1f2414887f10db63c6c80183fd18cd0f5e11b835f0222000471f829106be044411b809101e6122c08980011696135c9c38e410fba105c8a2930901560dce05787e0846f0dcc11b81230122122c000816102ca258404b859b0fe10dce07280dd01c203540798113012200041eb85c306e50f5e048848b01e6044c0008b75208a1f748a2930906e70bcc055423781e6044c22780f30226330c1af8111000202440ca8373091647b43ee914507ae035407080dd261202ac07e8a09072e24fc4b0823712b50f5e1af811106e603cc0898cc301220654000812f095a0fb450480e908ee03f41eb80ab07be09942af43ed815e03ca1b9c091082e3b6c1fe83f1165d0d7e048837307e20ff4079835f01de0fb48b88b2e87db137435980f286e70004079835f0ac20254048878922490d7e055809109160004159c29704ca03c40fb8a04837b00546b5835e827701f43f44001800203cc0898135084a0c7406a848701221ffc159866305ee11243818237095503de1b9865081e706f407b809102761c0c25594470fb2426c6fb80f702761c3c07983ed1c521c821fac32307ad0fb60de810f012203dc09d8703099a1a5209dc0f702762e2c82e81bc87d7134c92540d1823e0342073c4ad01cd0f8e0b2849c8787070441342b388fe0aca1d5c4dd09350e7e1008fe6865b1b242fa4087810e0cb2165c65705950e6e24b873a865f0cbc20c4393865e1252189c32f06250c661978318862b0cbc18a4365865e15e200ac36500290d761ae801486bf0d7c00a4391881200521bec40d00290d2e1a58014869b0d3400a4305860a0052184c30900290d3e1a78014868b0d1400a43418682005219fc33f00290cf619e801486b715b400a430b86160052183c30700290d662b78014868f0d1c00a435786b600521aac35500290d0e1a1801486a70d4c00a435186b200521a4c34900290ca61ab8014864f0d4400a432589260052186c32700290b4e192801484c708041c942118d32084204cc5fb013100fe022803e827706f414881f7027506f607b89eb07d6055c3878390829b07dc2df40f3812206f4079814d04c621a443684f913d9098e0a681bd29ee0242079c091037a133407983eb222a10c2079c1bd0122) (ReplayFast.packedGroup 6 0x1e4026847908ee11b423380f7005a06741bb40f78ad6105c31d81bf007219441bb408d809a03ec07e80cb08da13bc04681670ad215641d540cf819e09ec126408d811a013407d82c701ee15a2126ce311bfd033e7128f7f016637ca046c0f7022602340a7824d019e013407d8568849b013423c847708da119c07b80e104020ddc301870e811b01340a18421011903761f984071519013644692f701c2037412780dd01c20b94446812325ee013412692f7038a0d1c04b80778dae1c3a026c0dd01c20b94446812502464bdc18d8077009a05840b28096809b013497b407780ee0d1e0b0912a80ef0714057912b0e1e180c20b811309de0b6c20081b9100201dc262431b81ba0384446824d25ed0bfe0dc841707590b261648fbc85cb038497b848f058f059c0b28c75058e0b2613e827b1ebd0b1e0b381651f7a31d214ec00109ae101c48c42599fbe3f6c3038fe0849f0804126c0cf225508fe7ea823f1fae3e120afc62f02bd09260d281af05b5090e3dd86d083db07149f092450b95078e25684bf0dc5063e0ee806283130a746dc418787660b220c0c6250a720e94187916481a70f3c32480008163248c1fe89528037006c02e409987f2100c395401b85c207d40338405080e0fcc1ff801b12321cac59680990da6174c05881af010a022c72d81d3039a0db473889c3030618048738b468163074c293409980ce10141ff840707e6006c5968323036604f4964852680373afc033813509ba123409e852700360ed40e28d591d0a01141a0827d01624c3c76340679db606040c48e7d00ba353c0c7876d21b2019c93981cd115e3b5c095881329a2386a033c1e31d5e063c3b9831b00ba07d40c380671d92060473e8eb906ca026476c870f120209f42df80d283c7063c3b690d900ba06040c48e531cfa060c73481cd1dae072c4098e1a8133060475c82190131063e0c48e5300ce16cc76440d38312394c0338ec90a5600a475c86cd0edd019e0c4818101a6019c0c6c063075e06da033c0d3026a019c3bf874101a60dec0c48e53030239f42a48de680cf034c0c08e7d1d72019c1d78de700ca066c2c2827d031a3b5a033c0671da9034e0698edf1a9d019e0c08e7d1d72500c033827d1c36073c76040d380ba06240c0818f012e034c88286bd1a9d034e0c4818104020b6c069418f840206cc76a80011da6181c76b81811cfa3ae40e8827d1d81062602e81af031106360e88ec08313060475c812b043602620c0c1810199061e100805c819b03346f38eb91ca601740d381c7038208040e18ed51dae39a40008ec10afe181c13d8d4f1da63a8c0c381831d5d061e75c821906ca3b641a986cf1c323b220c0c1a300b903360d2805c816f1c3c37284df2111026673e82831d45017604c818700c60604066800100ba02dc40b8b6f058e381c74b86171dc5061e066800103f6061c0c0802b00ba14b40668c1318222dbc748818906ae20e42b94189819a1014000418780ba0604066818706ca02647398de100ca01741a983511d1e3a441c28189279231a474b41898046026473980652175061e06681928303033400081fb1a85033604c806b019a35042a58d491a8634fc0c38d47042a0a0c6a240cd813201ac02e80b70c6a18a40aa924503d902de0358eed01323afc74280cd042a24ea04cc06b00ba02dc2a581a914aa350c0d08d530302077c6aa860b013200020c0cd191a8602e46a740b780ba51e4249805d031a15ec05b8e491d2206041b283531d1e00a429585b30ee60c6c17f8571070a1e0c6f0418180ba39242bd86050c6a18a474a8e970afe06041bd8edf0ae1060602e8c6b005205d474740b780ba063424981890af60604729818f000218d431481bf0d22395c72c857f016e3b7c7288523070651fc3fa87d30bc20efc0fb84d4816f01bc05b8e0d008a2cd41a3947305ca02c20c7c6110c2e39646348e56831b124c0358eec8313124c0358eed00d601740c4857b1cd1062602e806b1cbe062431a8c6900021844737418980ba124c0c4806b1cc639146058c091cbe05940df86911cda01bc30b80010c5239bc2bf827905a2153c9cb85751ccd062603581891cbe06347224189830e060c72440cd80d6223a064c81d166901ae02487f300d6075c0f08d491a8209f46a5406b80ba145c0358193013319046ac406b80ba01242a8809900d6384452a85170a3e06a440a8e951ce63a3c2c180670a46500c3c087350192168430283d881933a2c02e86cf1d363a643208bc280d701742a881d700d6514a04cce8b009201742a8940700d606a4a4381d501323a3410780c880d73a2c739935304fa0934746404980d6350c02480cd13ea06da066c06b00ba350c0c4940703ae033427341898aa230ec0c7406b80ba06240f182490a2e501c035823d0486027a035c05d0aa20624031852d02c6078c124851700d60a3ca03824f041e11c2127ce77031a391a124c05d0312018c296855102c60784a29809f00d608f41278c71051d078e02e818900c6065e31b819383f600020c7c45306a103360bb8163033e07640ea806f03ae00ac21e82d100ba15440b180cd0a5e19d41768d63031e0962066c0cd166a063e1ab8347049106260c4801300de0174045818f0606501a0c7cd3d031a351a0c4c01300ba075c2a881d50f8a06240c7823d03b205fc00782190ab2)) (q (ReplayFast.packedGroup 6 0x11dc97b811b09860a8401d8311006211d438680ff0b621b9419040ff88861c3c07f411b82ae04c208cc03706bd043601b8135062903fe1b2838e81f71cf405cc2930001020e1ee8416809b11ec26286ff0099011e15e8110807b0df40004017802e436c29f803d02e20c94a82867d107a0c3c02082c502c2020c08980470862147c0d785f9010a03ec18683770172038407f86e90df618ca07fc0d30c9a518a070d07d0aa60a3a05cc01721b614fc01e8171064a020c16281612a0a011c08984310bf20c34042837701f606bc28f80e50cfa08741878815246a02e497b80571036094c2fb80d2817305840864083802e436c0ab9105035e0172023c227043a046200bc135008e020c0d881a3007a14fc41e87af0a7e00f441e8041058a05840728319017220443af83ab02620ab40ab830d002e05142be40b98a7e00f407283190436089c110883d02c2045c19e8105019e073c0e48087055a015c07f80fb0866055c6a34083826a011c01e853f0026055c089831d084a0c641138033028e0aa427883a5022e0412023c53f07620d341a98041058a0c9c01e8059103a011420a8083008e08da041c16103620f4c208820300020ac438785630525011e1d8834d007a0164022804700820b14193881d001a0d4c182941b0a7e05841108227043620f405c881107721d7c3718371027a203414f8157051610cc04193711f6902e60d881a107a6080c66e81b500261c3c1648433056e055a041c3e3221207ba038cd9d00e200840d18d7d0506364c0388021035e34840d88da7034635f42c180b91b56367436780650c7e368429080830b4a0dec86d821b1f9d020e03880210362369c0d18d7d035e34840328730803f01c401081af1a4206c46d381a31afa160c05c8dab1b3a1b3c032863f1b421484302828320a6364c3fd821b0e8234e400f808306f6096a010c0710402367405c8dab1abe14a4038800101c2369c367811b1b5215fc30386091b4a368c0928d7d034a3484010816b0eea1cd42d2837b0cde258c1a54125800203846d3811b1b5218246d186071b4a02e46d58d9d1abe01c40fa8bad1762066404b807d102a36842d9876d025243641c4837f102602fc14482870e96129a08dc0710286367403881c7024903866ce80b91b56357c2948071034e06cc6be8d21004205ac3b690d9023604e4070411b80e2069c6be8d5f017236ac29481b31a4200840b5876d21b2019403881d3033616146d440b980e202e431e8dac81ef191c00040b9832601c46ce80b90346053c6be40b99b4e02e46d28d5f01ee35f416d8dad0236181c6d48071027236720a1c1d11b3d046e05c8da50a361b34038800120a6191c3fb81812156257c0ac8d3881ef369c6d68d5f00e20694690802101ee181432386311b4636a41c3857f18d503de05c8da500e2000430381c71b5102e60388dad0c861b646d380f71abe14940cb8da302be368405c876d0eea436439a8143034a046c3378da90afe0cda0a1c0711b3a35f40a180e104fa073c6cf419780e236b43218da7000236743048da90f1a046c0928d9e82bf0d941a540f7800201c45ce81a3035634846be83651b5217fc3048da10696368a05cc5b31abd01c66c3815f00e236a405c8da3032e369c30580f70001065e6c3815f0172065c6d1415d84061c3a05cc15f00e236a46c38611000205741e580b900c6075c38340b982be01c46d48da71b0e184405c8d21035235f46c38d9d03ee079c6d5814f843a053a0f3c5210d9e19c4829415f9b0e057c6d180b90796348410686f30a3e07940f741819b4636946d0833104ad057e6d28d87041a079c12680010342183c6be851f1b5236b46908181016601946d08d310a3a0f440af841706f642da0f3c20d1b4a1bcc6c381f71b4e18540008d9d1b5a18bc6d481e70ce213da0f3cda71b3a1b3c6d58d9d043a364c141827b03ce35f2126c63b1b59079e0ea8d9e82bb18d46d641439b3a35f4038813983a2050a094cd9d0ee61dd43a087350a9234840d98da70d9e241a08dc1c700e3351c094811b027201c45d98baf02ba048c37582cb0461053e1418d92827304a46ce81a91afa36b409c86fd028709f46cf4139823618ac3728dac8237046c6d141299b0e3484094815503be0932094c139029e34c40ef81430902079c094424d816634c20c9c6d91b59053e6c380b31a41050e311813907a20bfa09ccd871a4202e46d141299b3e36740d0812584fa35f208dcd870236188c0c9411b9b0e369c30b80010c5236b207bc6411b5903866988d7d102636a2026c65b0b2900ce026801702ca03ec09c4017806603840468017009a319417381610b4603d68b886e4811b005c02680fb058e0b746328568802f005c100808c819f0b2463a408d811a013407d824c8067048c16e8167013d005e065808d009a11b408984ef019e048c01982dd0252046c0b085110a2a480c0f5801701ea17c436540178a22005c1bc850b06ce19a2067c0cb011a013407d81b70072033c20b80f70286004a07bc0f7036d033e06581b702aa00e402680fb0026050c10d80cf0c7603de02c84f0819f0b2428c40cb809a03ec2aa816505ba023403c804d01f603f4065846d022613bc0a78125098a156407b80cf040206e420b810b1b95033e067851881ef013404680fb01ee0804126c10b05fd03de0b282dd011a) (q (ReplayFast.packedGroup 6 0x840e78003011a02d400d408d808a00840e7803b038a080409c8157011a02bc0a08425037104e602282010042073c05a403b808a00840e7820101ba04e401d80b5a60e0a6201dc003008a00840e281cf016a0374100800101ea06cc0ab8033007504e60228021038a073c1008001000614dc29880f481bb011401081c5039e000c07540b58006019a02acf271ea6061481240218006008407d8021008a08040008003080a0fcc20380f30e32273c3b08b5a8043008401b8045040200040fa80032416015420283f3080e03cc38c92f7052a0af42688b5e80ab00dc01080590042011400b80030402032401b8175001a004432c82bd001e15dc13c800106020bbc02a81110bcd008606480450402000c06e8021016a07cc09c82bd00ce13bc2988003028a15cc3728d011ff104e600180fb82ae019a05ac003004203742988037008a08040b2819f033a070c0d2865902ae177476d86530dc9008601080dd0a6200dc02282010002000c00b840507fe0fcc20380f3165a20f409a83b90ebe025c21f80ff038600ca010c0dd0192011410080010006005c0d981a701f610141ff83f3080e03cc59682db004234dc6958d2d2206060c6984021816a09c401091031a4d03ee00183ac81bb032402282010006005c06e81a7075a000420283ff07e6101c0798b2d0e3218b416d829116b9037606480450402000400180170555032602281cb0006080400080c9080a03cc0e081c9006e037407d817702c60a841818087010a10c421640fb808a070401b80170a6e025c042830281bb506c0018001080e0fcc0dc871901ba04d414b818881eb3fcc805827d1ee63dc43038f7481d7187c04940c9806e000ca0d83ac809309e466b4037808a000c1008037000100ee0898048806f00ec0188037075a101418481f9064610fc1ea40458006005c0ac8045006205445ec404582b2005c1718045019205e40758279041903ae0ac8045002e0b8c064817b00b1032628580030272005c9f38bd90daa3d0c23580eb0ab6032416940eb8d3e09e202ac20300bd01160ac801700aa1b5413c801702b201545ec800302720b8c075842702be06dc07a81f1008a084207ac01702b21b545ec93e7000607bc09c82b901f610b40b880f482bf005c0ac86d517b24f9c00181ef02720ebc1de878302e207ac07ac32506820912075c28f00e6491496a4055800605640f78139002e0b8c0b1828f00aa11d434c9453280a20a42b54055802e000c0ac80f5008204e41718163051e000421381ef02720b5414981d50e1e1b9407581b70cf235b4a3291390876015207ac00302b207bc1e98139085a05c4192801705c6058c07a828e82b3000c09c801705c6057c0ac8edf085a05c421181810316058c147818d031e11cc49788191e7206740d68062831f108c020877a831b0bb432e865504f208aa0c5c573067e0d3c00b82e327e635ec1e085fb00c60a3c0dd819d031611ec40686551ada1b8a0c5c2d1086609e400f418182be000c09c815902e23b7c00b850b0aa20d6c6bd80010dca0a6437b940104f210cc77983350c22361a0acc01702b21a241b24159802e000c09c81590d1215ca0acc35305be005c0c68003027215441ad8d7b00021b940ac829882bf000c09c8017001200dc0188151037e057c6bd8635053105ae1ad800082b30ae40ac8279086608fa0a1c2b10ab6050a05cc64f0171057e0018017037e06dc0acc78303b615aa0a8c037006206dc0eb856a81f71f0c07d41438562140209cc5370a6207ba092c1d1031d04868db8132823744141f684308233161c93f410d89b2046a07fc157211903d633e950481d7018c1de81b6811f00040ab87e106ee023c13c843304b1012609984df0e1d000e02480eb06960d3400b800302ae03fa024c01701d60d2c1a6800317b20e3c323810d0092071c09c80f5082d04360e280af0272105a024c0eb06960d3400b800317b20e3c3238049057a1b92024c0eb06960d3400b800317b20e3c323833d03e6221c0b2819d01ea105c184801d05ce015a001c04901d60cf40b1810d0402072c0e681c10392046444381430226105c00183dd0bf212b40994119821a03ac19e81c1039a072c10080490286105c1ee84ad09821032086c0eb06960d3400b8121002e03ac1a4834d067a0d2c230820d17f209e2024c04902320434075834b067a0d3400b8125039607340e081c90286257c20b83dd097e04f40d9833b0e1e09a410b80ce8287005c09cc135074a025a092c119021a03ac1a5834d002e004c106848704f1012608c810d002e0804024412197362e9208cc10d01d60d2c00b834d01fd0436075834b069a005c086818b02ae00cc15b8278821b048c08e803b002e04340df843105d504360e4812881ff3aa46a840eb81fe049409c80eb002e043418982cf037d03ae09c8125276a03fc00b80eb028600dc04288150232140c16780630242054405791710b56048c86184630dd2078c9604151806e17cc0a781571985053e26081150815050e09c8125276a03fc00b81bf0a6e18ec0b8803100760aa409580af02ad03ae26c8139024a03fc00b853b087204640b8815118ba171c075863b0552075c5ec4139840203fa094c03302ad049607f801704020e9a07fc017065e258c1b78135074a0e8c1d3809702ca07040e181c5038e067c10494a724ee) (ReplayFast.packedGroup 6 0xa441708d888337066c00080d504e606aa05dc273017603540808199228a1e640ce81ad21c62a1454a41ad800209cc05d80d5035704043aa910f03322cdc01982bd18c22e220cec00104e602ec06a81010eaa443c0cc819b166e00cc14a82bb23fa2e220cdc27301aa04048a28799033600cc14a9184817702ec0ce80010ece1a4c139946f092206ac00381a305662a520d5c0010d26068c5b840bb833a02ec07481f717562e24003c561248a001a074c273154203c4637868f192e0a5c3eb8754817700040ce80bb03461a4a05dc00104e612440ca91ed0fba1f2c8a28d8d245203a43f2874f0f3e1f648878f69033a10bc1538c6108960ff41f881f701761e2c599807d087e05e2003c00727c1068e1fe844a833b00041398157025601f40ce8b37032a08ec0d0c1a1139106760008157025601f4139819d23761f743e591451b1a116c9438693034307dc279419d80021d9c103419b800206648718206833300041204197824e11420c9d3b5064904b617086908027000409687e50e9e02f4061807d03ea004a0c5c6b7212a438423f871080a3000426c842309de1a7415d86970ac2014401993c112e24d8c2ce417f85c201720b1c0010f1504d600084cd09961bba094c3db0029013e13f90768093058c027817f03ca078415783cc808b00bc33940378e3a1f8c393402f80021cac03084a8805b137c16086e0800f001c017802d27820324024400987620164186835c800300dc09a8009000213740ab8045027a0ed400b81290f92528c29381c701d504a600a8017026a07440ee81b6808b005401b81350012055c26e813d076900de0228015002e062c01b848d0252063c1eb8124808b062c09a803700120edc1eb8045057a00cc6b0418b8316044c3f08135001210cc13c845c83230ec419385e2825304d40948408831f1bf4022418d84de01c20c5c113091a01dc212414780ee055a000c001006e0d8a000c2e1001204d40004077828e00ca01bc203001200dc124854700ee025c0c4c1c7002900de1018009026a00da004c135001100ee7388e5b030a3b82000c03b0001023e302808e8307181499f40838c0a020a00fc01f000102de30280b6830318144b1417b8c0a105a0bcc437000105de302829c82eb18141b2417186b200020b4c28d0001009e3028026820b1814082406d8c0a01b20afc2a50001057630286be8017002c000405b8c0a016a0acc6050cd10556302861882a3144c000414f8c0a0fa20a1c41f000105061318000820f041c000413f8c0a1e3a09cc60521b90476302878c822f181425041118c0a4352086c60529d103fe302927481b7179400040cba7fe0002064d433000102d63029306816718148fa40a78c0a3452049c6051a1502361cf8000810f1814904407b8c820002039c62f000101962f88000809b17bc00040478bda0002022c605022100e630286e4804710cc03840098006019400494ef0362004a004c0030812019403d8023022e055c01981910e1e00245f28bf703fe0232004c023009a01942048157104604740198145032201141948345000601ec15e847b001205541d4865b0bf9002601181170012013403284090072055c411811d006605140c88087008a0ca41a28351036207240e8808e808b000c08b800106f6011c1548bcb0362374c0228dd103a201ca022c34306aa14cc022847a80e7181c28d8f7b203a18e47044047800601ec08b804680cb013403984090046029c04b809302ae00cc03280c91ad1019608b800306f60d443878f1f1bd63bf479480650a3a42da049c023022e01cc053870f1cb5013600180930812008c08b84dd0006055c411811d006605140c881c3057a077402681bf00f60444154835101a501ee1138448809b080c026407380e6055c0598169090201cc0b480a700f501ce0b48409004602d40398096816b123420480330322051408984ef02d2029c01184dd016a01361cc81a7009a032615e8254816b10240198169038606fa053c40900460e4408b80030406115416d90af01fe1b9415e80ca809b0aa41948345014e0132059c003012753bc0d3801280f7055c001809300f63b42049c02306f6024a039c16905b60dec277811300660af403980938a56534a039c255000633e47f68f6f07520a0c2fe865f1f7d0026008800900b2180c039807b02ca361404981670506366a053cbe517ee02360598ca280470ec40118d59011a1374001832f06de05741dd402389ba000c046832f06de0eec10181570226109401981470046095437b86fd15fd008e0ab8113084a00cc0a384dd00060234197836f07760dec15481b1034e35a46938d851b82008c2a4852b274a1cfa046c00307a653bc0ab800307a6036c10081bf29de1ea40198147057a0ec415486e9044e46a203bc0170fcd00de01b83b6808b15342b9403b8b1e0f4c01bc017037d00861d883ac802b011401080c9006e08040008003002e00ec20280150a6e14c418381b9015a01641554015800601141008001007610141ff8407004200dc046807703720a74216872b014e02bc191814f064a043400a81b3168a0a447f94077811a000c0228201000200ec20283f3080e00840e281cf019200dc00b813505b6025c1ce8411027e24b42358077028604449f0838e80ef20f400b846f061a0d04150838f00ee1312046c0450402)))) (q (q (ReplayFast.packedGroup 6 0x11423e8325022604cc03e83a102521c62005c00f003204d4005803d09b201347b4912f054d00f6028800f001600f400c848b026a47b43ee803f04c208c406a8046807f000400c8099007d0146000800f001600f400c8099026a005c1f0804d007f157c15380f1007e1cba026c03d0865011e0009145091600644218103020203c43d1803f85f21c5201ec001007a002c00c809900420ec49da930d02ae011c0af8a10807b0004170800b00320264245800f026a47b43f2874f019200b42b0808d02ae01aa016c095017a01f42ee81472781002e0008019001e002c01e84d507fa05e425f802d0f0a1cba01ec48b0032003c09a91ed0fba45143e5802d007a142401f84fa807b0b840058065007a0af463e800f0bb100fe00780190ea619ac20d8714807b00b4005848b0032003c09a91ed0fb2426c0ab8067007a00fc06585c924661c6a01fc15700ce03dc02e402389160064011402d891600640078023826a1f02005c00b09160064007813523da1f6c3ec910f0836008c01687570e2a000435a80190e5e138c28487a7234209fc2de402d801e122c00c813523da1f648879151003200b438b402380321aa48a8875280170b84005815700b9002e01f841b056e00cc9028019001e04d4005869f0d3203e40a0868a8017000408987e1012a006498684d5091647b43ec87bd009a1ccc393942500161164011404d8002044c3f0809500324c3426a848b23da1f748a287cb0fb21ef4026817300021c948538692809b000400c930d09aa1164953403f8002122c00c800f026a47b43ec87bd0dde0ff40238113261a1f84382809506d600fa023c00f00321aa4245813523da1f6484d920f0b7500fe1e384590dea000400c86ef07fa04d4953402d8032003c354848b026a47b43ee87cb2092143a011c2610abd004e0b8816b051d003e000810706761b0c36e84df00320b842fd801304a2003c0168170801f0004170800f020e1b7400c803f07b601cc26a80210046095c1878143045e018c09180cc8047000408382e10bf60cec36184df0026094402f8022807f041c17085fb06761b0c26f801304a20054011c16f0a81004e08391dd03c60b8402386dd007e126c0098015001e0cec25a84bb09be0ad401183290d2244cc0268059026608bc0d49408809b4c4c023801901aa042c029869f086606641b091eb0791008e169826b0a7a09e4011401380020f7c08382e10bf600649da83390412025405780ad02ae103c02280df002500fe000801902d600b603d80990041003e007802d000209840b384df0032241401f804b032a445435982750d49012e00c8275095100fe15a801904ea143a016c00f020e137c8ee803f005a04c201fc001007e01c40078167020e47740458085248a241402587e1081d012e00c80d502460db40cc8044807f003c0b3810709be477410b86b3081d003e083833b0d86137c8ee821308a2003c04e8059007d00b6099815700ee1f8200cc17f02ae044c00c84df056a00b413c80fd00960a5414d803302a6058c099809500fa07dc42289570d65012e0168261009602540bf81570226006426f8077026601f40fb900c809705fc0ab802d106a09e201ac00101ca1a0c3e8402d85c2006426f817f02ae041c2fd86b3005a05fc0ab8033052a0354219814c805b000400c802d061e041c26f817f02ae044c22886cd026606a401a81f7031a3e247c18f55248a506c29190531c3e3cc4a4487f4806b05fc0ab801909be041c2fd86b3086500b600c81070bf605fc0a1812304621a0401a831f005900d60a18123020e17ec26f81570226114401a85f900b203e401fc433003d00d628284df022611440a180850452003c1188cd7056e05f200cc0bb00321ba401a801b1422000c0cd40358176046c042808b00321ba40208035009a09e401f82e1090e35ea01fc15709b2108c01f83b1103e01640258659064a0912026c0350176055c0d184d90dd61acc05d811b0116068c66b800f00b2063201ac0010176136403a801708820c941d8818c8033000405d80350346046c0bf81570522022c00c8953170a03a407c8561000e014402683ad072e064a00cc0010176046c01a817f01160a440ab807d03ee13b4211844b003213cc05883f1064a2ccc9e3844100a205e41ba82b10322067201ac001034606ac71f80bb035a224478d8025023613640fb8db71f2a00fc45781a5036638bc7a48f67292a00d20d6c0bb023606ac75f811f032e0a2c07c815703461bac2bb41ab84de06ac17081f71f0106ae05d86e909b209e40d586c502ad06ae13c86e90346200c06441a381ca02ea0d0c003276a066e1928440817700040d580010336068405d8b4e8343068c0d041ab8342066c05d848b032a47b43ec909b225a27ba0d0c19b01762e120cdc19b03ee03c41329313052e28120cdc0011ae202ec0cd826f153e2a1c11d81a31331066e14880bb262653fc0fb94fb0f32451485280ed13c60b847ca8d89000e1ba205dc0bb0336067613c818c8337000405d8491033a06840cd8b4503ee2eac5c48561012a013434d8235075a1d1c3a484590f7a25d4a09803d16b901360008b4507ce0fe45ae804d04ba05e20cdc001033606840f48195298e176400081a307350686000819d03360bf40ca800109220bf48f687d92136055c095807d225a06820cec0bb03ee) (q (ReplayFast.packedGroup 6 0x22400340f7822e001a077c00700020442076c001021a001a03cc00100f103a665f800681c3001c00080fe81bf4b2c00340b5816a001a06dc00118b902ce00380010165029e00080a7000d0366000929681270004049800681af00048b440d399d6001a043c087000d033606b80068197329400340c9800e00049dd40bd9942001a05dc333000d02e62b28006816307ec00340ada07a001a04cc1fd000d024630a8006811b182c003407b8b3e001a03ac0011782001a039c0010e7501c60008b4280d7000439c406980021cda032c0010e65018e000872e80bf0004395405d87ca001a029c3f7000d01461fd8006809b0ffc003404b880e001a024c61d000d011e00086ee807f1884003402d800200b40238a87007e41744c84047800e00040bd804709220064024804b041616b43ee404b800e00040fe9491138501260008007261a05ea023c00100322d0c2cb930d138d00e601c8006805b000400381fd0032019c016878b02ae00fc15d80ef0066011c5a18091169d011e003841302ad00fe000800703fa2a2445b8a83150e09cc5618295007300cc048402d800200640168a8319da2a1a016c01900ce055c003800103fa00b400381fd008e288200cc007000200e400c81f922e2055a01ec00108be119c0ab81131b8500e6003800107fe101c39581fd15f200b65d58b42804700e40034019800e0f7c00d8039000e00041ff840707be1cac0fe817703f2006c00982f5138600045a1872b0dda043c1338a8280270d8c003400f800e54143418362800f001c0ab817e80170c945e74007800e002c3318019001e41143ee87cb228a004c01184fb0de9008e003800f208a1f743e591450026008c01f800b0cc61264016803d0fb643e426486b70da20e340248561012a0362024c0070032002c331800f085641143ed802d0316107435b84e30fb2132424c90f90da20dfc3c9827f071a1f743e591450026008c01f80f90ffe03540f481130dd20adc179924f032e37fa01fc00b0cc6006427d8508805b001c00790450fba45143e5802c807b003c00390450fba45143e583fd0059004e000800f000e006415a80130e520ff402440138002004c2318019007a0f7c0a884d48027001c0058663001e19ec15a849905ee004c01f8049800e002c33187ff01aa006436387630dd6098425e403f801e001c005866309320bdc33d8013007b137c003800f208a1f742648019007a1ae43598508807b45143e58567001500b6000800b0cc6006427d873280270004003801907be026426a83fd064605a439480db0025003e00080070016198c00c800f09aa44943ee87cb228a00b427d8710805b0004003801909aa44943f2874f0016046c07286850cfa1a0c03e8085011600f401f80c503ea000400c800709b2108c26a91250fca1d3c08984ef0b8216a401683ad103e0ec402c8659064a20745e780e110363b7c05c403f8002068201ec0010032135400b8441064a0ec49da8068801f0004003848b0016198c00c800f0e661a4c3418135113d003e003800b0cc6006481d87dd0f96003c08d8711142a4c3438a400f80fa001c81d87e50e9e0ff4265848b0016006405e80c5012a07d4042808b001e041c15a86830bf61c4438b86590d1a0a549aa400f800e0ff403e903b0fca1d3c06280bd012a022c04281f50fba1f2c3ec910f0fb6002c3318019001e0fac2cd85fb0cb20a548b883db261a1ba406987a70aba143c3568756801f002c33180190dea325c9868752800f002c3318019000e12a40228c97001d007e0008f12801f4c341b040078032011400f859b0032003c3ae8007079200f407c812d0aed001e00c84a9007e001c007403f8016198c00c8c9706c1007e00c801f00fa046c389803f0226013406a813309be1c0402480010032046c389872b099e121400586630d6e1b444198d3500960422024c001003e01f400c811b0e2600fc39584cf0e320dac26a800b0cc6116407883610d6e1b4441587bd0091013600080190e56133c242871906d613540058663262a16dc3e3845901e21ef41b08049878e011e04a8834807f000400c872b099e002c33181570ce604ac076943c803f0064022800100321cac38c836b09aa002c331801f0e02134c35b8242803f00643ae800b0cc60ad426f83c909524bf43598360801f0064005866309521244007921506c1003e00c800f0e26006402284d90032011a007c0190952002c331800f0792007c00c8045007e137c023c75d0d6500fe02580010032011400783c90e0200f407e84a90e561a3408984910016198c9738a790b7222e44108295071a0e0c3a587ee807b0064254800b0cc6007e97e8360801f10ac00c84a900160ad4726800f04ea09e400f400f8032011425480fd0576158434e800b04ea01c410c822304be072c02481d70a6a018a005c0010032003c00587010e561d7401e8713007e011c02682bb0ac212a402580070cd617440388dbb1b6a09f413d8d831b32067c0eb8215041e0b840098bd8809b000401f804701fa044c0058019007a1c4c395800f0e020f2402684a900961ba433582770d1a29e445c8295071a054c9228e0a809b002c00c803d0e26003c38084a90dd2175a023c00b0032011201fc00b00320d8401e8713001e1c0438484a8807b039400084d90032003c00587010e56134c22390c305ee) (ReplayFast.packedGroup 6 0x40ec3ec804129d60a8ca5d4041801a132c01f86a501961722008c011001900de0068155009a010401b8066808300340058705007e1c6c3938041052a01342658ee70fba1f2c3ec87870d1e03c41368a150472052445f4041801a044c02684cb1dce1f743e587db0f6a007438f86c109be13b43b48033026601c463b807d01160214048865922560e541b48ce2807f0034005801d007e010438f87050e3201440b1803680830034020805d007e002c02380c700260aec2b0811102aa077c0754047807e0104006805d02c6055a020c00d007e002c00e84830d8e1a84354403f801a00fc017805102dd00fe006800b24a216ec01dc765003a1bb42d74031a73a0032010c00d009a008200ec00d0062132c00e843502621422018c01d005b0d8408b84a8803b003400e81570226013441a8373012a04b438c80b10252503a00ec01d004e003400e800b0e02132c01687ed0ea500b6928800d003a002c02285430b75009e006800b0de9007e006805302b2019a00ec00d000a0074022875d0952044c57d831701160a540a5809505ea034c38c401d801a007498986e70046001426f84cb00a24e1c3ec87db221e1ed4013807d0116039c0338155005a044c0978033052a081400f402d801a454426591150d761a943b285c92436174c07c840a804f00343738051003a4c4c9c387db20ea132c57d88a30256115c88a80d50cc64c542e24011809a05ba006c02700be02b43ec910f002201cc006915100c50036013801100e6017c006811306e61f84035809502990046013805f00960034008804702c6009c031802700be00ae3bc80ac801b009c008804700d2006402f81570056449403380730fb20554360909b28620032015c0270216017a013c0110059007637381388023004414886cd028d004602f84cd02620192006d26b00c5002e36680110016003400982911f950036137800b801612a43668013009a004400e82750019007603d918e801b011408984ef0d9a004c7ec8003001a12a436680130e26024c3358fe28017040400580510d9a004c269801d207644543ec850f213649ac284869d126600aa00ec6b70016014400886cd0026134c03d8ee70fb643e436894eb00f61b3477280e12239003626c800d0035002e01884d300a2009c77387db21f21b3403d86b70da219ac331801302263b9c3ef88090016050400e403189a601440138ee70fb643e4008807b0d9a1adc06686d10cc6160426c80e501ad009e01381010d49009e02886cd0026134c03d811320761f643ed910f21f21adc05e80cd0da2198c0058711003e1c9c0aa80890b9a143c13f82bd201d007e98691710a124544287401d817200fa008c6cd003e1adc004801309a60074013842b0cd612a402891ff08fe1f6c07f80110b02043c63691151dee1424287802b9c521c9a013c2610d9a0024009801f004e00ac389848901fe0074269801104761602015c4d300f60984a8284d901ca0c94029802b008a044c005402b9dce02ec3ee402789521c44a8283e1064a0bdc153401d8d6e134c03d90050da220ac419910f22621d3401380510f7247fc773847d2a0a1c42005c0e500160364814401180f6013413c8113002603e43f08373056e02a40518155058e0074814801102da038411e8054804f426c013836122a20f24015926b0ce500ae8b882bd009a055438c900f19fe013a013c04502261f84058804d2245007e04c82610522441c066401ba6f205641924009801214bc0a88087020e0c9400a844080170564001800a8023403c13d8fc2801b14d4049842301dd002610c8223001209e40098d5902ae044c0068027024e050c359400d856e1f840e280ce80130034004821900221ba434e8278802309e4111800d0012091c067869f0496195423a83b1058e004400f835d02aa006c0e381a5038a11141ee401b81260b1c0138691248a01bc32c8157007500469e384410236136414780db034a164c2c681ee801b09e40098dc701260e4c194801b02ae0064812902901223e940f6883480130104018802b044609e492285e300b2506c10c8469084612e400680110c36024c00f8009024a020a018c031044a3432018c22304f2178c11280310256009c220809303da20d40ab40758a6a01d20bbc1a7016206140ec8f3a82eb026413782be82e745c437441718ba60122060c113003200cc099807d0116021419580c081570a5c0558233003205c48b882bd02aa099413c8fcc82e3045c04c84a5170d01c6089803305ae04ca016c02d015600b408b807082df0554033416b8d8205a60b1815700ce50c40aa41638d82137c07e81130222158415d811d03be058c4004007831e001a090c44d000d03d607a800680030004090408f811e001a0b1c0010306001a041c0070002020a0afc00123c905762d68006816f001c00080b682b300040c0800682ab001c000817a815702ac003415182ea001a0a7c0010379009e0038001004d05361f78006820b0414003406d800201b4003414782ba001a02dc0070002016a0a1c007000205620a0c155000d04fe00082068273053c003413580022cda098d1e3000d029600080a4825b45640034129a4ca001a08ec0011b85045e3ad8006822304fc003410d9586001a085d2ed000d04267508006820f04e40034103823a001a080ce9f000d03fe63980068113))) (q (ReplayFast.packedGroup 6 0x3f415b80010162044c26f92f700660254099807d0211001600380010162006408984df0006011c002807712ae020409d874900620a54060400580062e1c01b8004800f000426f81570162000c0118e9b0136011c75a9247044a1064613400380021b0400c816900060134098802b000e006403d8998800f0af4000802b015a1f943cf87db20ea013427180b1007200cc0b3816511920b1c90286eb006a010c03686630db222f4034828104fe22247ae805900cd000e00084df0162006436084ed000e00240018113010600cc54f88c1025e04cc021849122e20bec045808501822a340aa82e705e219643a387490852338c04a87bd0f9602dc06880791b2a1abc2ae80f4800700240018a9f00c22652001c03f00050026000801902d5001e15c829500062a7c14a800300c20af44ca40038162010401887970f321ed43e591450006285402080f10162020c03289e28007000400c8663010600440ab800300364c4c09f806b009e10bc06a8062800300040ac8020800b1aec00240018026007c00b800d000e0554007800b004a13641858015024a062476d805f012e047c0918009000100960aa80250312025c0af81cd024100960aa8189012e057c02a401f802e001c00585370192037200bc00702aa002c006800f1e4e3fd46818cff03ea405c00b859b0366069c7018f7700b601440298289050e1e4c2d988050eda4bd40244017800e0554005800d001e3c9c80b80291fea340c67f81f5205201bc02e8059007a06947bb861f05120a1c3c98747039202fca4a8f52801f06bc059801700dd0036003800b016205540098fa48017012c01d800a800f001c007800d005e45c412a400d800e000c0078113004a007c191800d002600b403a80af0672070c0e481d107ba025c09e843f02c205b40a28569011e0ca402b400d801e02bc191800f0226054c07e8025006610fc1ee800700060ba4016800d004e071c022827d04f23d82002c1750009020e055800481030574002407f8896001203dc597000901de5d58004801b416400640759bde0032039c10d000901c66e2800480df2efc006406da84e0012035d309000901a6074800480c3018400640678d620032032d0f50009018e663800c80bf425c002405d871a003202dc07f001901661bf800c80a70e04006405187160032027c4cf00190136265800c808f09bc002404585860012021c273000901061328004807f0a5c002403d8712003201dc05d0019002e0058b5c806f0a6c0024031859a0012017c00f015e0c8c08c8075005a06c4053930d104900b6002800d001e02bc0038003026e009400f809906460efc6f887bf1f56388c03f8081023201b403a805b1f663c2461581770eda0f743a2843f014200cc02181d51e75009e00690131bfe0e34803400f800a0034005800706460094007800301320f7c009813520761f943ef874f1012030c04a8157001a001c1ef813d1da20f741c68170801f003c012c005001a002c003807d01320f7c27980c5170a05743a4401f803e0094013800706aa00b41919171261a022c04280f7016a10cc9c78ccd06ed00b604e808b016a15dc13c4027804a009c00383511a4d009e006802d000e0d2c1a88323004a00bc719838d004e374a017c0af003d00b6006807d000e0d2c1a88323012a00946548027823203b2012c173003f004c00383510b9d003e00981571bd1001e00880af000e022c002800d003e00840798007009a02640078fa51c6e39040d781b3034a3c9c8148f77004a52540e68f52801f044c01083f5095a007c09784bf097203cc0038323004e047401e800f02b6053a013c021020603ca00fc00d000e013400f4007800a00340268011000e02647d28021004e03cc1fa843f03a200ca013c0af0021001e0088021000e03cc071802700ee04f2003c0110042001c1fa843f020600ca003c027006601dc57d8006804f044c09984df0025007e0918066803b0a54038400b80160032008c00d009a03ea002c005004e00b401787e3003d0016006801d005e00c4011802700a212249c387d9213600b43f180110646043c09b84a327520a5404a8037020a001401d859324fd00ee0b286c10c021a043294005800a027c196821f081e04ac08a808b02f900de006801d005a009c01787e300a2004425182950062008c36082d9080200ec04f8167006d00ee0b280378c02194a018c00d004e00bc0288489270e1f6c01687e30996043c27484a300ce3afc612828104fa000c3d98e851da20e041bf8de90f063b92017c02f005900760068027005a0184006801d005a002c0188752803b0034008801d0016004c71486a8804f004400e850f006e245c0134037805a00bc0188508805b004400e802d0d4a45c4287402d801a00b400585bb00760034016804500a2132c77387dd0f96122406f85c8805b00448b8800d003a0f242658130802300fc016800d02aa013401f801d0082004428780230eae09b401b4041801a002c0098187006f09e47ec4011801a004415e8033006e40ec3ed87b502260dac265804d007e137c099807d01160214a0a839505ee166c2d38f11020a01043b180390cb202341164041801a198c81d87db0f6a132c1b5804d057a00cc08984df026601f41ca87dd0f9601043a180390122023414286a68083003433183c48023003401b803f0022) (q (ReplayFast.packedGroup 1 0x1400180a501062a8a000c00109be02c400c800500060134015807b000e010c03b8073119e00744ce4007803201ec015800500fe2662002c005000e) (ReplayFast.packedGroup 0 0x50162000400180770d7601c454f40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36928 : (runProg 6 (evenMask 217) (s36928,get4 s36928 0) p36928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h20 h22 h29 h64 h76 h78 h84 h87 h90 h94 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u20 (R u12 (R u8 Z158 8) 12) 20)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36928 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R (R Z7793 u64 64) u94 94),(R u1 Z18 1)⟩,⟨(R u87 Z1231 87),(R Z5450 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2066,Z6214,Z2066,Z2066⟩,⟨(R u87 Z2833 87),(R Z7021 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z260 8),Z4252,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u29 Z1470 29),Z5681,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u43 Z2244 43),Z6444,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2990 90),(R Z7329 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4600,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨Z1755,Z5795,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6670 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3252,(R Z7425 u94 94),Z3252,Z3252⟩⟩,⟨⟨(R u20 Z990 20),(R Z5216 u22 22),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1950,(R Z5864 u112 112),Z1950,Z1950⟩,⟨(R u49 Z2687 49),(R Z6814 u4 4),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3525,(R Z7643 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,Z7833,(R u1 Z41 1)⟩,⟨(R u90 Z1347 90),(R Z5477 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2866 u64 64),(R Z7109 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4355 u22 22),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1582,(R Z5700 u112 112),Z1582,Z1582⟩,⟨(R u45 Z2309 45),Z6488,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3047 u124 124),(R Z7345 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4640 u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u43 Z1801 43),Z5812,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2527 49),(R Z6721 u4 4),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7474,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R Z1093 u93 93),Z5269,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1979,(R Z5978 u4 4),Z1979,Z1979⟩,⟨(R Z2756 u22 22),(R Z6841 u4 4),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3620,Z7674,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1390,(R (R Z5494 u22 22) u112 112),Z1390,Z1390⟩,⟨Z2203,Z6352,Z2203,Z2203⟩,⟨Z2883,(R Z7282 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4494 u112 112),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1625,Z5761,Z1625,Z1625⟩,⟨(R u109 Z2326 109),Z6542,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3134 109),(R Z7371 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z752,Z4680,Z752,Z752⟩,⟨Z1867,(R Z5828 u112 112),Z1867,Z1867⟩,⟨Z2574,(R (R Z6766 u4 4) u16 16),Z2574,Z2574⟩,⟨Z3378,Z7526,Z3378,Z3378⟩⟩,⟨⟨(R u87 Z1175 87),Z5286,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1997,(R Z6007 u4 4),Z1997,Z1997⟩,⟨Z2777,(R (R Z6868 u4 4) u64 64),Z2777,Z2777⟩,⟨Z3684,Z7718,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4231,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1413,Z5664,Z1413,Z1413⟩,⟨(R u107 Z2227 107),Z6404,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,(R Z7309 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4570 u112 112),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1671,Z5778,Z1671,Z1671⟩,⟨Z2382,(R (R Z6598 u64 64) u94 94),Z2382,Z2382⟩,⟨(R Z3208 u94 94),(R (R Z7391 u16 16) u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4714,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,(R Z5847 u124 124),Z1886,Z1886⟩,⟨(R u20 Z2643 20),(R (R Z6784 u4 4) u94 94),(R u20 Z2643 20),(R u20 Z2643 20)⟩,⟨Z3460,(R Z7596 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u87 Z1191 87),(R Z5303 u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2050,Z6082,Z2050,Z2050⟩,⟨(R Z2810 u23 23),(R Z6920 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3762,(R Z7767 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z7803,(R u65 Z22 65)⟩,⟨Z1254,(R Z5464 u22 22),Z1254,Z1254⟩,⟨Z2076,(R Z6238 u16 16),Z2076,Z2076⟩,⟨Z2843,(R Z7035 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z283,(R Z4330 u22 22),Z283,Z283⟩,⟨(R u29 Z1475 29),Z5685,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u43 Z2248 43),Z6454,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,(R Z7333 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4610 u124 124),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨Z1770,(R Z5799 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z6682,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3261,(R Z7433 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u20 Z996 20),(R Z5220 u22 22),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1960,(R Z5868 u112 112),Z1960,Z1960⟩,⟨(R u113 Z2712 113),(R (R Z6820 u4 4) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3575,Z7648,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7839 u64 64),(R u1 Z45 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5482 u22 22),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6296,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2871,(R Z7136 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4359 u22 22) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1591,Z5704,Z1591,Z1591⟩,⟨(R u109 Z2313 109),Z6496,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3074 u64 64),(R (R Z7352 u16 16) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z715 78),Z4648,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u107 Z1827 107),Z5816,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R (R Z6732 u4 4) u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3322,(R Z7482 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z1127,Z5273,Z1127,Z1127⟩,⟨Z1983,(R Z5986 u4 4),Z1983,Z1983⟩,⟨Z2762,(R Z6845 u4 4),Z2762,Z2762⟩,⟨Z3641,Z7679,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4194 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,(R Z5498 u22 22),Z1394,Z1394⟩,⟨(R u43 Z2212 43),Z6364,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2888,(R Z7295 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z414 1),(R Z4502 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5765 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),Z6562,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3145 109),(R Z7377 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z767,Z4692,Z767,Z767⟩,⟨Z1874,(R Z5832 u124 124),Z1874,Z1874⟩,⟨(R u49 Z2588 49),(R (R (R Z6770 u4 4) u16 16) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3394,(R (R Z7538 u64 64) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u87 Z1179 87),Z5290,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,(R Z6022 u4 4),Z2020,Z2020⟩,⟨Z2781,(R Z6872 u4 4),Z2781,Z2781⟩,⟨Z3708,(R Z7737 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4237,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5668,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u107 Z2232 107),Z6412,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2952,(R Z7314 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z512,Z4575,Z512,Z512⟩,⟨(R Z1675 u94 94),(R Z5782 u112 112),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6616,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3232 u64 64),(R (R Z7397 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z883,Z4720,Z883,Z883⟩,⟨Z1890,Z5852,Z1890,Z1890⟩,⟨(R u20 Z2648 20),(R (R Z6792 u4 4) u64 64),(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3465,Z7607,Z3465,Z3465⟩⟩,⟨⟨(R u87 Z1195 87),(R Z5307 u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2054,Z6112,Z2054,Z2054⟩,⟨Z2818,(R (R Z6931 u16 16) u64 64),Z2818,Z2818⟩,⟨Z3767,(R (R Z7775 u64 64) u94 94),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3845,(R Z7811 u64 64),(R u65 Z26 65)⟩,⟨Z1296,(R (R Z5468 u22 22) u112 112),Z1296,Z1296⟩,⟨(R Z2096 u112 112),(R Z6246 u16 16),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2850,(R Z7056 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z293 78),(R Z4340 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1523 29),(R Z5690 u124 124),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6462,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u43 Z3011 43),(R Z7337 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4620,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1776,Z5803,Z1776,Z1776⟩,⟨(R u113 Z2517 113),(R Z6698 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3294,Z7445,Z3294,Z3294⟩⟩,⟨⟨(R u20 Z1004 20),Z5250,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1965,(R Z5872 u124 124),Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R (R Z6828 u4 4) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3602,(R Z7655 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R Z7847 u64 64),(R u65 Z65 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5486 u22 22),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2176,(R Z6314 u94 94),Z2176,Z2176⟩,⟨Z2875,(R Z7151 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R Z348 u72 72),(R Z4368 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1606 87),Z5753,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2317 109),Z6510,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),(R Z7357 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R Z4661 u124 124),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1849,(R Z5820 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z6738 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3326,Z7502,Z3326,Z3326⟩⟩,⟨⟨Z1134,Z5277,Z1134,Z1134⟩,⟨Z1989,(R Z5991 u4 4),Z1989,Z1989⟩,⟨Z2769,(R (R Z6851 u4 4) u94 94),Z2769,Z2769⟩,⟨Z3656,(R Z7686 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4214,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1401,(R (R Z5502 u22 22) u112 112),Z1401,Z1401⟩,⟨(R u43 Z2217 43),Z6374,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2892,(R Z7300 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1656,(R Z5769 u112 112),Z1656,Z1656⟩,⟨(R u45 Z2335 45),(R Z6574 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3179 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z775,(R (R Z4700 u112 112) u124 124),Z775,Z775⟩,⟨Z1878,(R Z5836 u124 124),Z1878,Z1878⟩,⟨(R u113 Z2605 113),(R (R Z6774 u4 4) u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,Z7554,Z3417,Z3417⟩⟩,⟨⟨(R u87 Z1183 87),Z5294,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2032,Z6050,Z2032,Z2032⟩,⟨Z2786,(R (R Z6877 u4 4) u64 64),Z2786,Z2786⟩,⟨Z3735,Z7750,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4241 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1431 20),Z5672,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u107 Z2236 107),Z6422,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2968 u26 26),(R (R Z7319 u16 16) u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4584,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5786 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),Z6634,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3237,Z7403,Z3237,Z3237⟩⟩,⟨⟨(R Z932 u84 84),(R Z4727 u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1924 109),(R Z5856 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2675 u124 124),(R (R Z6797 u4 4) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3493,Z7618,Z3493,Z3493⟩⟩,⟨⟨(R u87 Z1199 87),(R Z5311 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u8 Z2058 8),(R Z6134 u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u87 Z2822 87),(R Z6981 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩,⟨Z3794,(R Z7783 u94 94),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7826 u64 64),(R u65 Z30 65)⟩,⟨(R u90 Z1337 90),(R Z5472 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6256 u16 16),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2859,(R Z7060 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4350 u22 22) u112 112),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1575 29),(R Z5695 u124 124),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2300 45),Z6478,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),(R Z7341 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4630 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,(R (R Z5808 u112 112) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(R (R Z6715 u4 4) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3312 u124 124),(R Z7457 u94 94),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z1042,(R Z5255 u124 124),Z1042,Z1042⟩,⟨Z1972,(R (R Z5968 u4 4) u16 16),Z1972,Z1972⟩,⟨Z2731,(R Z6837 u4 4),Z2731,Z2731⟩,⟨Z3616,Z7662,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1383,(R Z5490 u22 22),Z1383,Z1383⟩,⟨Z2195,Z6336,Z2195,Z2195⟩,⟨Z2879,(R (R Z7187 u16 16) u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u8 Z369 8),Z4484,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u87 Z1616 87),Z5757,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2322 109),Z6526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3119 45),(R (R Z7364 u16 16) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z746 u16 16),Z4668,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1862 u4 4),Z5824,(R Z1862 u4 4),(R Z1862 u4 4)⟩,⟨(R u113 Z2555 113),(R Z6754 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3339,Z7507,Z3339,Z3339⟩⟩,⟨⟨(R Z1143 u94 94),Z5281,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1993,(R Z6000 u4 4),Z1993,Z1993⟩,⟨Z2773,(R Z6857 u4 4),Z2773,Z2773⟩,⟨Z3675,(R (R Z7704 u64 64) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4224,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1409,(R (R Z5506 u22 22) u124 124),Z1409,Z1409⟩,⟨(R u43 Z2223 43),Z6394,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7304 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z474 12),Z4560,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1661,Z5773,Z1661,Z1661⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6586 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3195,(R Z7386 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4708 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1882,(R Z5843 u112 112),Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R (R (R Z6778 u4 4) u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3434,Z7572,Z3434,Z3434⟩⟩,⟨⟨(R u87 Z1187 87),Z5299,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2046,Z6064,Z2046,Z2046⟩,⟨Z2795,Z6891,Z2795,Z2795⟩,⟨Z3758,(R Z7758 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4245,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5676,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u107 Z2240 107),Z6434,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2978,(R (R Z7323 u16 16) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z554 107),Z4592,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1742,(R Z5791 u112 112),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z6650 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3242,Z7412,Z3242,Z3242⟩⟩,⟨⟨(R u87 Z980 87),(R Z5212 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1939,(R Z5860 u124 124),Z1939,Z1939⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6804 u4 4),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3512,(R Z7626 u64 64),Z3512,Z3512⟩⟩,⟨⟨(R u20 Z1219 20),(R Z5446 u22 22),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u8 Z2062 8),Z6182,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u87 Z2829 87),(R Z7003 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩,⟨Z3814,(R Z7788 u94 94),Z3814,Z3814⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R (R Z7795 u64 64) u94 94),(R u65 Z19 65)⟩,⟨(R u87 Z1236 87),(R (R Z5451 u22 22) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u8 Z2067 8),Z6218,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2834,(R Z7026 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4322 u22 22),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u29 Z1471 29),(R Z5682 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u43 Z2245 43),(R Z6446 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2991 90),(R Z7330 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4602 u112 112),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨Z1756,Z5796,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z6671 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3255,Z7426,Z3255,Z3255⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5217 u22 22) u112 112),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1955,(R Z5865 u112 112),Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z6816 u4 4),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3553,Z7645,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,Z7834,(R u1 Z42 1)⟩,⟨(R u90 Z1348 90),(R (R Z5478 u22 22) u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6276 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R Z7117 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u87 Z340 87),(R Z4356 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u29 Z1584 29),(R Z5701 u112 112),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2310 45),(R Z6490 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3061,(R Z7347 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z708 78),Z4642,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u107 Z1815 107),Z5813,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R Z6723 u4 4),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3317,Z7475,Z3317,Z3317⟩⟩,⟨⟨Z1122,Z5270,Z1122,Z1122⟩,⟨Z1980,(R Z5980 u4 4),Z1980,Z1980⟩,⟨(R Z2757 u22 22),(R Z6842 u4 4),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3632,Z7675,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3934,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1391,(R Z5495 u22 22),Z1391,Z1391⟩,⟨Z2204,Z6356,Z2204,Z2204⟩,⟨Z2884,(R Z7286 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),(R Z4496 u112 112),(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1626,Z5762,Z1626,Z1626⟩,⟨(R u109 Z2327 109),Z6552,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),(R Z7372 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z755,(R Z4682 u124 124),Z755,Z755⟩,⟨Z1869,(R (R Z5829 u112 112) u124 124),Z1869,Z1869⟩,⟨Z2575,(R (R Z6767 u4 4) u16 16),Z2575,Z2575⟩,⟨Z3380,(R Z7531 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u87 Z1176 87),(R Z5287 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2006,(R Z6008 u4 4),Z2006,Z2006⟩,⟨Z2778,(R Z6869 u4 4),Z2778,Z2778⟩,⟨Z3686,(R Z7722 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4232,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1418 20),Z5665,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u107 Z2228 107),Z6406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R Z7310 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z503 78),(R Z4572 u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1672 u94 94),(R Z5779 u112 112),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6600 u64 64) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3209 u94 94),(R Z7392 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4715,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,Z5848,Z1887,Z1887⟩,⟨Z2645,(R Z6787 u4 4),Z2645,Z2645⟩,⟨Z3462,(R Z7600 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u87 Z1192 87),(R (R Z5304 u112 112) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2051,Z6086,Z2051,Z2051⟩,⟨Z2815,(R Z6921 u16 16),Z2815,Z2815⟩,⟨Z3763,(R Z7768 u64 64),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z7804,(R u65 Z23 65)⟩,⟨(R Z1278 u26 26),(R Z5465 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2078,(R Z6240 u16 16),Z2078,Z2078⟩,⟨Z2844,(R Z7036 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z290 78),(R Z4331 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1477 29),Z5686,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6456,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u43 Z3002 43),(R (R Z7334 u16 16) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4612 u124 124),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨Z1771,Z5800,Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z6684,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3262,(R Z7435 u94 94),Z3262,Z3262⟩⟩,⟨⟨(R u20 Z998 20),(R Z5221 u22 22),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1961,(R Z5869 u124 124),Z1961,Z1961⟩,⟨(R u113 Z2713 113),(R Z6821 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3589,Z7649,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R Z7841 u64 64),(R u65 Z62 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5483 u22 22) u112 112),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2155,Z6298,Z2155,Z2155⟩,⟨Z2872,(R Z7139 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z344,(R (R Z4360 u22 22) u124 124),Z344,Z344⟩,⟨(R u87 Z1603 87),(R Z5705 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2314 109),(R Z6498 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),(R (R Z7353 u16 16) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4652,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u107 Z1828 107),Z5817,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R Z6733 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3323,Z7483,Z3323,Z3323⟩⟩,⟨⟨Z1128,(R Z5274 u124 124),Z1128,Z1128⟩,⟨Z1985,(R Z5988 u4 4),Z1985,Z1985⟩,⟨Z2763,(R Z6846 u4 4),Z2763,Z2763⟩,⟨Z3652,(R Z7681 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4196 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1395,(R (R Z5499 u22 22) u112 112),Z1395,Z1395⟩,⟨(R u43 Z2213 43),(R Z6366 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2889,(R Z7296 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z434 65),(R Z4504 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5766,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z6564,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3153 u93 93),(R Z7378 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z772,(R Z4694 u112 112),Z772,Z772⟩,⟨Z1875,Z5833,Z1875,Z1875⟩,⟨(R u113 Z2602 113),(R (R Z6771 u4 4) u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,Z7541,Z3395,Z3395⟩⟩,⟨⟨(R u87 Z1180 87),Z5291,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,(R (R Z6026 u4 4) u64 64),Z2021,Z2021⟩,⟨Z2782,(R (R Z6873 u4 4) u64 64),Z2782,Z2782⟩,⟨Z3718,(R (R Z7740 u64 64) u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4238,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1422 20),(R Z5669 u124 124),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u107 Z2233 107),(R Z6414 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2958,(R Z7315 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4576,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R Z1677 u94 94),(R Z5783 u124 124),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6624,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),Z7399,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4722 u124 124),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u45 Z1892 45),(R Z5853 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2649,(R Z6794 u4 4),Z2649,Z2649⟩,⟨Z3467,Z7608,Z3467,Z3467⟩⟩,⟨⟨(R u87 Z1196 87),Z5308,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2055,Z6118,Z2055,Z2055⟩,⟨Z2819,(R Z6945 u64 64),Z2819,Z2819⟩,⟨Z3769,(R Z7778 u94 94),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R Z7814 u64 64),(R u65 Z27 65)⟩,⟨(R Z1306 u93 93),(R Z5469 u22 22),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z6248 u16 16),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2852,(R Z7057 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z296 u72 72),(R Z4344 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5691,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2270 107),Z6464,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3016 43),(R Z7338 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4624,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1778,(R Z5804 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2518 113),(R Z6700 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3299,Z7447,Z3299,Z3299⟩⟩,⟨⟨(R u20 Z1007 20),Z5252,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1966,(R Z5954 u4 4),Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z6829 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3613,(R Z7656 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R Z7848 u64 64),(R u65 Z66 65)⟩,⟨Z1360,(R Z5487 u22 22),Z1360,Z1360⟩,⟨Z2177,(R Z6316 u94 94),Z2177,Z2177⟩,⟨Z2876,(R Z7157 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z356 8),Z4474,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1607 87),Z5754,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2319 109),Z6514,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R Z7358 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4662 u124 124),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1858,Z5821,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z6740 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3327,(R Z7503 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z1137,Z5278,Z1137,Z1137⟩,⟨Z1990,(R Z5992 u4 4),Z1990,Z1990⟩,⟨Z2770,(R (R Z6852 u4 4) u94 94),Z2770,Z2770⟩,⟨Z3670,(R Z7687 u64 64),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4216,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1404,(R (R Z5503 u22 22) u124 124),Z1404,Z1404⟩,⟨(R u43 Z2218 43),Z6384,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2902 49),(R Z7301 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,Z4554,Z455,Z455⟩,⟨Z1657,Z5770,Z1657,Z1657⟩,⟨(R u45 Z2337 45),(R Z6578 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3181 u64 64),(R Z7383 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z776,(R Z4702 u112 112),Z776,Z776⟩,⟨Z1879,Z5837,Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R (R Z6775 u4 4) u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3418,(R Z7556 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u87 Z1184 87),(R Z5295 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2038,Z6054,Z2038,Z2038⟩,⟨Z2787,(R (R Z6880 u4 4) u64 64),Z2787,Z2787⟩,⟨Z3738,Z7754,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4242 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u12 Z1432 12),Z5673,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2237 107),Z6426,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2970 u26 26),(R Z7320 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u43 Z525 43),Z4586,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5787 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),Z6637,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3238,Z7405,Z3238,Z3238⟩⟩,⟨⟨Z936,(R Z4728 u124 124),Z936,Z936⟩,⟨(R u109 Z1925 109),(R Z5857 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6800 u4 4),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3495,Z7619,Z3495,Z3495⟩⟩,⟨⟨(R u87 Z1200 87),Z5312,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2059 8),Z6142,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u87 Z2823 87),(R Z6991 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩,⟨Z3795,(R Z7784 u94 94),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7829 u64 64),(R u65 Z32 65)⟩,⟨(R u90 Z1341 90),(R Z5474 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R Z2101 u72 72) u112 112),(R (R Z6258 u16 16) u94 94),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R Z2861 u64 64),(R Z7062 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4352 u22 22) u112 112),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1576 29),Z5696,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2301 45),Z6480,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),(R (R Z7342 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4632 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1782,(R Z5809 u112 112),Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R Z6716 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3313 u112 112) u124 124),(R (R Z7460 u64 64) u94 94),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5256,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1973,(R Z5970 u4 4),Z1973,Z1973⟩,⟨Z2734,(R (R Z6838 u4 4) u64 64),Z2734,Z2734⟩,⟨Z3617,(R Z7666 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1387,(R (R Z5491 u22 22) u124 124),Z1387,Z1387⟩,⟨Z2196,Z6344,Z2196,Z2196⟩,⟨Z2880,Z7228,Z2880,Z2880⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z4488,(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1617,(R Z5758 u124 124),Z1617,Z1617⟩,⟨(R u109 Z2323 109),(R Z6534 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7365 u16 16) u94 94),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4672,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1863 u4 4),(R Z5825 u124 124),(R Z1863 u4 4),(R Z1863 u4 4)⟩,⟨(R u113 Z2556 113),(R Z6758 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3341,(R Z7511 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z1145 u94 94),(R Z5282 u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1994,(R Z6002 u4 4),Z1994,Z1994⟩,⟨Z2774,(R Z6861 u4 4),Z2774,Z2774⟩,⟨Z3677,Z7708,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4228,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1410,(R (R Z5507 u22 22) u124 124),Z1410,Z1410⟩,⟨(R u43 Z2224 43),Z6396,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2930 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4562,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1668,(R Z5774 u112 112),Z1668,Z1668⟩,⟨(R u109 Z2363 109),(R Z6588 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,(R (R Z7387 u16 16) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4710 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1883,(R (R Z5844 u112 112) u124 124),Z1883,Z1883⟩,⟨Z2626,(R Z6779 u4 4),Z2626,Z2626⟩,⟨Z3436,(R Z7577 u64 64),Z3436,Z3436⟩⟩,⟨⟨(R u87 Z1188 87),(R Z5300 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2047,(R Z6066 u94 94),Z2047,Z2047⟩,⟨Z2801,(R Z6892 u94 94),Z2801,Z2801⟩,⟨Z3759,(R Z7762 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z244,Z4246,Z244,Z244⟩,⟨(R u29 Z1467 29),(R Z5677 u124 124),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2241 107),Z6436,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2979 90),(R Z7324 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u107 Z556 107),Z4594,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1746,Z5792,Z1746,Z1746⟩,⟨(R u113 Z2506 113),Z6658,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3244,(R Z7414 u94 94),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z981 87),(R Z5213 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1943,(R Z5861 u124 124),Z1943,Z1943⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6805 u4 4) u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3517,(R Z7631 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R u20 (R u8 Z1220 8) 20),(R Z5447 u22 22),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2063,Z6186,Z2063,Z2063⟩,⟨Z2830,(R Z7005 u94 94),Z2830,Z2830⟩,⟨Z3816,(R (R Z7790 u64 64) u94 94),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R (R Z7796 u64 64) u94 94),(R u65 Z20 65)⟩,⟨Z1242,(R Z5452 u22 22),Z1242,Z1242⟩,⟨(R u8 Z2068 8),Z6226,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2840,(R Z7030 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z281 78),(R Z4324 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1472 29),Z5683,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6450,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u90 Z2992 90),(R (R Z7331 u16 16) u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4604 u112 112),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1768,(R Z5797 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z6674,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3258,Z7428,Z3258,Z3258⟩⟩,⟨⟨(R u20 Z993 20),(R Z5218 u22 22),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1956,(R (R Z5866 u112 112) u124 124),Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R (R Z6817 u4 4) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3557,Z7646,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z7836 u64 64),(R u1 Z43 1)⟩,⟨(R u90 Z1349 90),(R Z5479 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6289 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R Z7127 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z341,(R (R Z4357 u22 22) u124 124),Z341,Z341⟩,⟨(R u29 Z1585 29),(R Z5702 u124 124),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2311 45),(R Z6492 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,(R Z7348 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z710 78),Z4644,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u107 Z1818 107),(R Z5814 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z6725 u4 4),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3318,Z7476,Z3318,Z3318⟩⟩,⟨⟨Z1124,Z5271,Z1124,Z1124⟩,⟨Z1981,(R Z5982 u4 4),Z1981,Z1981⟩,⟨(R Z2759 u22 22),(R Z6843 u4 4),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3635,(R Z7677 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3962 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1392,(R (R Z5496 u22 22) u124 124),Z1392,Z1392⟩,⟨Z2205,Z6358,Z2205,Z2205⟩,⟨Z2885,(R Z7293 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z4498,(R (R u8 (R Z379 u4 4) 8) u16 16),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨Z1627,(R Z5763 u112 112),Z1627,Z1627⟩,⟨(R u109 Z2328 109),Z6554,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3139 109),(R Z7375 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z756,(R Z4684 u124 124),Z756,Z756⟩,⟨Z1870,(R Z5830 u112 112),Z1870,Z1870⟩,⟨(R u49 Z2576 49),(R (R Z6768 u4 4) u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3382,(R Z7534 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u87 Z1177 87),Z5288,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2017,(R Z6010 u4 4),Z2017,Z2017⟩,⟨Z2779,(R Z6870 u4 4),Z2779,Z2779⟩,⟨Z3688,(R Z7726 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4234 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u12 Z1419 12),Z5666,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2229 107),Z6408,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2947,(R (R Z7311 u16 16) u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4573,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1673 u94 94),(R (R Z5780 u112 112) u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6606,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3210 u94 94),(R (R Z7394 u16 16) u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4716,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1888,(R Z5850 u124 124),Z1888,Z1888⟩,⟨(R u20 Z2646 20),(R Z6788 u4 4),(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3463,(R Z7601 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u87 Z1193 87),(R Z5305 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2052,(R Z6098 u64 64),Z2052,Z2052⟩,⟨Z2816,(R (R Z6923 u16 16) u94 94),Z2816,Z2816⟩,⟨Z3764,(R Z7771 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,Z7805,(R u65 Z24 65)⟩,⟨(R u90 Z1283 90),(R Z5466 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2081,(R Z6242 u16 16),Z2081,Z2081⟩,⟨Z2846,(R Z7053 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z291 78),(R Z4332 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1489 29),(R Z5688 u112 112),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u43 Z2250 43),(R Z6458 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3005 43),(R Z7335 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨Z1772,Z5801,Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z6688 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,Z7436,Z3263,Z3263⟩⟩,⟨⟨(R u20 Z1000 20),Z5248,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1962,(R Z5870 u124 124),Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R Z6823 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3591,(R Z7652 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,Z7843,(R u65 Z63 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5484 u22 22),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2174,Z6304,Z2174,Z2174⟩,⟨Z2873,(R Z7141 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u87 Z345 87),(R Z4364 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1604,(R Z5706 u124 124),Z1604,Z1604⟩,⟨(R u109 Z2315 109),Z6504,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3076,(R Z7354 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z719 78),(R Z4654 u112 112),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u107 Z1830 107),(R Z5818 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),(R Z6734 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3324,(R Z7492 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1131,Z5275,Z1131,Z1131⟩,⟨Z1987,(R Z5989 u4 4),Z1987,Z1987⟩,⟨Z2764,(R (R Z6847 u4 4) u64 64),Z2764,Z2764⟩,⟨Z3653,Z7682,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1397,(R (R (R Z5500 u22 22) u112 112) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2214 43),(R Z6368 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2890,(R Z7297 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z440 65),Z4508,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5767,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R Z6566 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z7379 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z773,(R Z4696 u112 112),Z773,Z773⟩,⟨Z1876,Z5834,Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R (R Z6772 u4 4) u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3397,Z7552,Z3397,Z3397⟩⟩,⟨⟨(R u87 Z1181 87),Z5292,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2022,(R (R Z6028 u4 4) u64 64),Z2022,Z2022⟩,⟨Z2783,(R Z6874 u4 4),Z2783,Z2783⟩,⟨Z3719,Z7742,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4239,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u12 Z1423 12),Z5670,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2234 107),Z6418,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2960,(R Z7316 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4578 u124 124),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1678,Z5784,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6628 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3235 u64 64),Z7401,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4724 u124 124),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1913,(R (R Z5854 u112 112) u124 124),Z1913,Z1913⟩,⟨Z2660,(R Z6795 u4 4),Z2660,Z2660⟩,⟨Z3488,(R Z7611 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u87 Z1197 87),Z5309,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2056 8),Z6126,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2820 87),Z6972,(R u87 Z2820 87),(R u87 Z2820 87)⟩,⟨Z3773,(R (R Z7781 u64 64) u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,Z7818,(R u65 Z28 65)⟩,⟨(R u90 Z1335 90),(R (R Z5470 u22 22) u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2098 u72 72),(R Z6250 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2853,(R Z7058 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z300,(R Z4346 u22 22),Z300,Z300⟩,⟨Z1572,(R Z5693 u112 112),Z1572,Z1572⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z6466,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨(R u43 Z3018 43),(R Z7339 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4626,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1779,Z5806,Z1779,Z1779⟩,⟨(R u113 Z2519 113),(R Z6712 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3305,Z7448,Z3305,Z3305⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z5253 u112 112),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1967,(R Z5956 u4 4),Z1967,Z1967⟩,⟨(R u113 Z2725 113),(R Z6833 u4 4),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3614,(R (R Z7659 u64 64) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R Z7850 u64 64),(R u65 Z67 65)⟩,⟨Z1362,(R Z5488 u22 22),Z1362,Z1362⟩,⟨Z2178,Z6320,Z2178,Z2178⟩,⟨Z2877,Z7158,Z2877,Z2877⟩⟩,⟨⟨(R u8 Z357 8),Z4476,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1608,Z5755,Z1608,Z1608⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3108 45),(R (R Z7361 u16 16) u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R Z4663 u124 124),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R Z1859 u4 4),Z5822,(R Z1859 u4 4),(R Z1859 u4 4)⟩,⟨(R u113 Z2553 113),(R Z6742 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3328,Z7504,Z3328,Z3328⟩⟩,⟨⟨Z1140,Z5279,Z1140,Z1140⟩,⟨Z1991,(R (R Z5994 u4 4) u94 94),Z1991,Z1991⟩,⟨Z2771,(R (R Z6854 u4 4) u94 94),Z2771,Z2771⟩,⟨Z3672,(R Z7696 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4218,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,(R Z5504 u22 22),Z1407,Z1407⟩,⟨(R u43 Z2219 43),Z6386,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u113 Z2921 113),(R Z7302 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨Z1658,(R Z5771 u124 124),Z1658,Z1658⟩,⟨(R u109 Z2360 109),(R Z6582 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3182 u64 64),(R Z7384 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4704 u112 112),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1880,(R Z5838 u112 112),Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R (R Z6776 u4 4) u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3432,Z7568,Z3432,Z3432⟩⟩,⟨⟨(R u87 Z1185 87),Z5296,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2043,Z6058,Z2043,Z2043⟩,⟨Z2790,(R (R Z6883 u4 4) u64 64),Z2790,Z2790⟩,⟨Z3739,Z7755,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4243 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5674,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u107 Z2238 107),Z6430,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2971 u26 26),(R Z7321 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u43 Z531 43),Z4588,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5788,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6638,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3239,Z7406,Z3239,Z3239⟩⟩,⟨⟨(R Z962 u23 23),Z4732,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 Z1930 109),Z5858,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2677 u84 84),(R Z6801 u4 4),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3496,Z7620,Z3496,Z3496⟩⟩,⟨⟨Z1201,(R Z5444 u22 22),Z1201,Z1201⟩,⟨Z2060,Z6162,Z2060,Z2060⟩,⟨Z2827,Z6995,Z2827,Z2827⟩,⟨Z3810,(R (R Z7786 u64 64) u94 94),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7831 u64 64),(R u65 Z34 65)⟩,⟨(R u90 Z1342 90),(R Z5475 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6260 u16 16) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),(R (R Z7067 u16 16) u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z315,(R Z4353 u22 22),Z315,Z315⟩,⟨Z1578,(R Z5698 u112 112),Z1578,Z1578⟩,⟨(R u45 Z2306 45),Z6484,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3044 107),(R Z7343 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z698 78),Z4634,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1784,(R Z5810 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R Z6717 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3314 u112 112),Z7463,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R u87 Z1071 87),Z5257,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1975,(R Z5972 u4 4),Z1975,Z1975⟩,⟨Z2745,(R (R Z6839 u4 4) u94 94),Z2745,Z2745⟩,⟨Z3618,(R Z7672 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R Z5492 u22 22),Z1388,Z1388⟩,⟨Z2201,(R Z6348 u64 64),Z2201,Z2201⟩,⟨Z2881,(R Z7261 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),Z4490,(R (R u8 (R Z375 u4 4) 8) u16 16),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨(R u87 Z1618 87),Z5759,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2324 109),(R Z6536 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7367 u16 16) u94 94),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4676 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1864,Z5826,Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R (R Z6764 u4 4) u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,Z7516,Z3372,Z3372⟩⟩,⟨⟨(R Z1146 u94 94),Z5283,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1995,(R Z6005 u4 4),Z1995,Z1995⟩,⟨Z2775,(R (R Z6862 u4 4) u64 64),Z2775,Z2775⟩,⟨Z3680,(R Z7711 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4229,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1411,(R Z5508 u22 22),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R Z6400 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7307 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4564,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1669,Z5775,Z1669,Z1669⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6594 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3206 u94 94),(R Z7388 u16 16),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1884,(R Z5845 u112 112),Z1884,Z1884⟩,⟨Z2628,(R Z6781 u4 4),Z2628,Z2628⟩,⟨Z3437,Z7584,Z3437,Z3437⟩⟩,⟨⟨(R u87 Z1189 87),Z5301,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2048,Z6074,Z2048,Z2048⟩,⟨Z2804,Z6905,Z2804,Z2804⟩,⟨Z3760,Z7763,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z247,Z4247,Z247,Z247⟩,⟨(R u29 Z1468 29),Z5678,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z6438,Z2242,Z2242⟩,⟨(R u90 Z2982 90),(R Z7326 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u107 Z557 107),Z4597,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1748,(R Z5793 u124 124),Z1748,Z1748⟩,⟨(R u113 Z2507 113),Z6666,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3246,(R Z7422 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z982,(R Z5214 u22 22),Z982,Z982⟩,⟨Z1946,Z5862,Z1946,Z1946⟩,⟨Z2681,(R Z6808 u4 4),Z2681,Z2681⟩,⟨Z3521,Z7635,Z3521,Z3521⟩⟩,⟨⟨(R u8 Z1221 8),(R Z5448 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2064 8),(R Z6198 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2831 87),(R (R Z7008 u64 64) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩,⟨Z3817,(R Z7791 u94 94),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R Z7802 u64 64),(R u65 Z21 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5453 u22 22),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2069 8),(R Z6236 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2841,(R Z7033 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z282 78),(R Z4329 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1474 29),(R Z5684 u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u43 Z2247 43),Z6452,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2993 u124 124),(R Z7332 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),Z4608,(R u12 (R Z589 u4 4) 12),(R u12 (R Z589 u4 4) 12)⟩,⟨Z1769,Z5798,Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z6676,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3260,Z7429,Z3260,Z3260⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z5219 u22 22) u124 124),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1959,(R (R Z5867 u112 112) u124 124),Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R Z6819 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3572,Z7647,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,Z7837,(R u1 Z44 1)⟩,⟨(R u90 Z1353 90),(R Z5480 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6292 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,Z7131,Z2870,Z2870⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4358 u22 22) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u29 Z1588 29),Z5703,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2312 45),Z6494,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),(R Z7350 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z712 78),Z4646,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u107 Z1819 107),(R Z5815 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R (R Z6730 u4 4) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3321,(R Z7478 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z1125,(R Z5272 u112 112),Z1125,Z1125⟩,⟨Z1982,(R Z5984 u4 4),Z1982,Z1982⟩,⟨(R Z2760 u22 22),(R Z6844 u4 4),(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3639,Z7678,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3966,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1393,(R Z5497 u22 22),Z1393,Z1393⟩,⟨Z2206,Z6360,Z2206,Z2206⟩,⟨Z2886,(R Z7294 u16 16),Z2886,Z2886⟩⟩,⟨⟨Z406,Z4500,Z406,Z406⟩,⟨Z1636,Z5764,Z1636,Z1636⟩,⟨Z2329,Z6556,Z2329,Z2329⟩,⟨(R u109 Z3143 109),(R (R Z7376 u16 16) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨Z1873,(R Z5831 u112 112),Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R (R Z6769 u4 4) u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3392,(R Z7535 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u87 Z1178 87),(R Z5289 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2018,(R Z6012 u4 4),Z2018,Z2018⟩,⟨Z2780,(R Z6871 u4 4),Z2780,Z2780⟩,⟨Z3707,(R Z7733 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4236 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1420,(R Z5667 u112 112),Z1420,Z1420⟩,⟨(R u107 Z2230 107),Z6410,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,(R Z7313 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u90 Z505 90),Z4574,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1674 u94 94),(R Z5781 u112 112),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6612,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3211,(R (R Z7396 u16 16) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4718,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1889,(R Z5851 u124 124),Z1889,Z1889⟩,⟨(R u20 Z2647 20),(R Z6790 u4 4),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3464,(R (R Z7604 u64 64) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u87 Z1194 87),(R Z5306 u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2053 8),Z6102,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2817 87),(R Z6926 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩,⟨Z3765,(R Z7772 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R Z7807 u64 64),(R u65 Z25 65)⟩,⟨(R u90 Z1284 90),(R Z5467 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2087,(R Z6244 u16 16),Z2087,Z2087⟩,⟨Z2847,(R Z7055 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z292,(R Z4336 u22 22),Z292,Z292⟩,⟨(R u29 Z1490 29),Z5689,(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6460 u94 94),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u43 Z3009 43),(R Z7336 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4618,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1774,(R Z5802 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2516 113),Z6694,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3292,Z7438,Z3292,Z3292⟩⟩,⟨⟨(R u20 Z1002 20),Z5249,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1964,Z5871,Z1964,Z1964⟩,⟨(R u113 Z2718 113),(R Z6824 u4 4),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3601,(R Z7654 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z7845 u64 64),(R u65 Z64 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5485 u22 22) u124 124),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2175,Z6312,Z2175,Z2175⟩,⟨Z2874,(R (R Z7144 u64 64) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u87 Z346 87),(R Z4365 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1605,Z5707,Z1605,Z1605⟩,⟨(R u109 Z2316 109),Z6506,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R Z7356 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4656 u112 112),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1837,Z5819,Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z6736 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,Z7493,Z3325,Z3325⟩⟩,⟨⟨Z1133,Z5276,Z1133,Z1133⟩,⟨Z1988,(R Z5990 u4 4),Z1988,Z1988⟩,⟨Z2768,(R (R Z6850 u4 4) u94 94),Z2768,Z2768⟩,⟨Z3654,(R Z7684 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4208,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1400,(R (R Z5501 u22 22) u112 112),Z1400,Z1400⟩,⟨(R u43 Z2216 43),Z6372,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2891,(R Z7299 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z446 65),Z4510,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5768,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R Z6568 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3176,(R Z7380 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z774,(R (R Z4698 u112 112) u124 124),Z774,Z774⟩,⟨Z1877,(R Z5835 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R (R Z6773 u4 4) u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3399,Z7553,Z3399,Z3399⟩⟩,⟨⟨(R u87 Z1182 87),(R Z5293 u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2025,Z6044,Z2025,Z2025⟩,⟨Z2784,(R Z6875 u4 4),Z2784,Z2784⟩,⟨Z3733,(R Z7747 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4240,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5671,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u107 Z2235 107),Z6420,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2963,(R Z7317 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4580 u124 124),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5785,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6630,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3236 u64 64),(R Z7402 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4725 u124 124),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u109 Z1918 109),(R Z5855 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,(R Z6796 u4 4),Z2666,Z2666⟩,⟨Z3491,(R Z7617 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u87 Z1198 87),(R Z5310 u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2057,Z6132,Z2057,Z2057⟩,⟨Z2821,(R Z6973 u94 94),Z2821,Z2821⟩,⟨Z3774,(R Z7782 u94 94),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7822 u64 64),(R u65 Z29 65)⟩,⟨(R u90 Z1336 90),(R Z5471 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6252 u16 16),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2856,(R (R Z7059 u16 16) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u8 Z302 8),(R Z4348 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1573 29),Z5694,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2299 45),Z6476,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),(R Z7340 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4628,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1780,(R Z5807 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2520 113),(R Z6713 u4 4),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7456 u94 94),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),Z5254,(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1969,(R Z5962 u4 4),Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R Z6834 u4 4),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3615,Z7661,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7851 u64 64),(R u65 Z68 65)⟩,⟨Z1371,(R (R Z5489 u22 22) u112 112),Z1371,Z1371⟩,⟨Z2179,Z6332,Z2179,Z2179⟩,⟨Z2878,(R Z7162 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z363 8),Z4482,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u87 Z1615 87),(R Z5756 u112 112),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2321 109),Z6518,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7362 u16 16) u94 94),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z724,(R Z4664 u124 124),Z724,Z724⟩,⟨(R Z1861 u4 4),(R Z5823 u112 112),(R Z1861 u4 4),(R Z1861 u4 4)⟩,⟨(R u113 Z2554 113),(R (R Z6747 u4 4) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3337,Z7506,Z3337,Z3337⟩⟩,⟨⟨(R Z1142 u94 94),(R Z5280 u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1992,(R (R Z5996 u4 4) u94 94),Z1992,Z1992⟩,⟨Z2772,(R (R (R Z6855 u4 4) u64 64) u94 94),Z2772,Z2772⟩,⟨Z3674,(R Z7701 u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z139,Z4220,Z139,Z139⟩,⟨Z1408,(R Z5505 u22 22),Z1408,Z1408⟩,⟨(R u43 Z2222 43),Z6388,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R Z7303 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u12 Z463 12),Z4558,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨(R u109 Z2361 109),(R Z6584 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3186,(R Z7385 u16 16),Z3186,Z3186⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u112 112),(R Z4706 u112 112),(R (R (R Z828 u72 72) u76 76) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112)⟩,⟨Z1881,(R Z5840 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2616 113),(R (R Z6777 u4 4) u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3433,Z7570,Z3433,Z3433⟩⟩,⟨⟨(R u87 Z1186 87),(R Z5298 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2044,Z6062,Z2044,Z2044⟩,⟨Z2793,(R Z6885 u16 16),Z2793,Z2793⟩,⟨Z3756,Z7756,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4244 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1440 90),(R Z5675 u112 112),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2239 107),Z6432,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2972 u26 26),(R Z7322 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u107 Z551 107),Z4590,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,Z5789,Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),Z6646,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3241,(R Z7410 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u87 Z979 87),(R Z5210 u22 22),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1931 109),Z5859,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6803 u4 4),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3498,(R Z7622 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u20 (R u8 Z1218 8) 20),(R Z5445 u22 22),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2061,(R Z6166 u64 64),Z2061,Z2061⟩,⟨(R u87 Z2828 87),(R Z7000 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩,⟨Z3813,(R Z7787 u94 94),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7832 u64 64),(R u1 Z40 1)⟩,⟨(R u90 Z1343 90),(R (R Z5476 u22 22) u112 112),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6262 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2865 u64 64),Z7108,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z318,(R Z4354 u22 22),Z318,Z318⟩,⟨Z1579,(R (R Z5699 u112 112) u124 124),Z1579,Z1579⟩,⟨(R u45 Z2308 45),Z6486,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3045 107),(R (R Z7344 u16 16) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z699 78),Z4636,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u43 Z1789 43),(R Z5811 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z6719 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3315 u112 112) u124 124),(R Z7473 u64 64),(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨(R u87 Z1072 87),Z5268,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1976,(R Z5976 u4 4),Z1976,Z1976⟩,⟨Z2748,(R Z6840 u4 4),Z2748,Z2748⟩,⟨Z3619,Z7673,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z1389,(R Z5493 u22 22),Z1389,Z1389⟩,⟨Z2202,Z6350,Z2202,Z2202⟩,⟨Z2882,(R (R Z7264 u64 64) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z4492,(R u8 (R Z376 u4 4) 8),(R u8 (R Z376 u4 4) 8)⟩,⟨(R Z1621 u93 93),Z5760,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2325 109),Z6540,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4678,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1866,Z5827,Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R (R Z6765 u4 4) u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,Z7525,Z3375,Z3375⟩⟩,⟨⟨(R Z1147 u94 94),Z5284,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1996,(R Z6006 u4 4),Z1996,Z1996⟩,⟨Z2776,(R Z6863 u4 4),Z2776,Z2776⟩,⟨Z3683,(R Z7717 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4230,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1412,Z5663,Z1412,Z1412⟩,⟨(R u107 Z2226 107),Z6402,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),(R Z7308 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4568,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1670,(R Z5776 u124 124),Z1670,Z1670⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6597 u64 64) u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3207 u94 94),(R Z7389 u16 16),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4713,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1885,(R Z5846 u112 112),Z1885,Z1885⟩,⟨(R u20 Z2637 20),(R Z6783 u4 4),(R u20 Z2637 20),(R u20 Z2637 20)⟩,⟨Z3439,(R Z7587 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R u87 Z1190 87),Z5302,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2049,Z6078,Z2049,Z2049⟩,⟨(R Z2809 u23 23),(R Z6919 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3761,(R Z7765 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u8 Z251 8),Z4248,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1469 29),Z5679,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u43 Z2243 43),Z6442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2989,(R Z7327 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z558 107),Z4599,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1754,Z5794,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z6669 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3250,Z7424,Z3250,Z3250⟩⟩,⟨⟨(R Z986 u84 84),(R Z5215 u22 22),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1949,(R (R Z5863 u112 112) u124 124),Z1949,Z1949⟩,⟨(R u49 Z2682 49),(R Z6812 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3524,(R Z7642 u64 64),Z3524,Z3524⟩⟩,⟨⟨(R u87 Z1229 87),(R (R Z5449 u22 22) u112 112),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u8 Z2065 8),Z6210,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u87 Z2832 87),(R Z7015 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩,⟨Z3818,(R Z7792 u94 94),Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36928 ok36928)
