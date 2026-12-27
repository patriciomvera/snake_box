import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s25610 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 92919873962120) (lf 123155906297886) (lf 92919873962120) (lf 92919873962120)) (node (lf 62127843434569) (lf 7231979435594699227144) (lf 62127843434569) (lf 62127843434569)) (lf 7584211023)) (node (node (lf 7379454317793297612932) (lf 15033172003) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 133602945179827) (lf 819754093865517108) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120967257) (lf 130851816718356) (lf 8120967257) (lf 8120967257)) (lf 136905641205941)) (node (node (lf 46731190509573) (lf 7379508360984463310872) (lf 46731190509573) (lf 46731190509573)) (node (lf 1024053) (lf 139653010145376) (lf 1024053) (lf 1024053)) (node (lf 123709890896033) (lf 104464745218086) (lf 123709890896033) (lf 123709890896033)) (lf 140204310388927)) (node (node (lf 8191210140077751713934) (lf 1135007169977434140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877768) (lf 116009483042852) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 134154378182736) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260741))) (node (node (node (lf 1409359877) (lf 1144003925751349272) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 100066832859176) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178579145) (lf 765688905688498188) (lf 132505178579145) (lf 132505178579145)) (lf 1144046262788374734)) (node (node (lf 11610988683) (lf 17046683683) (lf 11610988683) (lf 11610988683)) (node (lf 7852204085) (lf 9371873829932193398836) (lf 7852204085) (lf 7852204085)) (node (lf 680011) (lf 1310768) (lf 680011) (lf 680011)) (lf 17114800375)) (node (node (lf 2080563207) (lf 136349643374616) (lf 2080563207) (lf 2080563207)) (node (lf 140200551833759) (lf 950337595827666952) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 129753781469226) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 88253503491431971867082756) (lf 1144024264971190300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 116012436029488) (lf 1663051) (lf 1663051)) (lf 9150666052579048063176) (lf 3539279))) (node (node (node (lf 11074183301) (lf 810734797835231262) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 9298275998224501112872) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 104463000387596) (lf 48933972254741) (lf 48933972254741)) (lf 13577312605488242360368)) (node (node (lf 13892706439) (lf 1144046259834699888) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 1144014369366638646) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 747687701318516772) (lf 1663131) (lf 1663131)) (lf 1121531563521933528)) (node (node (lf 84628054252196339615170568) (lf 918821190502694940) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 46734412161093) (lf 1044951121422778380) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 13153894448) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 1368103) (lf 1135030259721961500) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 1062965523690389572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846250155) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 13087703092) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449436199) (lf 123156845821996) (lf 7449436199) (lf 7449436199)) (node (lf 1777863) (lf 801728704534691860) (lf 1777863) (lf 1777863)) (lf 16577880243)) (node (node (lf 936836692953890952) (lf 6641539518842936737816) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 3825655833) (lf 138552156323916) (lf 3825655833) (lf 3825655833)) (node (lf 138553499295948) (lf 1098968476816965668) (lf 138553499295948) (lf 138553499295948)) (lf 8389566573)) (node (node (lf 10671579275) (lf 819749693805658140) (lf 10671579275) (lf 10671579275)) (node (lf 15503794375) (lf 116008409301012) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1062963868517138488) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 57728185999399) (lf 774706002963824670) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 8707493781512778776584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057823917) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 127554691563656) (lf 139648580960286) (lf 127554691563656) (lf 127554691563656)) (node (lf 62128917192781) (lf 666609713886167052) (lf 62128917192781) (lf 62128917192781)) (lf 8523735143)) (node (node (lf 10403029131) (lf 16107044899) (lf 10403029131) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 112162266251316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901657) (lf 90170691289124) (lf 8120901657) (lf 8120901657)) (lf 1135043461982863540)) (node (node (lf 99516071190675) (lf 8855247886883911794712) (lf 99516071190675) (lf 99516071190675)) (node (lf 1423205655460020252) (lf 138555109113976) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 1013431976714764448) (lf 1044928579018031146) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1148553160883421374)) (node (node (lf 15100813465) (lf 688156) (lf 15100813465) (lf 15100813465)) (node (lf 128107132035269) (lf 14161313828) (lf 128107132035269) (lf 128107132035269)) (lf 136904835915977) (lf 3375433))) (node (node (node (lf 2483134469) (lf 286748) (lf 2483134469) (lf 2483134469)) (node (lf 7315234859) (lf 109962437656616) (lf 7315234859) (lf 7315234859)) (node (lf 16174948557) (lf 76969572433932) (lf 16174948557) (lf 16174948557)) (lf 62129856946281)) (node (node (lf 13758472325) (lf 1135017068199903304) (lf 13758472325) (lf 13758472325)) (node (lf 7852171285) (lf 112162400469046) (lf 7852171285) (lf 7852171285)) (node (lf 614427) (lf 114359947362360) (lf 614427) (lf 614427)) (lf 16577880247)) (node (node (lf 10268893319) (lf 900803493995544600) (lf 10268893319) (lf 10268893319)) (node (lf 17047216286) (lf 950367282642059272) (lf 17047216286) (lf 17047216286)) (node (lf 1925283) (lf 114354578456624) (lf 1925283) (lf 1925283)) (lf 3293453)) (node (node (lf 99517413531813) (lf 1080976068271767580) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980235) (lf 1728560) (lf 13758980235) (lf 13758980235)) (lf 9150666052579047833768) (lf 3359063))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 100067101294636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762089264516544363790356) (lf 8707908114877520871436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192074449)) (node (node (lf 927828394254614662) (lf 711652306021744664) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407855638) (lf 113263120072776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 765702099828031524) (lf 6510321749) (lf 6510321749)) (lf 136905708339416)) (node (node (lf 119307817394313) (lf 1116979577059786780) (lf 119307817394313) (lf 119307817394313)) (node (lf 97926681079912863791333380) (lf 14161117196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 15570108464) (lf 15906676901) (lf 15906676901)) (lf 3522847)) (node (node (lf 819747502366670982) (lf 1135043453861691420) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724033677) (lf 1071972723750453328) (lf 114912724033677) (lf 114912724033677)) (lf 62129722712141) (lf 3342691))) (node (node (node (lf 11342520455) (lf 1144013269854748707) (lf 11342520455) (lf 11342520455)) (node (lf 401453) (lf 139649520484396) (lf 401453) (lf 401453)) (node (lf 2023635) (lf 10738630676) (lf 2023635) (lf 2023635)) (lf 66528306159701)) (node (node (lf 114359947853960) (lf 9297870665461944008728) (lf 114359947853960) (lf 114359947853960)) (node (lf 66524279136281) (lf 131955220676686) (lf 66524279136281) (lf 66524279136281)) (node (lf 778271) (lf 127554355527716) (lf 778271) (lf 778271)) (lf 139105000128748)) (node (node (lf 10478164980977407000588) (lf 927836086473162780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486430125394151096454) (lf 1071972719723921428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 7674728344649111994430) (lf 16577781927) (lf 16577781927)) (lf 3178809)) (node (node (lf 31338833158153) (lf 98966650126366) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 7231889363602151653384) (lf 131405532717199) (lf 131405532717199)) (lf 139104127590605) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (node (lf 128654404575394) (lf 927828390294700062) (lf 128654404575394) (lf 128654404575394)) (node (lf 14027448525) (lf 765699906978791436) (lf 14027448525) (lf 14027448525)) (lf 140203907735783)) (node (node (lf 11476787339) (lf 16643981347) (lf 11476787339) (lf 11476787339)) (node (lf 3825639475) (lf 131953475846196) (lf 3825639475) (lf 3825639475)) (node (lf 16711885001) (lf 1098968479770247204) (lf 16711885001) (lf 16711885001)) (lf 2023543)) (node (node (lf 810731505810817156) (lf 9150404799263056248856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341879) (lf 1135019264605585484) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 104465013653546) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227907)) (node (node (lf 352291) (lf 16912449564) (lf 352291) (lf 352291)) (node (lf 128107668971721) (lf 1062965521677123622) (lf 128107668971721) (lf 128107668971721)) (lf 132506789388457) (lf 3539273))) (node (node (node (lf 4630814725) (lf 109955994902556) (lf 4630814725) (lf 4630814725)) (node (lf 7315267629) (lf 123156577386536) (lf 7315267629) (lf 7315267629)) (node (lf 16175079633) (lf 1044912086343614476) (lf 16175079633) (lf 16175079633)) (lf 62129856716849)) (node (node (lf 1171471) (lf 1135020366734786638) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 131953610063926) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 1310776) (lf 1810643) (lf 1810643)) (lf 2039929)) (node (node (lf 10671546503) (lf 1080947480969510936) (lf 10671546503) (lf 10671546503)) (node (lf 466993) (lf 14161084424) (lf 466993) (lf 466993)) (node (lf 7852597349) (lf 882809985133166640) (lf 7852597349) (lf 7852597349)) (lf 3375385)) (node (node (lf 125906229469349) (lf 113255335444508) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679437) (lf 116011630624824) (lf 1679437) (lf 1679437)) (lf 8255299691) (lf 3440987))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (node (lf 3288686631) (lf 819749695819005996) (lf 3288686631) (lf 3288686631)) (node (lf 729111) (lf 134149814779916) (lf 729111) (lf 729111)) (lf 1085498367919587536)) (node (node (lf 10805698697) (lf 900803493189877784) (lf 10805698697) (lf 10805698697)) (node (lf 1107989974220161174) (lf 136352864600136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820749) (lf 90163711967268) (lf 6241820749) (lf 6241820749)) (lf 8523833459)) (node (node (lf 972861642219094152) (lf 918826688060915740) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 918844288368394372) (lf 116008006647822) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041038983332) (lf 16375513136) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424553)) (node (node (lf 1035927981061849222) (lf 756691604454309918) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 1099005866588143720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110016382146554406048989228) (lf 3178861))) (node (node (node (lf 10268778629) (lf 13422362659) (lf 10268778629) (lf 10268778629)) (node (lf 3288703017) (lf 8265069181109560524844) (lf 3288703017) (lf 3288703017)) (node (lf 2023575) (lf 936830091722620948) (lf 2023575) (lf 2023575)) (lf 68727329169461)) (node (node (lf 10403094675) (lf 8855193843688383250456) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 15033172052) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826975) (lf 91263223595046) (lf 1826975) (lf 1826975)) (lf 139104597410012)) (node (node (lf 10551960982613777367054) (lf 1135001672419213340) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120453641) (lf 14966587440) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642341) (lf 127556100358206) (lf 66528037642341) (lf 66528037642341)) (lf 3408193)) (node (node (lf 57727649128457) (lf 100066161770526) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 855758700152225800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298240007368016167116) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 1080947480969109528) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 94569274638376) (lf 1417261) (lf 1417261)) (node (lf 132506252353743) (lf 6272631652368769122316) (lf 132506252353743) (lf 132506252353743)) (lf 140203773452495)) (node (node (lf 7453250302387237781643) (lf 16912449571) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171315) (lf 8265042163909842763828) (lf 7852171315) (lf 7852171315)) (node (lf 761931) (lf 93469226172458) (lf 761931) (lf 761931)) (lf 7986896951)) (node (node (lf 2080579607) (lf 113259898847256) (lf 2080579607) (lf 2080579607)) (node (lf 4228309023) (lf 9298276037806919712880) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 8560226092389193351210) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 1400995) (lf 109956800512028) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 14160429104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905372803273) (lf 3359055))) (node (node (node (lf 13221568645) (lf 131954482479132) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 139649252048936) (lf 59926403915789) (lf 59926403915789)) (node (lf 679955) (lf 882782497342423052) (lf 679955) (lf 679955)) (lf 62129454063665)) (node (node (lf 5301854223) (lf 138551552344148) (lf 5301854223) (lf 5301854223)) (node (lf 1098977826827436180) (lf 9298059833138968330294) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 1071971071261786192) (lf 1728715) (lf 1728715)) (lf 13872496543863466164280)) (node (node (lf 31337759285257) (lf 774706000279355420) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 116007872364556) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 12751192112) (lf 7852564549) (lf 7852564549)) (lf 3522841)) (node (node (lf 8412526040113757855906) (lf 123151745450012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 130856044576824) (lf 44535388872717) (lf 44535388872717)) (lf 15906726059) (lf 3440993))) (node (node (node (lf 11208417415) (lf 13087637548) (lf 11208417415) (lf 11208417415)) (node (lf 4228259879) (lf 109962706092076) (lf 4228259879) (lf 4228259879)) (node (lf 974871) (lf 9529851918) (lf 974871) (lf 974871)) (lf 7852679219)) (node (node (lf 14026907785) (lf 1116976278524887064) (lf 14026907785) (lf 14026907785)) (node (lf 3825655861) (lf 13690896460) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 1062939679261065252) (lf 6241755165) (lf 6241755165)) (lf 16980599019)) (node (node (lf 2080612379) (lf 1116985074618007580) (lf 2080612379) (lf 2080612379)) (node (lf 1630279) (lf 116009215361044) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 936856480001851448) (lf 6912794663) (lf 6912794663)) (lf 3162419)) (node (node (lf 57727112241189) (lf 94568603549726) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 15839420524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127639757) (lf 3342701))) (node (node (node (lf 11342651529) (lf 688163) (lf 11342651529) (lf 11342651529)) (node (lf 11289650596080848748562) (lf 1144008871808499756) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 5973385289) (lf 1098959680723943444) (lf 5973385289) (lf 5973385289)) (lf 136905641320629)) (node (node (lf 46730922074131) (lf 774702704428941336) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279021593) (lf 17046683732) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457348696) (lf 11140464678) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544365527102)) (node (node (lf 8191075032088930599054) (lf 98961684070428) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259970569) (lf 116012436684880) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 127556503011396) (lf 62129453998121) (lf 62129453998121)) (lf 3522881)) (node (node (lf 92919941079177) (lf 109961766567966) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 1062924286098276360) (lf 44535523156041) (lf 44535523156041)) (lf 1957999) (lf 3187075))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580068) (lf 131951999451166) (lf 127554691580068) (lf 127554691580068)) (node (lf 62128917192783) (lf 8560145008904202862600) (lf 62128917192783) (lf 62128917192783)) (lf 69826438324303)) (node (node (lf 1006739467) (lf 15033720928) (lf 1006739467) (lf 1006739467)) (node (lf 133602810945683) (lf 8264961099116549947444) (lf 133602810945683) (lf 133602810945683)) (node (lf 6510288921) (lf 134150351650836) (lf 6510288921) (lf 6510288921)) (lf 139104664461493)) (node (node (lf 46732801187861) (lf 7527082313574408159256) (lf 46732801187861) (lf 46732801187861)) (node (lf 368669) (lf 136355548954736) (lf 368669) (lf 368669)) (node (lf 123709622460577) (lf 107763280150566) (lf 123709622460577) (lf 123709622460577)) (lf 1148555360443678942)) (node (node (lf 10805829785) (lf 13422362652) (lf 10805829785) (lf 10805829785)) (node (lf 99135754527527676485861384) (lf 1044951123033391140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803303) (lf 130857722298476) (lf 136905372803303) (lf 136905372803303)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 1144021517937393688) (lf 2483101701) (lf 2483101701)) (node (lf 3020251173) (lf 8264961092519480180776) (lf 3020251173) (lf 3020251173)) (node (lf 14027432137) (lf 7010528436916257636364) (lf 14027432137) (lf 14027432137)) (lf 1144046262788341966)) (node (node (lf 13758472331) (lf 17046986878) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 9298167918430513791028) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007699) (lf 97867272749106) (lf 1007699) (lf 1007699)) (lf 16712130791)) (node (node (lf 3691241495) (lf 138548666662936) (lf 3691241495) (lf 3691241495)) (node (lf 12819284126) (lf 950340894362599432) (lf 12819284126) (lf 12819284126)) (node (lf 1892515) (lf 936846584397054000) (lf 1892515) (lf 1892515)) (lf 3326217)) (node (node (lf 88255274414894044227608610) (lf 927853678659469340) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302231115) (lf 129756532932656) (lf 5302231115) (lf 5302231115)) (lf 9150666052579048063144) (lf 3375445))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 98967589650476) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995510293) (lf 8707745985290935238668) (lf 51132995510293) (lf 51132995510293)) (lf 13577312604388730732592)) (node (node (lf 13892837519) (lf 1135043453861691427) (lf 13892837519) (lf 13892837519)) (node (lf 65424767508531) (lf 9298167919530025418806) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056347) (lf 747687701855387684) (lf 2056347) (lf 2056347)) (lf 136905708437736)) (node (node (lf 10330573028832560988168) (lf 927828389891653660) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 55531042054213) (lf 1062965519932293132) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241445) (lf 1044949469739221040) (lf 15638241445) (lf 15638241445)) (lf 3440927)) (node (node (lf 3691323431) (lf 1144037459110920220) (lf 3691323431) (lf 3691323431)) (node (lf 100344827939109294114947084) (lf 1071972722945146948) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15772246187) (lf 3162467))) (node (node (node (lf 9740205152082650513412) (lf 1008905279020367907) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449403407) (lf 131952938975276) (lf 7449403407) (lf 7449403407)) (node (lf 2023641) (lf 87970862792724) (lf 2023641) (lf 2023641)) (lf 16846315699)) (node (node (lf 114358739894408) (lf 86871619387416) (lf 114358739894408) (lf 114358739894408)) (node (lf 8120639543) (lf 139651667968076) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 11006312484) (lf 794719) (lf 794719)) (lf 14020088513050675347548)) (node (node (lf 86871821664394) (lf 11543085084) (lf 86871821664394) (lf 86871821664394)) (node (lf 13490512007) (lf 950367283447365652) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 13959299128) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 31339370061861) (lf 8855211861385427648542) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929432590) (lf 81372987424776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104396091597) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 900806792530427934) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 8707529812508821061644) (lf 62128917192777) (lf 62128917192777)) (lf 8523735119)) (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (node (lf 1089970077883973778) (lf 113261777895476) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 15101272265) (lf 801730904363253796) (lf 15101272265) (lf 15101272265)) (lf 1117027414004498612)) (node (node (lf 99516071190661) (lf 9371756720948718764056) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 139654620758136) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 1062942977795948586) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9408965512754617893054)) (node (node (lf 123156108132504) (lf 15033171996) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912455598217) (lf 116009617195046) (lf 114912455598217) (lf 114912455598217)) (lf 136904835915945) (lf 3408201))) (node (node (node (lf 4630618117) (lf 1335324) (lf 4630618117) (lf 4630618117)) (node (lf 3288703013) (lf 112161460944936) (lf 3288703013) (lf 3288703013)) (node (lf 132506252353737) (lf 855760899175481356) (lf 132506252353737) (lf 132506252353737)) (lf 62129856946257)) (node (node (lf 13758734477) (lf 1135017070347386952) (lf 13758734477) (lf 13758734477)) (node (lf 99517816152213) (lf 113261912113206) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007643) (lf 127554087092280) (lf 1007643) (lf 1007643)) (lf 17114783975)) (node (node (lf 12282175639) (lf 7600977376260437671960) (lf 12282175639) (lf 12282175639)) (node (lf 139650796011678) (lf 1044951121154342920) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990851) (lf 127550328602672) (lf 1990851) (lf 1990851)) (lf 3178773)) (node (node (lf 95119098552453) (lf 1117004865827602460) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772278987) (lf 116010422566962) (lf 15772278987) (lf 15772278987)) (lf 9150666052578913616040) (lf 3424599))) (node (node (node (lf 1543626759) (lf 1134993975837745182) (lf 1543626759) (lf 1543626759)) (node (lf 129753983303820) (lf 7379517379178834346028) (lf 129753983303820) (lf 129753983303820)) (node (lf 102762974726248130400632852) (lf 127552744914956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 9597722761) (lf 756688302966538264) (lf 9597722761) (lf 9597722761)) (node (lf 93696104703966975552176150) (lf 13422461000) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321741) (lf 7674611236765148987428) (lf 6510321741) (lf 6510321741)) (lf 136905574121688)) (node (node (lf 720660063086346376) (lf 1134993975837704220) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926681115941660810297348) (lf 950340894765252622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1099008059235991600) (lf 16443547845) (lf 16443547845)) (lf 3227941)) (node (node (lf 1035927981128999074) (lf 1144050653250650140) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306155323533) (lf 14161674320) (lf 130306155323533) (lf 130306155323533)) (lf 62129722662989) (lf 3211625))) (node (node (node (lf 13490004103) (lf 1144013269854871604) (lf 13490004103) (lf 13490004103)) (node (lf 401449) (lf 900814489111822380) (lf 401449) (lf 401449)) (node (lf 1728663) (lf 738671705970737172) (lf 1728663) (lf 1728663)) (lf 68727597867093)) (node (node (lf 3422724115) (lf 6715371531134182948888) (lf 3422724115) (lf 3422724115)) (node (lf 3825639465) (lf 136353267253326) (lf 3825639465) (lf 3825639465)) (node (lf 1843423) (lf 129753378816036) (lf 1843423) (lf 1843423)) (lf 139105000128732)) (node (node (lf 1302559) (lf 94563637493788) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1098994317488193556) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 8560172060188781084734) (lf 15503777959) (lf 15503777959)) (lf 3178813)) (node (node (lf 57728185999397) (lf 810734799982854174) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 7674611221371986198536) (lf 131405532684431) (lf 131405532684431)) (lf 139104127590573) (lf 3342709)))) (node (node (node (node (lf 1597575) (lf 10201096216) (lf 1597575) (lf 1597575)) (node (lf 1053936882281627786) (lf 1080950779504394270) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085573321) (lf 87970325856268) (lf 123709085573321) (lf 123709085573321)) (lf 132507192058063)) (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 136351522422836) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564270233) (lf 91270202982438) (lf 14564270233) (lf 14564270233)) (lf 8523817079)) (node (node (lf 98966046916740) (lf 9297978751853001097240) (lf 98966046916740) (lf 98966046916740)) (node (lf 516127) (lf 1080977167783460942) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 7674728333653995716650) (lf 1892581) (lf 1892581)) (lf 3260675)) (node (node (lf 417827) (lf 17046683676) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 14161330214) (lf 128107132035209) (lf 128107132035209)) (lf 136904835899593) (lf 3375437))) (node (node (node (lf 9463472261) (lf 10939432988) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 131952670539816) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 1062926485121531916) (lf 1728595) (lf 1728595)) (lf 62129722695761)) (node (node (lf 2080497675) (lf 123158389325908) (lf 2080497675) (lf 2080497675)) (node (lf 99517749035156) (lf 136351656640566) (lf 99517749035156) (lf 99517749035156)) (node (lf 1810635) (lf 12751994942) (lf 1810635) (lf 1810635)) (lf 66528440393833)) (node (node (lf 12282224791) (lf 1116976278525345816) (lf 12282224791) (lf 12282224791)) (node (lf 175926021652528) (lf 950337596096102412) (lf 175926021652528) (lf 175926021652528)) (node (lf 7047258149) (lf 936853181466918960) (lf 7047258149) (lf 7047258149)) (lf 3408153)) (node (node (lf 99517413499013) (lf 1080977167783411740) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551710789) (lf 116012436029496) (lf 59928551710789) (lf 59928551710789)) (lf 7449960523) (lf 3318163))) (node (node (node (lf 13355786375) (lf 1080971124227833896) (lf 13355786375) (lf 13355786375)) (node (lf 4228259883) (lf 9150404810258172526636) (lf 4228259883) (lf 4228259883)) (node (lf 778263) (lf 81373390077966) (lf 778263) (lf 778263)) (lf 132507124990160)) (node (node (lf 14026924169) (lf 918817891967795224) (lf 14026924169) (lf 14026924169)) (node (lf 1107986125593821334) (lf 138551887888456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369941) (lf 855774093315014692) (lf 8389369941) (lf 8389369941)) (lf 8523833451)) (node (node (lf 972865490711134344) (lf 927833887449874460) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8412634141899923931268) (lf 1044951121556996110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 11945836594) (lf 7449944167) (lf 7449944167)) (lf 3162411)) (node (node (lf 1384489) (lf 8264898036627138740254) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 15570985064) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 110016824868412175078228012) (lf 3195245))) (node (node (node (lf 11342520453) (lf 13423370312) (lf 11342520453) (lf 11342520453)) (node (lf 7583703085) (lf 8855364991469339918380) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002143725928598) (lf 1062930883168043028) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 112434676557187077582389300)) (node (node (lf 12013707411) (lf 9150341748868272947224) (lf 12013707411) (lf 12013707411)) (node (lf 3825541145) (lf 16107044948) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 855775192826642470) (lf 1843297) (lf 1843297)) (lf 2089087)) (node (node (lf 88521357615247) (lf 1144008871808172060) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259986953) (lf 14161281080) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 8707800059272789360708) (lf 66527500738633) (lf 66527500738633)) (lf 3440961)) (node (node (lf 89464347826477860678582308) (lf 7379517371482252951582) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8781650092566125265038) (lf 882780298319101960) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9298240007368016167084) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 1080947480969371672) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 98967321215016) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 738667307924226060) (lf 15101206735) (lf 15101206735)) (lf 9372026984762366017742)) (node (node (lf 1155085) (lf 16912769148) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 8265060178308352278580) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007709) (lf 10737877040) (lf 1007709) (lf 1007709)) (lf 8523800679)) (node (node (lf 1677910023) (lf 10201235480) (lf 1677910023) (lf 1677910023)) (node (lf 8523341879) (lf 14160748592) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 114360618450986) (lf 1876131) (lf 1876131)) (lf 3514795)) (node (node (lf 1466531) (lf 1080973869248479260) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 116011227922480) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136905372803241) (lf 3440975))) (node (node (node (lf 10000375941) (lf 138549404860444) (lf 10000375941) (lf 10000375941)) (node (lf 7315234829) (lf 1080956277062533160) (lf 7315234829) (lf 7315234829)) (node (lf 1728707) (lf 936825693676175372) (lf 1728707) (lf 1728707)) (lf 13577312605488510992464)) (node (node (lf 10671480971) (lf 1080987068958376032) (lf 10671480971) (lf 10671480971)) (node (lf 1098977826827436180) (lf 9298077847537477845046) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056403) (lf 13959954512) (lf 2056403) (lf 2056403)) (lf 13872496543863466033208)) (node (node (lf 10330428896601853558792) (lf 810734797835190300) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630403) (lf 116007872430092) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 936856480001851440) (lf 6778560549) (lf 6778560549)) (lf 3375389)) (node (node (lf 8412490009117514285188) (lf 131948912214044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 134154579509304) (lf 59928820162573) (lf 59928820162573)) (lf 16846282987) (lf 3473761))) (node (node (node (lf 13356032135) (lf 12080021539) (lf 13356032135) (lf 13356032135)) (node (lf 3288653839) (lf 112161729380396) (lf 3288653839) (lf 3288653839)) (node (lf 103367511432038938879508502) (lf 7010564466812788293646) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8255332403)) (node (node (lf 14027071629) (lf 1134990677302804504) (lf 14027071629) (lf 14027071629)) (node (lf 31339772813337) (lf 123158993305676) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305037) (lf 11006246948) (lf 15101305037) (lf 15101305037)) (lf 17114816755)) (node (node (lf 2080595987) (lf 1134999473395925020) (lf 2080595987) (lf 2080595987)) (node (lf 5302198343) (lf 950349691261059092) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 1062957271447273528) (lf 16040927463) (lf 16040927463)) (lf 3227955)) (node (node (lf 31339370061863) (lf 7379472335485979164702) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898083468) (lf 15973638254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127639725) (lf 3285391))) (node (node (node (lf 13490135177) (lf 1335380) (lf 13490135177) (lf 13490135177)) (node (lf 11289920813158069854242) (lf 9150593961442522431532) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 8120901717) (lf 9932570644) (lf 8120901717) (lf 8120901717)) (lf 139104664576181)) (node (node (lf 29139004497941) (lf 8855211858086892765208) (lf 29139004497941) (lf 29139004497941)) (node (lf 94300641405253634983526424) (lf 131956428636256) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1585320401457348688) (lf 855775192826708006) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104918) (lf 1144013269854748700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874249) (lf 134154579869812) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 129755526299716) (lf 66527500509225) (lf 66527500509225)) (lf 3547567)) (node (node (lf 128104447402149) (lf 112160789856286) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 9127198728) (lf 53331750412365) (lf 53331750412365)) (lf 69826572574823) (lf 3219847))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 136350046027806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 8707745983091911983112) (lf 53331750395977) (lf 53331750395977)) (lf 8523735147)) (node (node (lf 2885804043) (lf 15033172035) (lf 2885804043) (lf 2885804043)) (node (lf 133602945163411) (lf 9371765743541136310324) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120901705) (lf 747687708834709540) (lf 8120901705) (lf 8120901705)) (lf 1135043461982863588)) (node (node (lf 83417800140907063963435012) (lf 7600869289869380583448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1024045) (lf 138554572243056) (lf 1024045) (lf 1024045)) (node (lf 1013431976714764496) (lf 855777391849898026) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1148555360443547838)) (node (node (lf 123705863954585) (lf 13690830876) (lf 123705863954585) (lf 123705863954585)) (node (lf 110514274869385) (lf 1062965521542905892) (lf 110514274869385) (lf 110514274869385)) (lf 132506789404873) (lf 3342661))) (node (node (node (lf 4630585349) (lf 89620801110044) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 9150404808059149271080) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 8707628891700623392780) (lf 132506252353741) (lf 132506252353741)) (lf 1144045712696983758)) (node (node (lf 112711552835723) (lf 17046683715) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557072917) (lf 9371954894725486215220) (lf 3557072917) (lf 3557072917)) (node (lf 679963) (lf 1098976176351641650) (lf 679963) (lf 679963)) (lf 16712130743)) (node (node (lf 10268893331) (lf 139648178307096) (lf 10268893331) (lf 10268893331)) (node (lf 17047216310) (lf 116007603929096) (lf 17047216310) (lf 17047216310)) (node (lf 1990891) (lf 104457765847088) (lf 1990891) (lf 1990891)) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 112155823800348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 130856044576816) (lf 13893214411) (lf 13893214411)) (lf 8855486620552901755048) (lf 3391829))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (node (lf 95119165653132) (lf 8855247897879028072492) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327135043605) (lf 107761535320076) (lf 64327135043605) (lf 64327135043605)) (lf 132507192107241)) (node (node (lf 113810124955787) (lf 1135043453861691459) (lf 113810124955787) (lf 113810124955787)) (node (lf 93694038668630720082395158) (lf 9298239977124063477814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956932425629850) (lf 8560036937906308562980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905708437720)) (node (node (lf 10330573028832560971784) (lf 86867055984668) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 46734143692805) (lf 1071972719187050508) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 13959299120) (lf 16443613413) (lf 16443613413)) (lf 3473695)) (node (node (lf 100616656707719) (lf 1135039055815114780) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713566560397) (lf 14161576004) (lf 112713566560397) (lf 112713566560397)) (lf 9224444023324234301610) (lf 3195235))) (node (node (node (lf 79791760605869319544422404) (lf 1008905279020490804) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449600015) (lf 136350985551916) (lf 7449600015) (lf 7449600015)) (node (lf 1777815) (lf 1071944682177413140) (lf 1777815) (lf 1777815)) (lf 9224480056519836713138)) (node (node (lf 114359947870348) (lf 711652309645639704) (lf 114359947870348) (lf 114359947870348)) (node (lf 31339772715033) (lf 13825114190) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 104464611000356) (lf 778319) (lf 778319)) (lf 139104664527069)) (node (node (lf 1946378261) (lf 900814488306286620) (lf 1946378261) (lf 1946378261)) (node (lf 15503843527) (lf 1044951121959649300) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 1062977062656868408) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 26940786647049) (lf 9150359766565317345310) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 10738532360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104396091565) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 10994736873683535806474) (lf 8855337962174994251806) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858317001) (lf 81373255860236) (lf 114912858317001) (lf 114912858317001)) (lf 140203907735787)) (node (node (lf 13624254603) (lf 16107044931) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177395601554) (lf 12080283700) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711950553) (lf 90170691354660) (lf 16711950553) (lf 16711950553)) (lf 1135041812513980596)) (node (node (lf 83572884127876) (lf 100065759117336) (lf 83572884127876) (lf 83572884127876)) (node (lf 516151) (lf 139654889193596) (lf 516151) (lf 516151)) (node (lf 1013431976446263456) (lf 11408900138) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162371)) (node (node (lf 303139) (lf 16107044892) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 116009617260582) (lf 119310502109321) (lf 119310502109321)) (lf 128108608430249) (lf 3424585))) (node (node (node (lf 2483200005) (lf 548892) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 113260972589096) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 882782497342357516) (lf 15101206729) (lf 15101206729)) (lf 62129856946225)) (node (node (lf 112711552835717) (lf 1135019267223158860) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573477) (lf 12214501430) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608356753915930) (lf 130852622024760) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114783927)) (node (node (lf 10671546515) (lf 8265060162915189489688) (lf 10671546515) (lf 10671546515)) (node (lf 516153) (lf 1062965519663857672) (lf 516153) (lf 516153)) (node (lf 8929278100447367282850) (lf 129749620293680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077)) (node (node (lf 125905692598437) (lf 1135019264605519900) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893197963) (lf 1062965522482430002) (lf 13893197963) (lf 13893197963)) (lf 7449976939) (lf 3490135))) (node (node (node (lf 4764852231) (lf 1134993975838007326) (lf 4764852231) (lf 4764852231)) (node (lf 1062944631225090188) (lf 7527091331768779194412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 729159) (lf 9003074034455920082956) (lf 729159) (lf 729159)) (lf 1085498367919587536)) (node (node (lf 10805698701) (lf 774702701744455704) (lf 10805698701) (lf 10805698701)) (node (lf 93696104730989123407757334) (lf 123158724870216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 8707628904894762926116) (lf 8389402717) (lf 8389402717)) (lf 2056315)) (node (node (lf 7969714099905612644488) (lf 11274616860) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 112713432342661) (lf 950349690858405902) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 15838576688) (lf 16443547813) (lf 16443547813)) (lf 3309861)) (node (node (lf 1035920284480454790) (lf 1144052852273938460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 1062977069569114216) (lf 130305886822541) (lf 130305886822541)) (lf 68727060930637) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 13087719478) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583703081) (lf 8265042159511796252716) (lf 7583703081) (lf 7583703081)) (node (lf 2023623) (lf 738671706507608084) (lf 2023623) (lf 2023623)) (lf 66528306045013)) (node (node (lf 3422740499) (lf 92369177608216) (lf 3422740499) (lf 3422740499)) (node (lf 3825639449) (lf 138552290541646) (lf 3825639449) (lf 3825639449)) (node (lf 1827023) (lf 134151425392676) (lf 1827023) (lf 1827023)) (lf 139105000063196)) (node (node (lf 10551960982613777399830) (lf 1080958476085461020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 14161182740) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 107764890763326) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935)) (node (node (lf 31339370061833) (lf 8264952079822667284510) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297862) (lf 8560054936911655288840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 130307497500845) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 13087473688) (lf 1204363) (lf 1204363)) (node (lf 1053936882281627786) (lf 1144001175227105310) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595529) (lf 936836692819181580) (lf 132505178595529) (lf 132505178595529)) (lf 140203907735759)) (node (node (lf 11476885643) (lf 16643981379) (lf 11476885643) (lf 11476885643)) (node (lf 3557187621) (lf 138550545711156) (lf 3557187621) (lf 3557187621)) (node (lf 16711884953) (lf 1044926383753330726) (lf 16711884953) (lf 16711884953)) (lf 8121147447)) (node (node (lf 98966248267908) (lf 109961363914776) (lf 98966248267908) (lf 98966248267908)) (node (lf 1040447) (lf 1080987063388209236) (lf 1040447) (lf 1040447)) (node (lf 1925349) (lf 8560172049193664806954) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 1351843) (lf 918844280247222300) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769540) (lf 14161362986) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136904835899561) (lf 3391821))) (node (node (node (lf 10000343173) (lf 13086916636) (lf 10000343173) (lf 10000343173)) (node (lf 3020201997) (lf 136350717116456) (lf 3020201997) (lf 3020201997)) (node (lf 696403) (lf 1098955282677366796) (lf 696403) (lf 696403)) (lf 62129722695729)) (node (node (lf 43432789794827) (lf 131954482479188) (lf 43432789794827) (lf 43432789794827)) (node (lf 134152566751396) (lf 138550679928886) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056413) (lf 936856485370658884) (lf 2056413) (lf 2056413)) (lf 66528306077753)) (node (node (lf 12282159239) (lf 1143997876692221976) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 950340894631034892) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1044939574134423600) (lf 7315693637) (lf 7315693637)) (lf 3424537)) (node (node (lf 125906229502117) (lf 1135020364117164060) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 127557509644344) (lf 42336231399437) (lf 42336231399437)) (lf 16040960235) (lf 3375457))) (node (node (node (lf 11208351879) (lf 1135014319756378152) (lf 11208351879) (lf 11208351879)) (node (lf 3288686607) (lf 9297978762848117375020) (lf 3288686607) (lf 3288686607)) (node (lf 974919) (lf 7010510423617259749390) (lf 974919) (lf 974919)) (lf 132507124957392)) (node (node (lf 14027071631) (lf 927825091356753944) (lf 14027071631) (lf 14027071631)) (node (lf 1107989974220062870) (lf 139651399532616) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820701) (lf 936838887815643172) (lf 6241820701) (lf 6241820701)) (lf 17114833147)) (node (node (lf 972865490711117960) (lf 92364614205468) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026930679425286276) (lf 1071972719321268238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 134152364916786) (lf 7047274567) (lf 7047274567)) (lf 3244331)) (node (node (lf 26940786663461) (lf 6641602572536254922782) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 1071986467847127148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104396091627) (lf 3244397))) (node (node (node (lf 13490004101) (lf 13691805772) (lf 13490004101) (lf 13490004101)) (node (lf 7583703081) (lf 1008900880974118956) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 9932505108) (lf 1777753) (lf 1777753)) (lf 112434676543674628493180980)) (node (node (lf 7748434236364146507923) (lf 6715389545532692463640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 16643981396) (lf 8120639529) (lf 8120639529)) (node (lf 12986944728738600517712) (lf 1044926379994775590) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902529118)) (node (node (lf 105014166282391) (lf 12080021532) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729796874309) (lf 14966587448) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 8781587035567761784900) (lf 66528037642313) (lf 66528037642313)) (lf 3473729)) (node (node (lf 89464347826474012186542088) (lf 7600878300367170224158) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8781650092016033906830) (lf 936823494652854280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8855504637150434525356) (lf 3449251)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080971123154092056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288703019) (lf 8264952085320225423400) (lf 3288703019) (lf 3288703019)) (node (lf 16174948559) (lf 8707601870102859120652) (lf 16174948559) (lf 16174948559)) (lf 1144046262788374758)) (node (node (lf 9887652997285959254020) (lf 16912449603) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825639461) (lf 9371864822732938641460) (lf 3825639461) (lf 3825639461)) (node (lf 761883) (lf 104464342564912) (lf 761883) (lf 761883)) (lf 8523800631)) (node (node (lf 3691192343) (lf 123155503644696) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672799) (lf 950336496316022792) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925351) (lf 8707908131370195288106) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 1351717) (lf 1117002666804314140) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 122608297689136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132506789159081) (lf 3457359))) (node (node (node (lf 11074117765) (lf 138551552344092) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 8855446054063609479208) (lf 95119232770189) (lf 95119232770189)) (node (lf 1990867) (lf 1062926485121597452) (lf 1990867) (lf 1990867)) (lf 13577312605488510992432)) (node (node (lf 13892706443) (lf 1144037463741677664) (lf 13892706443) (lf 13892706443)) (node (lf 134152566636692) (lf 9298086854736732602422) (lf 134152566636692) (lf 134152566636692)) (node (lf 1728667) (lf 15570567272) (lf 1728667) (lf 1728667)) (lf 13872496543862660726840)) (node (node (lf 10330573011789929414664) (lf 10603446300) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1663171) (lf 950367282910494732) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1044942872669356080) (lf 15906709733) (lf 15906709733)) (lf 3391773)) (node (node (lf 8412526037914533249156) (lf 138546787287068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551661581) (lf 1728568) (lf 59928551661581) (lf 59928551661581)) (lf 16040943819) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 12080930868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449485351) (lf 113261241024556) (lf 7449485351) (lf 7449485351)) (node (lf 1777875) (lf 855761998687174670) (lf 1777875) (lf 1777875)) (lf 16577896691)) (node (node (lf 14027071625) (lf 1143997876691763224) (lf 14027071625) (lf 14027071625)) (node (lf 66524279136309) (lf 131955086458956) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 97867541135396) (lf 16980386013) (lf 16980386013)) (lf 17114816747)) (node (node (lf 2080595979) (lf 1144006672784883740) (lf 2080595979) (lf 2080595979)) (node (lf 98531217785703672605851654) (lf 950350790772703252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 13153894456) (lf 16577798375) (lf 16577798375)) (lf 3309875)) (node (node (lf 26940786663433) (lf 7527046288075924013086) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465414) (lf 16376291444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 130307900154029) (lf 3375473))) (node (node (node (lf 13490266249) (lf 688195) (lf 13490266249) (lf 13490266249)) (node (lf 11289920812058490978322) (lf 9372062976718496792620) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5973385241) (lf 107762072190996) (lf 5973385241) (lf 5973385241)) (lf 139104933028069)) (node (node (lf 46731190542357) (lf 9150359763266782461976) (lf 46731190542357) (lf 46731190542357)) (node (lf 434221) (lf 136354475212896) (lf 434221) (lf 434221)) (node (lf 1585320401457315920) (lf 1044926379994841126) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843104910) (lf 12214255644) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877828) (lf 950350791846445092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 127557308317776) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821)) (node (node (lf 128104447402121) (lf 113260301500446) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434573) (lf 855758700152291336) (lf 62127843434573) (lf 62127843434573)) (lf 69826572574799) (lf 3391869))))) (node (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 127554691580040) (lf 138549069316126) (lf 127554691580040) (lf 127554691580040)) (node (lf 62127843418185) (lf 114358336749576) (lf 62127843418185) (lf 62127843418185)) (lf 69826438291535)) (node (node (lf 9597722763) (lf 15033983072) (lf 9597722763) (lf 9597722763)) (node (lf 819754100241744018) (lf 109963242962996) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5973286937) (lf 765702107344224292) (lf 5973286937) (lf 5973286937)) (lf 9298276040563618513076)) (node (node (lf 83418980840616371454885892) (lf 8264952076524132401176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1024029) (lf 139654083887216) (lf 1024029) (lf 1024029)) (node (lf 8302034753247350751392) (lf 936842186350526506) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1148555359906676926)) (node (node (lf 15100813471) (lf 13825064988) (lf 15100813471) (lf 15100813471)) (node (lf 128107132035271) (lf 1071972720797663268) (lf 128107132035271) (lf 128107132035271)) (lf 132506789404841) (lf 3293511))) (node (node (node (lf 1409392645) (lf 107214597963804) (lf 1409392645) (lf 1409392645)) (node (lf 3020251149) (lf 9297978760649094119464) (lf 3020251149) (lf 3020251149)) (node (lf 15101206733) (lf 93467883945996) (lf 15101206733) (lf 15101206733)) (lf 1974385)) (node (node (lf 11610988677) (lf 17047249022) (lf 11610988677) (lf 11610988677)) (node (lf 7852171301) (lf 9372080995515052818484) (lf 7852171301) (lf 7852171301)) (node (lf 1007691) (lf 104464342564920) (lf 1007691) (lf 1007691)) (lf 17114783987)) (node (node (lf 10671562903) (lf 7527172385566955733016) (lf 10671562903) (lf 10671562903)) (node (lf 139650796011678) (lf 116007603994632) (lf 139650796011678) (lf 139650796011678)) (node (lf 1925315) (lf 107756703383600) (lf 1925315) (lf 1925315)) (lf 3244301)) (node (node (lf 88255274414894044026257412) (lf 1008918473160097820) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15772262603) (lf 134154579509296) (lf 15772262603) (lf 15772262603)) (lf 9150634525732254580904) (lf 3473749))) (node (node (node (lf 1006706695) (lf 10603749406) (lf 1006706695) (lf 1006706695)) (node (lf 129753983303844) (lf 9371756731943835041836) (lf 129753983303844) (lf 129753983303844)) (node (lf 102762974726248130400632900) (lf 114358605185036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192107217)) (node (node (lf 113810124955783) (lf 1144052856904466556) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407855654) (lf 9298276005921082507318) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 91270471270436) (lf 1810525) (lf 1810525)) (lf 1121531563521933528)) (node (node (lf 88520954912905) (lf 1080950779503951900) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042086981) (lf 1098994316951322636) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1062977062656868400) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 127005875314855) (lf 1144046255204073500) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306155323589) (lf 1062965524495695952) (lf 130306155323589) (lf 130306155323589)) (lf 1941613) (lf 3309923))) (node (node (node (lf 10268778631) (lf 1080971125033140276) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567661961254) (lf 138550008840236) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1728711) (lf 1098966279941685268) (lf 1728711) (lf 1728711)) (lf 2007157)) (node (node (lf 114359947870344) (lf 8264852997332330070040) (lf 114359947870344) (lf 114359947870344)) (node (lf 66524279136297) (lf 123159127523406) (lf 66524279136297) (lf 66524279136297)) (node (lf 1040479) (lf 114360215797796) (lf 1040479) (lf 1040479)) (lf 1139548161054703836)) (node (node (lf 1946329101) (lf 918828887084204060) (lf 1946329101) (lf 1946329101)) (node (lf 13893165191) (lf 1062965520469164052) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 15570108472) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 57727649128485) (lf 9371720695450234617886) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 90169080578056) (lf 131405666967695) (lf 131405666967695)) (lf 132507057627309) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 107212584484888) (lf 1138823) (lf 1138823)) (node (lf 94569476931722) (lf 9298059819944828796958) (lf 94569476931722) (lf 94569476931722)) (node (lf 132505178595533) (lf 738678309214519308) (lf 132505178595533) (lf 132505178595533)) (lf 132507192090831)) (node (node (lf 10403045515) (lf 16107724912) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 15101272217) (lf 1044925284241702948) (lf 15101272217) (lf 15101272217)) (lf 1135043461982748852)) (node (node (lf 98966248267922) (lf 819738700702728216) (lf 98966248267922) (lf 98966248267922)) (node (lf 4228309023) (lf 1080973869248577608) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 8707718980185845383210) (lf 942187) (lf 942187)) (lf 3195139)) (node (node (lf 319523) (lf 16643981340) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 1044951123167608870) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803301) (lf 3457353))) (node (node (node (lf 4630683653) (lf 1597468) (lf 4630683653) (lf 4630683653)) (node (lf 3288702989) (lf 11274977320) (lf 3288702989) (lf 3288702989)) (node (lf 16174948553) (lf 936825693676109836) (lf 16174948553) (lf 16174948553)) (lf 62129856913457)) (node (node (lf 918828891447050372) (lf 1135019269370642508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 123157516910646) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 134151156957240) (lf 1827037) (lf 1827037)) (lf 16577781943)) (node (node (lf 12282159251) (lf 1008889885857841176) (lf 12282159251) (lf 12282159251)) (node (lf 516145) (lf 1071972718918615048) (lf 516145) (lf 516145)) (node (lf 7315726437) (lf 458800) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 99517145063557) (lf 1144026463994478620) (lf 99517145063557) (lf 99517145063557)) (node (lf 8634004080183119200394) (lf 14161428530) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742763) (lf 3359067))) (node (node (node (lf 9597689991) (lf 11275624488) (lf 9597689991) (lf 9597689991)) (node (lf 129753983254668) (lf 7600878308063751618604) (lf 129753983254668) (lf 129753983254668)) (node (lf 974937) (lf 129751768203276) (lf 974937) (lf 974937)) (lf 132507124990184)) (node (node (lf 14026924173) (lf 10200776728) (lf 14026924173) (lf 14026924173)) (node (lf 105015642841255) (lf 131954818023496) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321693) (lf 93469494558756) (lf 6510321693) (lf 6510321693)) (lf 8523849851)) (node (node (lf 972865490711134356) (lf 900812289282998300) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026932878649893058) (lf 116008006582286) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 15972810800) (lf 15369543845) (lf 15369543845)) (lf 3326245)) (node (node (lf 8486322021408760414342) (lf 92369580261406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960629901) (lf 1071984268823871592) (lf 130306960629901) (lf 130306960629901)) (lf 62129722466349) (lf 3342697))) (node (node (node (lf 110512261111943) (lf 1135014320695902262) (lf 110512261111943) (lf 110512261111943)) (node (lf 925745) (lf 8265060173910305767468) (lf 925745) (lf 925745)) (node (lf 1630359) (lf 9002749779680795328532) (lf 1630359) (lf 1630359)) (lf 66528305913909)) (node (node (lf 3422773267) (lf 756688305919426584) (lf 3422773267) (lf 3422773267)) (node (lf 8120639541) (lf 139651802185806) (lf 8120639541) (lf 8120639541)) (node (lf 2089183) (lf 93469628776486) (lf 2089183) (lf 2089183)) (lf 1139548161054703836)) (node (node (lf 10551960982613777399822) (lf 1116987273641295900) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 14161281072) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 8560226103384309628990) (lf 1908841) (lf 1908841)) (lf 3375425)) (node (node (lf 57728186064937) (lf 9371756724247253647390) (lf 57728186064937) (lf 57728186064937)) (node (lf 8191291231262545068174) (lf 93467615510536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104127393965) (lf 3375481)))) (node (node (node (node (lf 1597579) (lf 1008913529116033048) (lf 1597579) (lf 1597579)) (node (lf 128654337392778) (lf 9298239963929923944478) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448521) (lf 10738565132) (lf 14027448521) (lf 14027448521)) (lf 140203773485263)) (node (node (lf 13624500363) (lf 16644595832) (lf 13624500363) (lf 13624500363)) (node (lf 3557187605) (lf 139650057355316) (lf 3557187605) (lf 3557187605)) (node (lf 761939) (lf 11141382182) (lf 761939) (lf 761939)) (lf 8523800691)) (node (node (lf 1237015) (lf 112160387203096) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 1144046255204073556) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 107763548586026) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 1368227) (lf 927851479636181020) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 116010422517808) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108474212521) (lf 3457357))) (node (node (node (lf 11074084997) (lf 123158389325852) (lf 11074084997) (lf 11074084997)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (node (lf 942163) (lf 9395634188) (lf 942163) (lf 942163)) (lf 62129722499121)) (node (node (lf 2080497671) (lf 138549404860500) (lf 2080497671) (lf 2080497671)) (node (lf 134152566751380) (lf 139650191573046) (lf 134152566751380) (lf 134152566751380)) (node (lf 1810587) (lf 13154648132) (lf 1810587) (lf 1810587)) (lf 13872496543863466164312)) (node (node (lf 1253401) (lf 756691601501437980) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 950350790235832332) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1062953972912341040) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 6641602578041397330052) (lf 1144027563506122780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162629) (lf 129756532932664) (lf 59928820162629) (lf 59928820162629)) (lf 16846266603) (lf 3408225))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 13355835527) (lf 13355835527)) (node (lf 7449485355) (lf 9371765739143089799212) (lf 7449485355) (lf 7449485355)) (node (lf 581655) (lf 765690005736996878) (lf 581655) (lf 581655)) (lf 132506990739664)) (node (node (lf 10805682313) (lf 83568521084952) (lf 10805682313) (lf 10805682313)) (node (lf 9076653868811560468630) (lf 113263388508236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 1044925280483147812) (lf 8389369933) (lf 8389369933)) (lf 16980599027)) (node (node (lf 1269787) (lf 1080956277062172700) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 14161133582) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 12751192120) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 31338833174565) (lf 6715389548831227346974) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132620) (lf 1099008065611399276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057873069) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 13826023502) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466419) (lf 1116987273641623596) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 97866467393556) (lf 6510288981) (lf 6510288981)) (lf 139104933028083)) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 16912449620) (lf 8120639513) (lf 8120639513)) (node (lf 12986944728738600517712) (lf 1071947978161651750) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902398014)) (node (node (lf 105014166282383) (lf 918833285130780700) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535120437257) (lf 116011631378500) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 114362363281476) (lf 66528037642281) (lf 66528037642281)) (lf 3506497)) (node (node (lf 89464347826477860678582280) (lf 819741999237611550) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1712209) (lf 1044909887320358920) (lf 1712209) (lf 1712209)) (lf 9298226494919463764140) (lf 3506553)))) (node (node (node (node (lf 872488965) (lf 1135014318682636312) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 8855247895680004816936) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 90169349013516) (lf 123709085556937) (lf 123709085556937)) (lf 1080995317913796814)) (node (node (lf 9887797121270128132100) (lf 16913031292) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825639445) (lf 8265069185507607035956) (lf 3825639445) (lf 3825639445)) (node (lf 1007711) (lf 114359947362352) (lf 1007711) (lf 1007711)) (lf 16712130803)) (node (node (lf 2080563219) (lf 131951596797976) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 1004379691844468744) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 127554758180906) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 29140078370853) (lf 1135017065582231580) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443753096) (lf 116011630624816) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136904835670185) (lf 3490127))) (node (node (node (lf 13221601413) (lf 774708756708950046) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 9298167911833444024360) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 9395699724) (lf 1728659) (lf 1728659)) (lf 13577312605488510795824)) (node (node (lf 10671480967) (lf 1135039060579942512) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 1135007169977679926) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 15839002732) (lf 2056395) (lf 2056395)) (lf 13872496542763149099064)) (node (node (lf 10330573028832560988180) (lf 900806791724777500) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1613893) (lf 950373879980359692) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1062957271447273520) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 8412526040113556504708) (lf 139646433132572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947140) (lf 14966833214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943787) (lf 3514795))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (node (lf 7449485327) (lf 11543412780) (lf 7449485327) (lf 7449485327)) (node (lf 1827033) (lf 738678309751390228) (lf 1827033) (lf 1827033)) (lf 16443662515)) (node (node (lf 87970460827784) (lf 6346391613663047041048) (lf 87970460827784) (lf 87970460827784)) (node (lf 3825655849) (lf 136353133035596) (lf 3825655849) (lf 3825655849)) (node (lf 16980353229) (lf 1044925280483213348) (lf 16980353229) (lf 16980353229)) (lf 2072701)) (node (node (lf 10671579283) (lf 810742494416699420) (lf 10671579283) (lf 10671579283)) (node (lf 13893181639) (lf 116008409235476) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 1044949469739221048) (lf 15638257863) (lf 15638257863)) (lf 3326259)) (node (node (lf 57727649128487) (lf 7600833264370896437278) (lf 57727649128487) (lf 57727649128487)) (node (lf 100948774286038799349235726) (lf 630578717843881992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104396091621) (lf 3457393))) (node (node (node (lf 110512261243017) (lf 1597524) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617462112403) (lf 100067638165556) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288969) (lf 114359142055956) (lf 6510288969) (lf 6510288969)) (lf 139104933028021)) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (node (lf 434205) (lf 138553498501216) (lf 434205) (lf 434205)) (node (lf 123709890961569) (lf 11140530214) (lf 123709890961569) (lf 123709890961569)) (lf 140204578824383)) (node (node (lf 8191210140627843072142) (lf 927841584031383580) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 116009482977316) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 129756331606096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227973)) (node (node (lf 128104447385737) (lf 10603888670) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412361) (lf 9127264264) (lf 53331750412361) (lf 53331750412361)) (lf 8523751535) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p25610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ac0c285089dbb17fc32086fb1c6e1f7276dc26b1d891f7e3f087de9c0b11947024ec589c63b1276cc7bd0f7e1ddc76bc26b062a0cca767c67f0dd23b3c3624ed584d60c547684ed388fa3a42765c12709e2060c0bc8153029e02ec7654ed19d3a39e2767c5df0baa399a766c4df0dd93b2e0848ea89d870bd476147c990061dbc3f7873106661af40f8814281db144407687c90eda1d7a764c1c305993b1e20a8da29d8b3a747474ec384d60cca760c4df0ddd36662738d989d7f3aac35d4ebd874a131275dc4811b1219bc7014e3989c613343678e389d731cfc400816d09561bda75bc4d501fa046470d4d999b3205b275ac6ad1d2713bc7494eb3886a19ac2254eb182da37fc1994e4589d614262478508895f12dc2578e449d5f01ec6d44ead89d63a32755cda50fe13aa6038806700393a9e21a8341088d1d8640187609d4b1fc435d4ea39c6e1fba3d4c8030f52116a750c6a71d3f1aac2964e9d9c7e0cca74dc4ab1c593a66275842b0916141274bc29519191de63bd87789d2b20243cec7e10f393a4e36a87049d2303f409f4e6589d20c747324e8f8902133c27c4e398dee38e427c4e8d8862142a076c2c7059a03b413e4e8b890a3a262ba86bc9d0f139c18f8e2889eb11fc20584f4881b030c2064e85883a0fca741c6cf1c593a0626d84250a0939f62c78e7d0a5939fe22b813c9cfb175436c86e69cf7150c0dc4e658d9e39946c34e79899e38aa729c76f0eee200c3df873f0f7a394c0b64e778bfe190273ace2b02321f040b687498ef61d22739c4db084e141a66ec2a719b939c63fa87629cdf133c2418e2b1cdb04fc735c7b91cd31fd439a4e678d461a7c2964e6582aa38b2731c76f0eee200c3df873f0f7a05b424e84f89bfb37f44004e618c2a0fb2723ce470e7d397e36e86db0a59397606183ee994f14f42f94c9d994e0cc464e4e5b8f7e1ef2120c4df0b6a1914120428781e60a1a6cecd9d027d396626e86ea9c1f163c7074e5785c20cca38cc55b0a7a1c6272ac5f90c81394e22884f88b031f2c2c04e518cf21a042964e4f84de0cca726c6a109de19dc33e86d50e06392e30686110a59392624a814e9c2f139c70b4e4790061ed2722c13302f5385e27c87b510061cfc4008e169c8712547064e4182c202ec0bc4e3d85da38f270dc47d086a386a3b3c77b0ecd38fe3de87bf0eed38f621a847d023203fc09f87310e66200c3ff873f0f4a05b424e844a9c7712442cc86c89c731ed471bc803100138d62cc86569c67137c2f186ec9c63139c34e83110ded38be3da8d889c5b139c34e831d0ded38ae24184f89c5317fc37c4e2789d6384a712c35f07391ff63ff87fc9c470e0c3c5c7a50ffe1e2a710c4d51c3f10d423b844b1c3b369c6c44e1b889604fc70cc7a50ffe1cca70bc16d08b21bda70ac7a50ffe1d02709c48d1c0d38462ad87029c1f1a8427785830a5a1b7430687029c1b04ac0a74e0b8cee19f429647478f7e1d1a704c6a50d891cf63ff873c9c0f13742844e0588e21b12701c6bb1c031ef43df87f69bff1cfc6fec8030edd37ee09586ad05a1069627786a10e0900c601881a49bf30bdc24481428ad7022c6e045698ad615a42394df78d5a1c126fac03b015d37ce3fb8df18f7e1cda2d1c53d0b45090629e85f4842b16e40458241042937be04a84c49bdb16e41084deb833637aa281c46108c6140a6f5c0f3055e37126f4c6a51bcf12442cf86c69bcb024410947838f661e0a3f5c335088a0d2a04ec08301391c6632285a48d971c643f546c38d86118c3654de38b6a17ca6f0c4df0dd51c3638680028e1f1c3c0014ddf8c5e15f23f4c5c109891f563f687d48fcf1f9c3fd87ca86af0ce41e683568eb31cac38ec7f90eb11c5e0a1871d0e71041e33a81070e2e1fa23e8c5110fa21fe43e146e98dd212d43784ddd86720d5a6edc05b08e537662ad85a49baf156c2d14dd580aa07326e1c1951b851f6638c87d887d70654022854f0379015e19d805707d615941b44dd3826a0b526e8c5b90425373e07582788ea70ce4022854f06a51cbe19c80450a9e0d5238bc7170e5d0f6e3fc875287ab0f6c25983d48e531ecc3944dcd8fda1dfa6e5c195008a153c0dd4dc98faa1d2e3f6874a805b14dc01681a69b8f170c04b82149b8b197c1454dc38a9a197c1458009037d37062df82129b7f200c39f48eb85ea0b8c17b88ea9b7b197c29f86849b7702442dc82169b731a4c35e8db786661fcc3fa87728a0713ac2818703097e0fb23c7c7e10f1d16ae275848b085a141a2d4c5ab0a2616a26dac4eb091a14226d1c4ed1b4536ce2df861e9acb170410946338c6618e431b8d648c6734ac3198d2c9b63365c0c08daf82c200721cfc39f08c20e626d6c5bd0b7613126d5c49302a136a624981529b4f1edc6d2c7ff0f491e7e1d183c08e371c6c3cf445388b2114c37b440d89da0d7c1d2840d07dd368e1af83f29b4313ac20f84db0a09367e1d283d08c4716fc10b46218c4614743104d9d8e7e200c3984d9b892a054a6ccc6f702ab1d1c3df880a82970554232814a9b2f04b40af81808bd314fc2d045d98bb217a42964d9593160c0c5304d9389d205646c54d918bb617ac2964d8f866a102c20483489b1b122417486ba9b170c3c6c34d8989c611dc26484f89b0f048c0b6408d890613d2044c089011a13126c2c18d0349) (q (ReplayFast.packedGroup 6 0x66410842138332084a1f8c4ed07e10fb627683ec87e713b41f943f589da0fd2385c4ef0e151c0e27787028e0f13bc383428b83360a2a146c19b05190a260cd82889e4f04ac6cd417f89e205fa0bcc4f102f105ee278817a82fb13c40be470589de1c12384c4ef0e11107e245841e834b1b540d24215833208526e3c1991b8d36862458da09b2f13c46cb4f258ade1b0a78fc6dd0db618447078e510d85060627881809e3b0a042964f0186c211ca046c11d0906138c0a18e6b01193bee2418ee31b113b9e1d283d69dc71c5c3e04edb89223b462cc86c09d47390400e4e9f9d461aea257c321095d3a4608e82cc9c231aac7084e818daa37da2eac5d51d411bc62ef86830de139e6276835f08e539062788e408fab11145d3441f89d6136c20f85068eff1f543bf4e6582b23992715c4eb1d0129d609581508f7b1a8436286c90cf2383a39fc78b06f91cd62718e2b0f7a1ee43df87f50fee1cd439f4a6f89c639e242bc0bb017e007239fc48905f201842bd8f308e6f200c39f8d8a89f3138c27c42e78e6e1b541738a6f14c2137417f86eb0cfe290a173ca6f14ea1cdc1738857143129ee274811902d9215e7808a6514c623dc530857704ea122426e88570ee61fd43f987350d7a11647488a5e90af216442b86d509de0ccc17f830b0dd61bb452187050e0e19ec34185b51d3d29be53a87370daa0b9c50c8a6f034a0c2c47b82f309c6298c47b82751da129d639b82e714f612542478a7514c13b6620586409cf7065473d4a7b8e6e29ec3508f150cfe0bfc5214e138aee3bea53dc2e70e6e29d42778f2514c129d650c8a6f94de0bd45324a6f89c61b542778a6514c6120474782750aee1ef476287bf06161fdc3f186bd0d7e1a443338a7b0bf21c2a39bc2e7143229bc53a873714de28641738e1314ea298c53488f714c209d417984dd05fe290c33f8f190dd6292436683111c623b566fe83329c27138c53488f705e63b5253acf0114ca298c53488f704ea15dc7714a6f94de29d42478a6094eb29bc53084eb1e4929be50c8a6f092a124c78e4a6f85ce286453782f505be0bac5328a1910ae298c53488591492290c13a86a5025619fc3638a5f0ade36243de87bf0fc629d42c985891c2639de36c86d70a59384e53d85f90bfa2974276835f08e612c425c86ef07da171c1fb864294f7190431e84090b8e3b0452d4a7594c6297c6c487bd0f7e1f8c33f86a50d8e15bc50c827514b2102c73b4a7188220f42537ca1914d2297c76c8d88873312dc26186ee85cf28641cc82e7092a1cde248848d0e6e29823c6c7f50f1929b677386c28f4b39ac09d477b8bbe3cca1ccc39905cd1ce624381428e6f138c47b8a5905e6018473c87b90fea1cd409d80fd14bd117e27581891c250e6642c885705fe3b3c52142e794323c7c1cc82e709163b6c53042e794323c7c1cc86d508c6117c381847505ce1cdc780861511ee296452f8a5d00c2112407e835b14b604ec1fc83410e720dfc3bd87908e6f1b54231845f0e0618542fc8475091e29b453d8a7514e215ec272835b089229bc1fc83a306820f743c4837c88931b54719439988ea118439b848b09263c045328a6911ee298452f8693099e10d407e8d890f6e1ef43dc87ff0f7e1fd43d287f70e6a112435e813b067e15bc02f842f07311cde7938f0108ea299453488f714b21a4c030857b0d7a297c3fb80fd0f7e1cdc09d4f27891e3c745304f1f94323ca478f8f2d14c23c9c76dca650daa3b6c6fb8f2e9e4f3cb453084e31e023c9c5324f3589ba3a32798cec902853ca650c8f1f1e523cc479a8f2d14c13cd676d8a649e6717542964edb89c61b5474787b510061cfc17a84ef13b2364c52486ad1db61c12798cedf14c23c7c79486d51bee28645328f2f89c60bd474787bd0f7e1ddc524826b061a0cca794ca191e523cb626e8e989e533ca45324f2b8bf215bc32a4f2994c20bd42718f279d1e1ef43df87771dae29a2792c1891c0d3c7e50c8f1f14c23c0e27584dd1e053c8e35e87ef1003200c27388010ded3c862758e069e3f3c74173c6d514b211fc27784e314ca0bd4747857b0f6a1ef440187bf0e7e1fdc35e82e70d22116452487051bee0c2c4ec815902d93c7678e8a588eb71fb43ad4f1d88fe138c5328a6905ea3a3c2bd86931e37380435e4f198d4a3c5e33f86c49e2b12543624e2989ce38a270bce1708a2113c6cc4f138d4a1b22788c67f0d853a3627581871d193c3e27786150e061c1c35683229cbb13c41af84171cb90b9e1738f0d8d2a1af26fbc4f1064237da785c4f10c2a030c381846d1d091e263cc87889e1302a400e4f07886a1122782c4eb1e0710c42824f0185ea0bcc47e4eff89aa3bf607e8e1a9d6313a47584efb89d20ccc3b7877310061fd439f87f302da3b2622c86bc8ec71d0c3fa87631d913be617a83329def0d6c1c04ef5831216aa120c2410dd13bce16f827506653bc635086c49d7312dc37747c9862e1a4c17a84e9023212243e48eb89ddf1d0c73882cc8e2b000c3d987149ddb133c0ac8e7589d239d26e0c1991b813bae29e852c9dd3046409f4ee78c8a1ba276dc30b1db5361e274831d1b0d3b9621a80f70895362e2748d8a9cc30d7c7304ee389120c546dc4edd8e621e6640187989ba3139c3498edc828b06646e8413b828a114409d4ee186363b2276fc4dd0a13) (ReplayFast.packedGroup 6 0x1b7436d90218ab614fc296501f9cbe1c0a74dc7651ce21d1c4038e9aa03b00f40df501b8d261aea2cbc58d0b2e14b280cc545202f16d4296501585f215dc35f50138b3e1b22808c1e51a5d403e30c86170a591e8638187050bf20c2c3d083e2818b058406281789fff15d4242869309ce0e8c1ad85fd07ba1e6c3ce8fff1012128c37a4d8782b2361a806c15902d9402e1b484729fff1e3422d8381022e3ffa3d0c7a10e9205ba804c7130fed401e2a5834ea00b1fdc801ce5b09f1400607b81509fff017c0a94ffd8256054a7fdc35f07d90f0e25383c29ff3396c27d45d58bbe17527fbc03f06a13fd626083d69fe7166c7884ff1807e152c1aa4fef86b63c2a7f6c4951fd7166c3644fe9899211dc20283411edd3dc67b8844a9fcf01540e84fe59f521bba6cfc40f1b3d3f8e35086c89fc30dd41bc8c069fbf391c27b4fdd9c2216923e8c0790295174e3e885d29fb71b547ecc6a10e053f5e03c81529fab118423781509fa716542964fd1892a0542347c35b0d1d3f3e2ce842f073e08240218fcd8a9e37726dec2b31b7a0af2238c47102a53f2e3ce87ba9f93049c0a94fc787f63c2a7e2c3bd0c853f0e18585f90e153f0629e8fbf8b6a17d27dec48b085614327ddc11d05d23b4a7dcc32102f53ede3ce88090df53ed62ad861e9c470d042688e231e0d3ece75f844a9f6300fc1a94faf87ba3a5437a4fad882a3e2273fc59b0d850e0e1c18381088a39fa7d5c1330d5a0c841684fa9897e0f627d3c1c70d5e15b27d2c09b07b13e8e35683210e153e863828703061617e40b883e11f3f1e743a24ee58cce3b927cec2f1027e3e6e22c86ba9f3312fc1eb83d1007e0d527cbc4dd0a093e5670c813a9f271aa414086649f23129c37a4f8f9b7e38dc74dce9b1b0d3e361d5860f07d91f2e2d6852f0afe17443d8c7b10f9537ce7c38df31e193e2e28f86848f171e2c2234f63825e3d8a6e0c0911b813df67c38df31b1938b618e8f7d1c5936b634986f687d336b41f483ae9e1b0ba47864f8986be0fba7c3c11d05d2050a7c2c6931c713e0e1ad83de9f031eac3e54f7f810e02ba401c13510053df64058f7b8e8e05c27bcc48d0a093dde23085049eeb13243358d891b4f369c2234f739e0e3dc66d287b709f11e5e1a08f07077e1e5c3d34f6f9e0e36943db84f68e7f13441a0873f1e0d18ee1ee863b0e371c6c3f14f6d825a00727b5c6930d9e1bda7b4c48309f93d9e248859f1d1f3a3c1cd4f658ade1b1a7b1c27f01e93d8675584469ebf0e941f64f5d8bf202c47adc35b07c53d6626e850a8d1f18041f146898d1e145c3444ea588fa19ac269844b1c36369422c8ea49eaf1234286436d8d2a11f421a866b09a636343f787f10f5236941b684469eab0e8c1ef4f5389ee369c2254f51825a03d27a7c56703a13d3636a87069cc7136407e8ed30682398a3d6c7150f593d2e53d874710163d262ff86fa9e8f122c2824f458c520f72764ce690f5e12247648ed29e87034403987e09ba707146e94f3b9e761ada7a0c66b1b193cfe022854f037d3cf670084fc9e7711541be4f398aea1afa79bc6151e1f1b543814f0b87460f72770c4cf1e613a3e23686c69d0b11b43644e7d874a0fba737c5ff06361bea731ce191e0d398626d85049ca717f41ee4e3d8a820d3a70fc1b1035e37726f6c30b03491c7e38887268e1f1a9436342e5804203e4031870f0e3d0236172808c80a7014c2394dcf8c0218fa6d8c35f072d200e097801c8f270ff42e683bf07ba1e643c947ff8b0639f23fdc4950f791fe67858f0e8feb138c73747f389c6398a3f6c4e31ca51f862788db08fb71a7477047d38992387a3e7c4e91c791f1e20a8e608f8b13b474240318a7600c23e1c4e31d1d1efe0cc8dec8f67064c6e7402d831a00b20b7c4e902dd13f627184fc84f7064c13d427d832609f213cc19304f108360c8820c86930cd41a4434b866a0d2a0d1c18d0345069e0c681a687bf13941ef444b886a112a223c435088d13ee27184fa8def139c37b417189d205c237cc4e70df11bd627386f48dfb139c37e43e589ca0f921f1c4e507c50f7627283dc87c313941f041a1831a0682389c7bf0e251c463f687108f571fec3d5470f8ff61c3a3d8c7fb0fa51e5e3f0879688b71fd422d47518fea1d423d7c7f50fe51e563ff87948f0f200c3c3475790061d5a3b6c76d0f9d1e163b6878486bb1ecc1ae47218f661c82396c7db0e5914463fc85108e1b1fe438645118f8614423d6c7c70a211eae3e28510895b1ec425647878f5e12b222dc7ab08b51c4e3d6845a86bb1e1c1ae40038e26000a388c711000513d627184f49e67048c0b6c4e902d93cc624184f789c613da797c12702f51bee27386fa9b1b1a546c64e1189de3842739c4eb1ce53c4e24a8f12850f066c1434e0789de381a6f2c1991bc937560cb8dd48ad706642b54dbb833236ea6e2c19b1b89370e1568dc29e53159c6d94d6583323592311c1990c4506fe0ca81be837b06540de434f86720d3a1aac33906a9199621e866481eb10fc07a41b9832a06e20ddc195037506de0ca81b6839f065c0e741d1832e0742107c199041d142e275850a8a0f13ac283450589d614120e6c1970399072e0cb81ca8393065c0e443af867a0eba1a8c33906a10d4e19c835287df13b41f7450d89d614321b4c33b06d1085e0cc82168423))) (q (q (ReplayFast.packedGroup 6 0x454e15e82b30cbe1a128a8c183024e054c7208ea899cf0e8c673514f88760cec24a86a108e5327664e832d065e326a8a6c67f0dd11ff603c85a48dc71ff4371461d867a149c19d8521083618728a1c4232285187630e83eca29718741fa5149885e450a8a3c45902d904562148114a28b067411b8c1ca07b135481e51398d5a44e208ac339067a04528a1c339067601ec2498396a283107419e833b205144fe2f286e8a08b0ce419d9044a27b125478c513b892a10ec19d86a5227304ac239503d8206056481e513782660b5289ac1a9041144ce33f84951de144c617b90b8a25f06a415a4797817a0eb41f745b798fe17c42db870289b30d6c26c8487068203f4783873f0f461e643cb4fd38b163f4a896c55b0b7614b2811c48d0d42408a703c48f1c0d391e27d8e4702dd0d5e01f854706ad17162e2852ca2570ccc6fe86faa2531fcc19950d1807a4342893c08b041d44962a19123807a06ea890c65904f9447e2fc8650a23b150c0ff911b806e06ea0e7c1fd039d1c86390874c8beb14742fa511985621b120e7c56100a2073a88bc567039544560848f6280ab01540e451138b5a1742887c561221d444602881cca21701442b081cca20f011c0314b75a20e2dd25dfc317062227c25bad10b177d2dc65b8833116e9443e0e680130a5944362b381cca21713bc2789109862a0c4c50450ad8cfe1bba0d1c5330c5e154c85681a2a20f13bc2788328a20b014400e51038bba14b2880c159099e05a287fc6c90d8a160c728502b88ee40aa87ec05505a543ee2b38dd4a1f300a40d042c7892a1b22162c2c708b20b1287bc491092a02026e4c5371b0a37242e84d858052361287ac48f031239ca6b1c60b0df1339e1ad83ff07bd31fe2da85f0854731fc67382a31ac543ce309836507d943c61c7854100720d52747c4911d1d43be29e85450d8103c623f83ff09ed023e078808f003943b623f84fca1d7107432850e9889a115c27b8e4702d9439e404880b0f3a396c1ee844d09ed3ede2fe8e530d3a3eda848d091042143962ca86c69abf358469486351abd438e2dc8549047e17d2870c23d007a02ba86fc0d701ba0f4a86ec2170489436e3ef87baa1b3151c2a586e8983f307c66d8235186d307e115822f183d435e15e80f30519307660e8227046a333260ecc250446307286ac007002a0432008c00500220432869c1b10d060ad2868c54903753d4e23b8f52a19f336c60f823319d5417e82f86bca19b16fc1084f1b890215dc78d84f8a19700ec0894fe78ace3f9a864c48109f10f861f0849909ed431e38387090d56397a862c4cb09ed430e265840909ed1f363e6857e87cf195c1f3864e9f033e042bf50c18a2a187a85fc1d10d56159c38550bd883a1952819d03309f13cf66a280db186d3a26240840b1e7a3a22165c18f03260b2a250c4a107b942ee26684f6a173122409f50b7894e0f72812cd910dd9361e18e90251b0d04c66cb813103021f84260836707dd04c6237813107de42d61d6801c9b5f13040c04857842616fc2dc865282fb428c0be47e98426371c3f4417d90ae428c0bf817d026236ba859cea10e1142c60398069003941ae01e906aa15f120c27c50ad8afe1db63b6874e8e6f056439b8d88a15712fc1e850278122188a799d0271e6542a66c68e0114dd429e1b380c107dd41ee03e907aa14b1a7471c50a382be04b40bd50a18ce21f4a7b8c4c91ee13d460af8f509c07380c27c509f89be42762f786eca137057c2625099823a1fd284bc3fb212b0e8c1f05093848e4246127808b042d421e2f286eca10703fc8414f6d8bfa1bea7a2c1311ed9394e20383a306b6394a3cbc40707463d143cb4d9d89b6421a641c0fd08fa05646ce492988f6121449446898d12320a804d0090d79423e245842d07393afe3358ebea0af136c82b508d891610b4286508b81fa31a277ec4d5023a3bf2844c15914f5421e213850aa10b0d0465b4ebf9d7e111a841c4d31c3536760918d9d1e65420634a9058a0ff1b74385507d848a36ec127507b8b3a10bc1cf50798bca093a60dcc1b0456088c11a8c20983741e460d8227199141e610e822f183141de28f868aa0eb0104839c54d037d37462ba8dd0a0e31794123506f8232367453d4391893613e21c3c391070e11ca2afc55f0aba11ca836c4c9089540e62038e2299db14fc81c4cdd844608ac6864295852a0a6466e4295852a33b2835c549048606fa834c0c302f1419e08e813ea0cb19bc2688fb2a0c70d047834e9f8d9e3a7c37b50618d76417e70084f6a0bb12243d78e690d7a116409f505b800e084a6aac4190a150a5614a8d54a0b311ec33584d31f65415e212850aa0ab0de465b4da980fe04ac6d45053a05e0e52828c0fb0fe9413e38287070d4e1754725904d8d061ba216dc0fb05b53e6679684dd084a178c7cc8e329b3f178c6cf504b874602e47d0411589be178c1e8410f822a0024087504981fa1fd2823c66b0d754116248859907293c7e35087051e3e1c22821c56103a13d2e18f8f4aa0831234704503f88f21e5a81ec16d1c2a112a81dc091003940e629e86e88e6f1cdc3da50378966141281ac1c1040d0b6e16d813ea0673e3c3da5031881e0fc2817c0391bb940b619e84c49e833d047008d88a057132427b50298c2a0fb2813ce471b1140960aa86faa0471c143848ef10d92) (ReplayFast.packedGroup 6 0x388e02f8e2300f6260a82cc30713110b2e2479202800719ac269847b086a13a434a82e3061e048c8ec8ebf20b21fbc19a802f1b7e1d843d48d8b02e20b2c001475981d609e43ac8104919b23340d488caa46f48dc91ec2f7196148ee4cc83f91361470e1a091c3246548e61358956a46f0c1c46752358a06185420c84b3096a0fb42368702a4670fe47f7523189a63aca917c3eb07a948b62008640a457119c2625229815603a2913c30712e948961379128a447123c283521f8d2a048c16487651cb61d1c90f5221a3b21fbc3fb8dbf1cb6487e6c5849d09f1487626684f8a4371334830c48120c1486633786b8a42f0c4c1378eb09f3711447cd4ee985ee3ba28e8c69505c64742673c0b919cd4856189816ea42710bc32b52118ef20c4c199520f86022a32906c3fd13694826904920b860e0c044ba5209952a481e17f8990a40b0564189816ca40710c4286478f880e1e3a6aac5cd1aa9480617182f7122547f617a8f1aa3a30c3c09191d09eab0fec7aa51c3a38647f28ffc34123f91e3e26883410aea1e3a8fec47b09a2111a780c6af1e0147ee17a82e3144547e62a3834e8f1f12143c751f78daa47d61918704a3e70d7c20b8832a3e304ac8f7c07f1b5547b63338db69e771a0c33d852c8f4f12142688341088e1ad41be47a181721e822e7c2730b9d1e3e22387a71b4a1e3c3f88f3a9b6f36dc35d43af8b860eba8f5c5130c3d47a6245835f08260e5a8f3c31304d20cca8f2c37308b5414e209835f0916414c8ba51e386822bda8f0c77306653556189826f06663ac43b884ab0dc5140e30a84191aaa140c28251df9c961c0a8eec6ad0e05476e20d90a682b716743284003809a056c0ae80030e5a04128ecc69505c61aea8ebc53d0b41469e0d491a6a3ab09bc69c4a3d84d609bc51e51d3835241e28e3d1c7003947460b882cd04b60cca2e5cdbf1c6e172a8e7c69509121dbc3b987610f5e39a41648d8d053604fa6d1c4171b4547362ba84070c81472e36a9086a3930ff405c9094a38f200c0e2806901820d9c02e51c580fa0e728e1c79d0f4d470630a9188a37f14542f08217049146f601e918aa37715ec6554ce1854a33821fac1d106ca159c1fa51b98ace081a8cec513233946de28c85210b41452e290833b0a4e0cf48a54fb388f63eca8dace370df53f360228fcc8ea70d441a787530072150410451b38c8e1c0a8d8c341123546be22d84aca1b343641a751ad808206f28d5c1a90579435e86b82b4839303cc14540598392072c02c8568a353025c10b4ceb845633aa8d3c069038a08028d2c195033209126a9c2971aa5468e231846505a546860d4824e9d6711ec759519f8a9206f28cec51d0be11f36232846305a645843e6519b86c601bc1cd51998a2a1494342517d840645f4104403f8a9600fc6ee51978d5a1c22343c65f0d0d465628b85250be13e861d18fa0a3270e8c1fd860b21ce1bea8c8c363073943161fd90c49f9f01f47e7518f8a9206fa8c6c5c70495462e2a681bca31310741f851878a8a1a128c2c2e90d2a1ebc7388d8d0592199c13b82b6999f34341158ccea0cb1b5437642f185e241923e6c1c500390d761ae87cca3071204265866f1b4d0d861b0856ca303175c2964f9d890213e43dc87af1cd23e728bfc35f0f2d369e20283411b4e13da701c6931c051a1e2a68686a2fb01440e8517b832a0aca8bcc66f089545de1878ab6977f2efc504471b8c02425438d863ea25709bc34985ff062a44aa84ac601212945d624584131c4945ce18b880108a236e28b8c1190d2645c43d5cdbf1c6e1eaa0a0c1a9023a1a543d78e710282363416480f70cce09dc15d43c389360f0a8b8c2f709121fbc39886bb055244c2400c693062e0ccc758876f095620023d5c3170b9736b42558a7a8b93172c2e487aaa2df122417b86bca2db161c2c88e5ea2d733641118d0aa2d32e8c5e6862f17a9459e0d482009ec30cec21d84728b9f173c31f4e1f8142029c00e4c359c3e08222fac47b1ec1168e2d1853d0be9302661a844518114596094805ca2c715343734d79868215ec6bc51618336065c169483586c60172419c39d072e15046ee478b906620d400e44d7890a135c1a0866b0d7f1e2c1be46b98d72113c35f4e23880e15d4711515f8bfa1bec74a90949ec33d8435f4fd782563f5a8aec2bd0566197c1464f89882e3e2231dc5cd0aea101c1d1835b0c75443e26b83411d7d419624480ff20c9420e2fe83fd0c7d40d620d850708c211941f784c102f13c3626890628283047434a84890f5e39a47388f0d02820b342b7805f206937260cb910e8347079c0d14239847237226afc4cf206518ce3198d5e8ce319c484142db823a0b6a81cc47920713df62448f7ca02b122480a4df3891237ca716c1231c59388e23c8e228e7f11e439f4f3988fe3ce2737c69d1cdd3d4e2648f529eeb11dc7ba4f0d89123c327c3c4891f0d0d7619b835ca29f13bc8a7515b8d9e38c2870c08b21c124a624489289f73024410747c7891a3bc2331c1331f71063627787c68063063401846618cc2149428f861f0cc61c2a7b7c47709923dba83ac2b120e9456626e8f78a16f17f485b86f8a2af1b3c18b8e16a16b0fcc1f883672169455627a840b0f761f7c32147078d561a9c72f8e4b0e0d0fa61ff835b07b9024e262809307d11e4e1d184d70f25)) (q (ReplayFast.packedGroup 6 0x1ab43855035818640d40c384b3096e0fbc954c46f02f14a9e29e85a6a54b1ed471b87c10ef21d8417b8693023a0c4416686fb04ba0cca74ac17102de115c22c84a909560f9474a86fca547049c0c2817ea50308fc8c74c79a50239ba636cc79054e31b2950c4311ead3b2e765815f22a13fb63508feca53f16e46f2529d81fa41ba94dc4cf09f1114e18b8452a4e304ac3529160a4d70c8c0d245938b26162472f44539c6e36fc229517782e205bc228926a87c31d141f0879d089a0f8a84ac3fd21292efe8bb8bbea06b061c81a506d88ee41b28d4c47724e13c3623c8f0c8b87170c8d44fff87fa3ffa1c1c48707050db608e836ca2af13348ab4e6388fa398a26cc3fd09b14a6615692978cbe1a32742c4611d094a46187831715813e3e7c7929088a705bc0b884ab08a54a562f3842107ad39b673684fca28f36fc71b86f90df612ac8a352938a9a1a32948c7b509f54a3e7e98208a51b0b7c19945118a2219ca921c0b924854a2e72d921c9ef7358c40580b91ef54a2636786f8893b1cc47348dbf0f721272943cfcb07bd4a1624886c6a507396c3a3849da15e127453d52819ff2202a046c061011949fe2a583d0a4fb0c7c6b1527b8b1e1b0a93cc11902e148ae241921c89db13b41d2840f24563d7a8bcc48122f105062408140a4ef0bbc17b8902a4eb02d430387aca2ff105c8bf5243862605c21b7d24306dd42161898ec286df42141b752178232485a920c2ef240948de1d48098a443124c73c502d887640b290fc5e707ad46d63358af8a2f746d43da4d8b833645ea3a1c5c70c7915fe2088555874a0fc224bc5ef0ddd0dbe240922105c60c3c90f865902461fcc19992410d2a13a491b84f91b1213f424e84971b161d0c3d78e7108b61af4166836f0a6215540ef857ea2f313248bc527385ee2432938c4c9088d49be21f843d051940c61d290309d7b13b475e526d863e3d22935c49d09ed0f863a28dbf0f3a1ed41f05269881e3d7a814c41d2051499e06d8656a4cb0d943e251938996464a8e3d1c70f6911c62318470a4c703f42254faf8bde02ac8d040af8daa1fe2044c089015d394e333901a8f37101c72985fd07460d6c3cd8faf0946116a383c7070e093e7626480ff0cde3e727e1c6911f8549862a38ddca4bf199c8ec525d8082044a8ebd203196117a670891d70bd21b9a92dcd911c3e092a92cc37d088a26223e7c66f0f9d495e3bb8e5b21d949563008640a4a7102c27e525188c20fba901c331194105063f781410fed47962fc8ed98aea3b623d3c4050f4d40161ad90ed0f6a1e647e35003a0061dda791c6931e461af424d90049e471a4c7914d9989be02ac2f792028f570bdc08c848509d21a4c3d583171b321fbc3988a7b09461af46fc91e50e85493e7c985d90ddd46c68d88916a49b102c4c6524989024922925c123061e05c2924c76f0eee050671b8e5b0281491e0cd819705ad45de18b9176a2e709d42bb9172a48b436c3204ead89ba3ab2921c2ef09020c3c9108299243d20d60e28834a47f15dc13a8640a453108c91452058626393a900c30b1d69479e08c9204a3c703dc04d9100a3a312d438251c98bce093a3b1c31f02dd0dfe1ad83f906fd0c6609183190ec6362a01dc03b021932d62038cb4a38f1e648e4500989120ba434a90089cfb104473e510f8a3a17ca564cac908160ffc5744ac99592100c56750638a5217ca823c5750d7130d603e859d186a41ea73ac4cd1ce936a6027801c958b124c211839c957f11ec8234abd8cd61e3a52ac485221d289e21480e88007490c0014971937a267c1a089ac8f2f2b4c8f18ae082830e446d640038282000c9048cb105ea0b8c3cb9201144e123c4c0830314aa06a403c81530412080409490428fcf01dc085814a8f2f32c417b82f50282000c491848f1ffa01e451b475f861e048c75846cb84d628da33ac75f0d9619d2288c5110fc905060018aff0f2e0504001924502b21f0c3da87b71b7e1cf46c9831302da05bc08b80b10fce0bd451380b9157a01e43e88eaf157e03dc55c91011fd2026c55d841101c11f9e92287c30f6a36fc0ac831302de02c46c9814100063b1413580b904de289c55e8ac5083a01e4073457f8cea1f9c2bf4141800605043e187b51b7e364c91f89128283000c9009209062636a483187431b7e1dbc8f388db130205044b850638902000c83180030f6a1f043b0877923a226026d4c003240236a46df876f066609ac4ad4da9a40212046d4906389f2127453d8d8b122536a63da87c10ec21de4199826b23a2289a3cbc003248e2c3492287c30f6e36943da8dbf099e0564904812b0d5a45842408003113e2bdc189816f19620bd451b8da915a602e457687d11fae03dc085810908c2418c8e38ae108221e5a923d245000648fc491524580062642921c6f3062e32cc0b583289d6710a41ea4003860e3acc0015241890248743e08779246f1ed43b08dbf23a13ace1839237090248743db8da5099a32c417a8989129a3acc07b87d0a47f0c4c77640038006262a912c7311bf1480e1d2841107ad421624082e3061e048c912505785c632c27dec409122d388e4dd827512a9000e91b813724120a3c1838e2320b2000c4be848f1c1a042c7de905713060d4484289849c470c1c91b813724120a3c82c800312fa123c7fe8e0d01ee263471190f51309) (ReplayFast.packedGroup 6 0x291453486d523ba29f464c86110c1a13746fb84eb02c64b3c90b883f13aa4c9479d85dea42f299c5228a7d12c6137496788f714be47ae17b91ea9933298c13784dd193215d4358836b1a9217a636a85e899333d1c52c49d594ce291453486d51bee3ad453e88df13c232644ea51b382b2485a53ed1b314fa123478c8a4705fe25ca8d9ca650daa477435684dd22b23964376867d2366109c7df5347830e389a99fc48d1e3134ae0eb8d2aa64b19ec9924a4594ce291426e92cf11ed2916533933f148a29ce26e8f4712c629ae4ec82f702b247ac3d58a6a948b299c99f86f3148a29948ac841b086229cc9a2c6211a9d4d0e98c93210a2314e42884a4584d609bc50c8a4513ca25bc53b833123d5291624693411e3225b417f8a44a67f061c99f5341891a3fae3528feaa67f4cfc7568a62a67f4bac0c38e2714c9374618a8dd09f0313041e84e2fa28e38ba74dc1231d361702752c2f71d4919b618b895e8cd319b43348f80a67b423452c533b821e31a26c1c5cd1b054c160c392a0894b10c48ac445b894a116a2a5c48d0856166471d86c308da152a8f5c31312bd465e1909196a217106c96d509b8b6a47ac7df502f832e0654101500b85ee257a2a5c395260a152c8174ddb9bb6402a35fc47906820fe41ad86be9d2f0b8477e4d9f887e426a0fec1fd2215325626f8d9e990b32540f58c848d471a8c2c186c899fb3a5c65140fb81fa03ea678ccfd03ce33c299cc42307ad1ce60308738a66f37fc6c9511789de445c02c84bb1fb13f0626e848d0dce1b0432284dd091a1b9c7e086c0a66b010c1a8529d83124a824afc15908fa4a7207dc0fb12bd40b624182da8397072c88b86ab1e1d058e00b801b02c640b297ac4151ff544863338e58a0df147c2d34e6b82b241ba2efc6e70bbe4bd264cc30b0f9e29a419089d88a07140c30a84b51fb103ee07f80fb12d5321e735906698230fbc31242219822088465047eb805e1faa608c2311931303e07591208437321c608821b181d321e116821f190d366e03c8d9aa66706248eb51cf823a473a998c3791bf13a9607e8ea4a0a30bb48285147862e451a209c48b082640dc7fd532f889e050a98dd31b1e194cb633184c31f45320e18782e119054cae7a28472a6471a4c9915257a4ae0cca74fc47b0cd61a4c74f532997322e5c1608b8aa64f18b431a8bce974f1b845d353258dae3e4a991c0f10c161ed43cc8e371f233e441f4532181fa3c1a98fc18b23ad4c7618b8eeca2f745ec537531b8f461e64919531989aa498a98bc4d501fa05a298ac6a11bcd4c4e0ac9156a62336448a6530f892a3b2a96dc18925b501de03b8150a61b14fc2af85a4a6170ffc64f52cb824e060c72092cb1d51464e18a9192a3c339a48f053098a821b021a6c4c1096e108c1a6930781520f4a7f2c4df0bde3f92982c491073946b62a691aca3a31a848e88db49a271a4c37d4beb9a260de45f553038a7a17c294bd2e90c993a1e35284951e261b1429f9296863f0c7c743815520194c0609281091c913e5617980fd00c23e523d2c7a509f11d7e0ac875ea5ff0c3c5595139887a0a2a887c12702f13226189830d13e104a6277913880a704a40294225844a3222609c513221d089664c822518254bf60958127064529ce2ff860b14e54bee2439066a5f3123c0c48fd6a07b11f408c8159020641bc150903c99c305840bc4c6d98da0aa4670504d8bbe4132722c60f1ff5015e24a86a1024e13c40c28e45096212d425b84731fb2015c0bc52f7830a4b6a378c6d509ba396437686f10cf64bd62ea91de8deb1e6471b8f0b08aa1bd201ace431e4e00d408952f382260542714c6cf1c513b3e24a8ecea5e317948a652ef8d264ab27c2c4811f0945ce17a9172a5db0b8c7274dd184de3742975c2f72255016e02d81cca5d3383c36d8fd8a4ff1f043bc8e4e8abb1bac36186c50aba39da09fc11d05d204fa7ccc4250bc6137437686e91f3212fc93f52e788d611740a852e58a7a1b0a971c0a5015a0072970c5611ba9171621d843d097212ec2e24c67a5c2318c1508c66a5c30a7c1548cae8b27164c38552df8a820d5296ec389069d4b6e247850ca5b3086410745af8b5e0832968c5e707a90e3e1c792d0a22708fc88e4c1d860e299a60ccc1d047608a460c40638c5a444a018c0250062018a96bc13325564b562618180a0cf0b8483352d3830e4232968c5410b4d3d1e2168f46a59f0624722431b86363eda95dc0c3083a4aea966c5cd04de1c6a965c0d32593057c0bc4f959f2a3c3281ac41b20694b1e0948183017e05e28afc3fd22bd04160758104934b132426584cf13494b160ac8f3286331a5418c52c3832a065c10040318e4200c282fc48120bd4b061f581bd0a860e6a723c1591c8d16ae0c385aa836f467c12581b6811f054c0a7804f006a023a95fc0370a8606f295ec6b517b935466a486b51aa14aee0938e4102f2039c0af8ea8a35b0ac48d650cf8122085a11ac235219d4ae62288457070119c61768670a4f7122417b86ba8d3f1a8c34f852d1c1649ea95bc6151fb54ad600781cca56701440fc808099bf334466f81df198508d61158237046a30ca805c5692015396636a8e588b831a7416642118b820842958c7dd0fc61e6472d84fb09fa126422683dca55f10f434652ad862a3d22951c3252545393e1868e4ea557)))) (q (q (ReplayFast.packedGroup 6 0x4c24082f70f1613e43dc87af1f3621fc77f882e825321244178f9110ee004c09e88a7105e1f0c3dc878d0f6e369419c843b067610ac171886d0252124c43f887306b61e9c43a818319323062215c013105e1f0c3dc87af099e049c24084f1067210ac35d86b90d223d84249887f10e6369c2ba88751932223a215c877002604f4453882f0f861ee43d7848108561af434a886d10fe19ac740889e8857199c359842b10c23aec43f442b8f861ee43d7852b10fe2afc44f842b10a206a474090d6885715dc2bd888f229221ca09ec82f0d261f0c3da8e37002f182c18a86fa802704f442489e5112e004c00b88a709d644ec40a89db022e1a942468339001a006c417810d10fe03f40e8900d06161c1425a85051e8e31f42138873068221d20e8c47d09aa1d046d289df24c5005e44b89e509d6004c89d848d062e07442908017117e22d440e8f19107240f4433401789d644ec21593410862005c8ac883d103e22ac42a8f95117114864f28897002621dc367831713b6045c7bd41d190ee0c5c4f288970026276c08b92430bfa123419c833d06761d143a4879d101a3db437c84550d9e42dc1fb83fd0802456445788ab1ce6136c86f83968027004c43640c982b205ba00bc9e7091a3c0c4574013802614840e88017027a032418788770a56006c05c828d0646316c62a82c118b904f609e889710ee149c29088bd0de6231c52989e5260a186c24689731c4e182c37a886f060e209a37ace27260a003400d8853021a203c47e883d10721b3c1fe826f0b9a1bd43ee908291fb389c63280fd060e22e2407c80f060e207a429c0130a4212344b981d106221a7498286f3254623f40588cf722be214a67bc26b038633da529c18713cb04f444348bd917a04f444b88c7910e21d4460c4db030e36d245ec13d112e21dc45e8a45110e20549828187111e4234417887f09b221ca45ec3b1027a225c43b85270a42146445e9305030e230430d8e27118e17c43008d82827b225c09e8a5310ea395c4f24fdf89060c6c71f90c293cb21dc4538a45102a120c1fd84cb09ee1f043bc8fdf10e612444f28973111e0c6c4364fdf87f640142fc8fdb1dc3227c183882e9caf21dc44b813d14a621d430583fb09960e8c8738ce70df60c444368973092240144394ce787f6132c227845509ee3f2c7854a53827a21d45298ce7111d379e03d8daa99cf21dc1fd84cb1092471c27d4a53909221dc44b813d13ca21d4439847f218a1ed43cc8ce693bb11fc919879914a520de1868e56827b225c4ee8815090613cc43b8fdf0d4a20bc41b887f01fa3b84804888f080613e48248f711ede1ee43dd82f305da199c73487df10a2218409e8de710e60de4183889f1f5e21641399254a01320bc19c90089dc320bc19c8ee1111e402664c8f9186062162770c119109225cc248887307fe3b843da8e370f3211647c888a706420694183889e9f2317f47c84fdf90da20bc4ee881505c20474824887e93bb13cc43b914310e60d6c23f83ff105e20dc27b87b51b7e1e6471b89dd10da364c4248a45114e456c7ef889f022a223a7efc311216d1d8e05c87629def15e477b4fc1865a4122683c2e120911e2607e906685f30be43c44ccb9a0e08ac6654fb78306049c7574f1b892604a2715d0c31f9648ca6f9c57906f935f608e9008997b061c6ce4c99885202ac9684c198a4e148430f932c94fb13cc0c54a7986424b5a53bc3211bee04cc96a4a738922404a535c4771b4d294e3da90c494a3451460c48b39fbe403241bc78b106e13544594a4d8bfa1fd2525c18311f91e2e26784c90f152916093914e885710ac82249e7891a38aa4f2c42f2089278e82a8cbc8f17003400d801700261e2a4f0c3210349277e33387c693b71a944ed49dd96ea44ea4edc4eb091a3d824ebc1ff257d25ce35284f102663d824b4c5e123011fd61ad83410f251e262678f1b08b21fd21efc54d25310dfe1ad834107460dfc3c483de92cb166c327496183c633e249cc2012086082247ec1271b35237e192817c86370b8472741638b36195a07dca6701f6058c0c3903509ba3cd4790846306361b543818d9d21361bb218dcf35206a061c99e8d9d14c62974534831b14b520fe404879d2465177e3b98e4e86e30b8417188fc82c7058c52440fba3ae03ec0c488f681f7299c0b188df0bbe20fc49c896b086a0c3c26e8f4712ca0dc44b79159084e106c4b389691f6e25cc36a8fdb0d4217e47e0931b0cfe03ea1b8c4dd1e8e2594313811909d21ac4539857512e637cc80485e906b60dc44b4841b1af924e641f8c8314bd20fe26e8961107e294c8ac8f47084e106c5258a4d149e1364528483f85ee46ca2efc13714ce058c46f84dd0bbe2ac44b08f0508ea1234528883f01fa0bdc6448e6a8bbf298c09b8a6702c6237c26e8f05091a20fc2ef8a7312e6320c53c45df94ce13740b185de91bf299c26e88df1e8e276a46fd1d70312237c0b189d705c2047449c8a6713be279c52289e313ca456421389dd1cc627824f1c9e306d6237c4eb82e109ba1ac42ba85e91acd291653391d702c6275c0c489df13ce13742efc5df1e09277e46f836b127213744ef89e31e0a123453589e493bf0c4452289e522b2109c20d89dd1f6e277a522c69505c63a2c3f789d59c6e4ab241fca5311fa25bc6418a768bbf118c8fb416394ce) (q (ReplayFast.packedGroup 6 0x6a40f28a67096212ec37641e5858206c4358801f087a1b7c3428cc303c90dc65dc825f16a10b060d4801f03be087c5ca846708d211ac22e874b0ada3e9c0fc8151177a08bc35882c083cb07945e642c185ee0dc447a41e597ae1ad45db4083a6721cba00fc01f03fe026c0f28b27005a020c66f89e502ce2f144aa83bd06822f1c1c9894e8107447410c809b0962079425c8b2707b200b40ef82c102ce2da45b38b6316b214d4028802b0fae1ca404f80d101062d2a00fc09b0962079425c8b2707b200b4117801f16462ca45968167077a0b0200fc09b03ca2c9c00f8bc5077a2f6200fc22f013612c40f284b9164e0f6401681df0582059c5b48b67003e2d8c29a8050803f007c3eb872904ba027c5ae808303f615846ea8b4a858325440d4896683cb087c5ca874b0ac2444c11f846908d608bc0f282ad25ce2e4c5988bbd16da2ebc1698139058223d20f3c2c11561079610f8b950e961584889823f0b7200b40cc843d087608bc50c8fd30b2e4b9c39781e516ba379467b41e582ce25ac4b788cd05ee3302016c02d03b6077c12e8bb8805b00b45c940518c5a16b41de85d0805b074c0ef821f172a0a3c29d802700a2079c97085610e3e294c59581e303ca2c848788bb7005a2cbc3a68b5517861ca404183bd013d2cbe878828f0a6e00b431685ad0e9e1f642e883bd17612c865908b2e9657074c9708b870e4f097c5a6471f833210f421d872683cf01440f38b8303de2e020f3c1e303ce2ed2028c21f172a014429d81d303be1c7c0cc92b516562cbc6ea8b2184be2c82595c43b087e00dc8824b11979a1b845e8471f8e96074c0f681f11622059c117802701360ab45d58bb5032603ac9708b2716a21c7c5d84b1196222eea38fc083008e027419a871e962312c425d86ef013612e45da8b2707b22ec45db8cc10dc20ef45884b27897212c47e6872f07120f5a3a5c199087a10ec2dc85490a5901462b0805103da07c45da40518ac2014459581ef164d014610f8b95006e10ec21f819900a2007404885610e962d4c0f78b508e9715840ef874b04be2f3a3a5c1df03de097c5dc453b83be087c5ca8199051e10ec21f8b690a762d6c2b08b6503e22c8c01b8051003a02443a54b5b851e087c5ca853b03be2da40e98c65164607c45b292e10e97097c5a5453b83a6066421e843b00522d6c11681e703ca2d9459192e10ac243c45a58b63010614ec0d3874d0e52027c66f87278b723baa0efcb6d043e2e548138167171a1c9c0ef821f172a026c3a5824f19ad1d2e0cc8c09057a31b42b38b7d03ce2e3a393c22f03be00a4198828f16a20274393874b21f22e025c6c25b16ad077e10f8b95033216fc6858331176a2d8421e843b02ce433411f81a9036a2edc29686350ace2e340ef895704b62d445b980d50cad34ae10c90cc9a1710f421d855b0a8614b267bc25b169533c6007862299bf2d9c1de8b6299af087c8668b94998b10f421d902099871b845ee41eb840607ac50c495988ba11a436381ef257a2562014c029004e2d6a4f2c3b913c933065dd84451761087e10f833116c1087e10f820b0136059c4b18245035231be135894c98db10f421d901898cb07e48884c5d977209845c64c5b84ae2ee262acba504c22e2a61dc6c90d1530e621f846b08ba4bca619c46708ba0e6c1ce83c91f99308621f925c983300e49304c098ab63022607c541072d303674e8d88981310f421d853d202d2f062da861e970b03641ca4087806610ec21f80871b5129f65af8139164929ae535823b04523082535cc33044e342a529c22d04662e124f2c3bb1781277e23c8ea693b7124c03f8e248e0311b438083ec92e712cc1f648fd91fa31146bb83bb1af523f647e8d7f0772313a47ec3b7077a311a463c3331bfa1be2390cc3b0e4230f245fd23506511c861db8c3880cb31b414f829d054231ba011c02303421c8403248bd81e60432112cc091859086e10d822491730d3c8039308916b403c7ed48b3a516202a457c66b23fd22ae2408f22904f134c413413d88ee04f209fc489027d21de0b58a7c8d7f134435f487588fa4c82439c303183921be2658a6a85370a6c607486d88fa4c62433c3ab1c891fae29c87ea90ab00dc959478b826a1e2a001c6df0005214e8a5800c8c3b187400643af8486434204bc097075d20f68a0800c8c07180c93a483989be493a41ac11d23091e6e273879a85bb0b748e7471b87fa1c6a413c47b1d7d207e268903e902b02ac8e4480f88fe494a3c5c06f10691d8e26e90868e93190486d902a8deb133c45946bb921603f44bd462b8c562ac20f5c1eb0d76337c0ed81e119ad07ae37a8cf103c607ac67a46f5998633040f78cc48d7707540ec8d2a8d67133c723461b862a38a2165c189059514ae05c92148a4f06a46de45218ec6055400b401388c63c3a006c521110e0034009882f2666205417b887f1d4a257c641889f06160c5c4368eb5114d1486006816b10ee475c53e882f0a42223c20181288a4320bc8a4887307fe04a626780b90626391a006c521102a20bc094888710fe03f4006801b021a21240c38c688a4321240948887091e06147908ee088571a5408e87a886731114606413d81fa3dc2094c849025221fc40a8877002604f424082f70f1613e43dc8e690f6a38dc335889f105e3b4c7dd845910da3a0400b88a6827b) (ReplayFast.packedGroup 6 0x1ed471b812710fe21ec18a86931ed6005c6898dad15ee2b942fc86cd09be103c8188f5f09da11840b9808e97730c3417f8307151a2ee457b4bc5962627fc43f887b261e292c0c18a8d145e0bac1358c9a9787102c2018acb081a2b92589c4cf02b20c4c18387ed15ee0c0c26f82ff14be2a342f78b1315ea3b0c7d78a2e9627419433f8af90dde1b3470b468f81721a3a4edcb130b3e276a4f5cff90eed108660f821516a5056e210815a892f26244f58ad91236125c17f8a8d17262bd45d78bb9062a3a0457c4bb98f861f043bc8ec3060628bc7d78a5e975f2ebc3e14bb18ade44d21a6c321026621fc43d8663265a05fc0be85f90162030c1a68ae515962b247ad4baf8f6a36fc8f389fe892f246c56c89eb092e2e4e1838af6892f21fc43d84df172627fc53787b51c6e0bfc54693250cfe1ffc579849713c22be224bc4df062a17fc18186f914be1b3424b47ff8ffe1b0a5d5c31515f12e4e98e8af91bda3bb25c7c4c31bed2e36214816293d727ac82c8af697131a843854b8781463c224f5cad913d62e1c4c44b8386220b842418b82970f246c5568a6f09be0c0c52f85ef170e419457c4b878f6a38dc9528e3115ea1b348564a818d9a38ca4f5c989123629bc3dc8e6913d640b454649eb85fe2a0216dc9f705b627aa5c1cb7d0666126c8014b819e3e23aa530c18314c12df671882e11da92db624380611ded2da6415830711352d9e309926496cb0c049034b63a44e2a525aec40521d92d6e70586e88067039c01980e496ab076c85880e69643269427c43bb87761c82549c4830f492986061841d07e21f1426092a892c3332c1118b548523145c83741cf839e286212cc291053e31da129ca6111ee292484c896283e3463c83986e883c7078c6748be703e2336a0eac1d51a7109466a88d2e83b70cf454941d783ae2c8468641d7843a08bc61341d583aa34041298cee83ab094412c8d10839f076c0f181cf03ae34bc0ea8cfe83af075c4b041db99c6336c0f681db17ce073c66341e983c6338c66d81ed17cd078e0f48bff03c62fea0f4c1e920212d56665821d19a92d4e6678cdd043a336a5a8c33b067a0fb4006422b84562d4410e823119992d4666c8229199108ae115823722d52d365a68c29046230f25a6c23b045e34b25a5d05b03752cc65968f3a89a313444ef4b2fa3622452108c7bf04221bb2596c6530ab6195a549c33b15260032595caf5131e21b44904b2990da38548444b2381c6409c3294b21844e30da588c4bf21e639da535ca6b043a08c41178c2487cf150c2a483e6952710741f74a7180160064089469f892a1a8c705869f1e29299e0619188841f083c7dc809502f1294e087908a944b1a9416a49e580fe167c104455f8abe169a4b7c667208125b62a6901c92d71254704481f8746207a4b3c5131f1525664ac8c85192525664ac8cab03ae323a4acc1d903c23232009c0131e4123ce08c84830de90a9e26d9222854b1ab409982d505334cb487d817e852f0a5c14c82a71bd60a9214cc8f3052f0a5c1488959053a0a8464591ad19490a5e6518cfd052e0a6463191ad195d2566651829f18c1244626184b721390a964888c8d054a318a488c29d053e317a153c911054e0a846464911995e0a7464848f589be125a479c8f318ce371400485ac91e701040e48517037923ae350809d0e0923367e880d71c911cde4e78a21129a28c439b8a2e906b32643ecc72f1029038626084b70152104406183d3007203823ebc7c30f761f7c26782f504ea47f491f8fc31d891f2e1d28a708f6301f47b3413f9cd220d407b813e8e9f376c169472995260bfc4c74727a5fe281238fcafd1b122bd231bc10f117a0ad229dc53b11d60bcc16f89108c6312443508ed08c5b10647ab45df85c2419c73485de8ba3125478b45ad855a462a2a0c53500560d2229dc53b11d623ca29dc2e111d6289229bc4df07ad0f66248839683d709240f5437180ca072414a42c1981e16a211cc6db0dba392c859422d8bce087e05583d683cb071c16a41dfa58e3a8a04ec6d5013a2a5404e922683471a8424687c70a7e1b220c2c127030a05ea04ec301013906861898a06813b1b549034051887e44e2016c2a1053e1f4a014c0290c5a18dc5e4402997aa18c45e3401f851e00b400f802903ca08b40d0874f0fb2077c04d809d049e014450c409d851e00b400f802903ca08b410f8b9503421d343948b6d02ce02746dd8b5680a32f6416093270a6e0a3c5e98bdb034616b4028836b04722f141d8875285832f6c5ec85370c5a16b402885d1178a0ec41dd854125ba2f2a116c01f17110796116801f043e2e54529821903be2e1c94f8726803f08bc16081a903be087c5ca801f253e0cc41b8401f803e077c0f2932722d1079616081a903ca007c01681df07b214ec327896c87b3007c5e942c1803e00b40ef821f172a08bc50c823f07b22d945e68167264e0b021ecc1df005a007c0f2821f172a08bc50c823f07b20b0429dc16716d22d9c29d85530a5e01443d88dde8a772da45b38b630aa63f3439783b106d61f2a1ecc63522d1079611781e48583193c4ab41e5805a079450c81b5043e2e5411f86b1003e10f4160868507b22d945b586b516c10f66358843d0d0a059c4aa895b0cd62c444ac8bba858312c425d821f172a00b40f28a19047e1bb20f2c2c1045e))) (q (q (ReplayFast.packedGroup 6 0x15fa012c02508fa03f42708a6f027a1ee43dd86671cd21f7c8338ab1060e2ad47ed85f904de1ba436185c70ade18f2270cafb01fa11f42ef8aae87d3030c73e41f388fa03f42ef41a78af21902012c0250642069433a4025864206942c987a109c20c840d28775060e009409dc2ff152900961378307027a135453787b71b4a21d429c833f0f7239a43a8866701fa0c840d281330d420a3c16a81c107d228dc179813b0606017c012806106922b4c3c18e8f0e9a15bc0d381f287d30c840d2889f09aa29bc3db8da510ea0cfc3dd87df027a199c3508133248e374c3d88ad308160fa425a84b7095e3e8c0c08f430bf203547f0864087d3102c44f84d514de1edc6d28875067e1eec3ef873d0f6a1e643d28aed0c020fa431f84a90742171c7d293168f9b06bc94747a5818610441d293070fc1138619081a5060e2b82049c4e10125164e19081a50b261e861838b048b270ec407e847d064206943508133248e13543ba8a6f027a10243dd86671ede1f7c19f8307113e1e5c6f48a3704ea0bcc3d2805f1d1e15bc72a85928eeb0c840d28743860e2bfa0e8c7750f9a1d0c8ac841b085a0fdc246895f034a0c2c36a89fb0d4205640e8892712560d6c3d04743a4d61d0c471818b0daa1a8407e8c69021e19fc9928e050d86458470889fb109227ca3a1c1a503160c2c0e8891f10023f6c2fc86d50d4219fc78c93251c0a1b0c23a8cb122c215bc708881725361eec3ef83310e861ba240bc817125a27ce2ec8ec08f9b1f3433a495f884e3982499c11d1a0d24be30083e88f9b1eac3e887cc8fcf0bfc1838aa28fa304647e08eec8eeb1dd43e888e30fce389c8ac841b01aa2074497826f05fe2422497c10f18ea316408180b91209207633f87c68fcf0694185818b0646247423b929b0f6a1eec6df87df201a0c0c08b87e71003043c634810311fd1f9e7ed85f90daa1a8433f93250d8645842b78e110fae207498888fa8faf09bc20486408fa31dd40d2830b07621a8407e81d10fa212348ac842d083622e43f387d71e32043c63a8c7d04de0d0450647e7823a0b8473189f88faf2ac44fa84d913e51f4607e81a50762062c634810f06463c642489335196e0d044fc41d182b229ec4af833103a2062c65047758eea1eac33a87cda3ce0c1c0e88afe8eeb0ec423b8b210f6a36fc3ba87ab860e281a3bad1e70ceb0c1c49140c7818a031c00e429b95ea246c33a931f0cea04a414d8b930dbe137418191cb01f51bd66df879923ce28449198a0a85372be414d8f2d17251096212921e8ceb2bd448d81290cea0bdc37a8b931d022ab41868af11d8a42a41348667227e297a37ac2f7030e32c233ac91b05ee2eac33a8af10f861ed41818b9315f238dc52f86931156005c8bd85e50ade2b94359c5f921d519d679a8b92853727fc5dc87ab159504a65798af505364ccc0948af10f861f043bc92ed155904a6094829b15e21f0c3e087790cea27fc517818305ea3b5c7618af906160a9233ac2ff10f621fc4ff8a8d0ae3060c7eb84610fa201e40958e410fce04240be87cd003a0b3c16ec0bf00b904a614d91d715e2023c20484810f861ed43e08e370ef20c0c43d887f14be0c1c189812915ee0bfc35986f515ca2a340588459255a2be47618a2f00f2459c99281a9038e3644123824f2126170c06d861707e10a6e579891b15ea1dd45c986df0d2a1224170811d1c9e09bc186876f0ee60b746db87610f5e39a4164916f22620a6c32c85710ce91dd63ba891a8f2310046e8477595ea2e4c3ba8aad1d021f5a3bac79117262ab44008ad925d609bc57c82f709ba1b5475a8f4723ba0c2c2fc83330ede1dd46df87df2112473450548018f222e4c17b84dd084e20046d08f970bd2118c749830b04de0ccc3b78dbf2112282c2ba8d6690030bdc36f89ff15f204648b888010f922a341398a2f1f5e03ea3c8caf30f222db4499892f05c649fc3e14b6d8e0e1e447ef8af08f23246c57a87910faf4bac57c4791955a1e443838b930daa3e8c2fc8af114de10243dd87d70fbe0c0c5178a5f16da2b2c03e826f05fe19045d88a8c96db09bc8e6479195ea2ebc57844e58daa030c30c86170302364479d8eb88943139434a82e90aea1004745835b0fde35f43cc84a08e2f2db403087170f211aa635482d0961f10242028b0e978b166c0d4917c962b0fec1fe8b14978710b41fe8cb88b6f1a8487785b6977305644ff4b8f82b23d2a383c08f15e108e611c8706962701ec914487d89e249c489d930e83fb1254363815103fa0b5243ccb8f0cc503a62f3812708523264055818301d10926743874e81d33abc07482488fff32640558429025645842f3881504961cbc0d9807b1bce038c08482ab012243f400e40e981d2039487890270ca1092639782488ffb10a42f38c9921e2195a276c07b0ff9045635284df022a3c64992867f08ca45843ff449789be17bc832434d8852179c64c80ab1c6a195c39790f116460922047c98910fa21e4267849715b22c4c4ff808f15e62f0c27d87b50f761e6471b87df09da2ab42e98af903060d322e9c26f062a17fc7a4861b06061be4320863f0d2e1a6c369852f0ba513b62678c7905fe2ee457c8a8d15ea0c1c8998af6811f2c4c4ff8bc515ea2ee4556808f15f205ce356832102e5103e2c8916d1c964aaa0b9c1831e5e130c382408f8f86) (ReplayFast.packedGroup 6 0x3d9432145119b121edc6d284770fa61444783457182061aea0f5c0250b62174c87a8189060e07ac09592f91c863c9c75780f700be2c145708a370ae22b4a0f5c1eb064e062464e41eb83d627ca426c127092a3f24724807114e2237a0f5c18921ea1874987819703d64a8a3a7cae31e1a2b5201ac127092a1a9443e8e43006a3edc21f80f30e9d174e2d88789060e174c5828aff140e212e2ff8e2e8ba727cc5b4889f261d16c6183892308fa03f42e98789060e009430e848d11362c142d88ab50d4a212c5038159062e0bfc7358a7b16c603ec1798741146e1cf46d281a9262e21b404d8667049e091436390e5056a16e42c58f1c90972c1481a81870bfe2bb473986210bbe2f0c57045b186221a74641871f0b621cc481a8e371eda2bb22e9c789060e248c58285930d4a03f457f8d89027a1ed43dd86671c6e1f7c44c889d0d8a1244569840b1fd2174a2c9c59312451e260128771860e2c32291cad51fd22b8a0f5ca4b092a4c3c7db8fc90a36148c0ca81990a52032c2f885a514a207aa3b4c31708a2113c0b6815525591c9e463876f0ee21b4c3688e371b4a4d0c34d8f48863f071c1014299863e1a6c34b87a305311c7e23e87888b631a7418884e709aa10d4425884d11d211f408e8e970f120b84398873305fe1d8471b87a91b4a170416486f70df6156432c85b126850a663699342804b009414c87288e1b0cfc64c45038b3a484a14cc5030e4e0a64012848f02560b2c87a92f903122c0c56f8a35029e054c75780f700be2b442b8c57920710bee249807b1bce042c8f942998ae224ac14c8159004a1c9c3568afd0e3e2b7c3da87b90f8236fc3c6877905f63cdc2958aea85f711dc2818727004a2254448815902560afc147813709aa2c0c20483130a564814064900d21d22bac05b80b3023e27a407b81011bce1c345688769068237cc17d49e99fd23dbc568833f092601ec20b8db08ae324ac012829902b21c7c3da8dbf0a562bac1818d9914c90a66281872713d204ac3569161064209240c1817f0532030c006857093d3009450247278e4e24ac28181891c0d17b62f6910281f70c0c18380fa91d723ac8a94727804a27a43938ab315fa4b1450249f5861a09ac94649e98a0624ce0c191d692570c1c0128b08924f0d048f78ad091d7144c2c8917c8e7f0d6c1fc873e80ef042c03b4503804a140c4904583813a37da281c0250b060c1c5848503004a3964502866723ce385459548e782b228122c1c5830a061dd60c388788b0700942c189208d1f100434745838a0600941838ab316120b848908efc8a07140c01289208a07140c0128921004a160c74086e7860e2c222c1c025039f073c5594503804a0da650287d115f90b1e26a8ed31c3221d215cc0c31b5e3972124c6ad064244da0e7c93315f906e6099817e80af3c3c2ed8ea0804b009402b82b9013a3f6430686150d4213bc0dc8e3b058e3c540068495025649c434f8cc5049106e6350809d1fb21844306861511d63fb427791f525fa06e453881831c9106e616386450b1e38ec78a8495198a06e423981cf19e20da20e7c247237a092a0dcc1b90a06073c2b5c56b04690ae6899883d0571140e123822b039d0ae65b487fa80af009402b82b90a06003424687bd103a2da22bfc3030cea4bc447b451f85fe27a202bc057004a0ae604e8fd90c2a003417f89f310ba39345364057804a015c15c883d0afe199c33f86810cf2147c1838675146e0bcc75b451f8d42166c364902f08c2392c7d38816857305ac0c5877480af009415c851f107a15fc333867f00ad15fe00586c30b06163c7078e5f1f25015e02b88e310da36945008a070f6e487228fc323108a0d3641e8f1e8573009404f82b91fb619fc53642b9860e19d44398ab5069a0b8408e8efd15c2199c731863115a5027e35081330642491c8cb8b810c2a0032005c19b001600640ca810d0571015e23b847d11cd00960128057013d142687784dd0cfa1b9a276c51f0afd068e0e18cf880af015c35084950d92068c0c492cf23a212d470884ed1e4e0c8a02bc4950d4213bc093805725ee14242588473070e3a1240bce5f1fb1027e04f8817119b0bfc5484817804a44cc3d0477d84d628ca392c66712d5027e01288171256027c4f98495034a3f6c97e83231e2625ac2ad86670cfa1f4c2769000813f11dc26a84f90f6a36fc24a86a1226609bc493812b06060c1c0d08899140e22740ac80c902da02cc05b811f005603dc0b38e4302a223346f380dd15a6102c617402b88ee135427c87bb0fbe1edc6d2873d0fa63c1c88086670a7200ac363870d0ade1c943be809f1b1e3f12493cc89060e249a495ca4512b202744f984951de219f449549f385fe2d8a4acc183149612547658fc90a36148c0cb819509da25644274817804a1a8440b492d897a05e2495ca4b092a1a843648fb71fb9205e17f8307102d249e50392c51569205e54788018ba22bfa3d2c10321411e0e17f88fe8eeb0c8c6448cb28e9b0b84658459395fe24cc55a41d195922bec5648acd15921004573402583a200949a3818725a612344af85928bbf2bb4569931b15c1164e350848d117232dc18387968aff149430f402583a200942bf891f08ee135427c87bb0fbe0c1c18182ff124623fc47b8fdb229a09bc2fc85c70bde3ef431f457f83a2009448e44e18186)) (q (ReplayFast.packedGroup 6 0xbcc4e74113818a1e2433a8317263a320c1838b29156a25bc3a140c58f5600b6012802b005a031409d8183024e12540a78fc914e201c4089801b006a213209dcff325e20b9c24a8f191e22049c0c18fc9223a0c94107817f0196086a062c02b260a00b401280c50fce04ec23b87a5243a1ed471b81fd22b60a620fec7a503f90a6653f885d10c200d2062c0c50059031e6c487b51c6e135425581650df21bdc30286090d2e1442062c495060e0a62029c12709e20314063805300390a6644f889b1d95094e25e818083fb0c1c553402d80564c1401641f3860e2ad20b4c9e70a9500b6015802d02d205ba0f5c30311ed05be17f857f11fd05a607e80b31c42199c73f8303227e0b9a08ac2f31dad040e0778115125503be181825325e224aa059c8c725e23652016c67500561d0c6c487b71b4a135409e88750cce0cfc18385930d4a3b6c3cb8c9910e500ae0f5802b08be00b40f5802b22b2389c012841b01aa188405981eb005600b436f828f267e03bc55840b3821e27a463a8c5304be3202016c1eb00560094016845f22b2106c31080b3020609bc2ff8d4e8207043c2b8826f18e902ce99f832b19124752016c02b268e07aa015c02b119a040c0f5802b005a05a4059802500562c1c23b84d512b105a6081802b09e205a45589271227600d20b4c103016600ac6c487c10ef20bfc4fa81691496287a0b4c02b0206222c447930e820700940f5802b0166040c5588b07119a36243e08779062a0c0c48f888f14c605bc19982f302d105be447826b02d3176c5194103816600940f5802b160e36243e087790f7239a43da8e37062a1b7c26a869d0e3e0bfc4fa8e310df6206c40c890911e21b4c36886090cfe144407b91ab060623ea05bc25f228d02ce0158afa805b44f4558402b83d60094016816903e600ac2ff88c71c5e147a015c7271b121ed46df81fd0056040c39287d2805709bc6c487b51b7e07f409586a5092a21a443589ef02b20c4c295816f201a0c0c55080b3016e047c523802b1b3203dc0b38a9d029e054420488de83fb0bfc5428d9313dd07ce0b4802d004a24ac4638d890f6a0bfc4308e3710ba39bc53f8035824e13c424a818322a200d40af906882d300b40f586df004a1354147867f02d236243da8e3703e60ca40fe83150bfe4ab47378e2f0df21a4434d869713e2211c42186d3053214420fecd8904de0ca43da8dbf092a282445288a110fa0564189816f201a1a940958303016602dc08f81fd01ee00aa14cc12b01ee07f20f9c1691b121ed471b802d03d607cc95686910ba107ce01680250df905a60f5867f005a00940f98b01065209bc2ff8a0102b21da48a38d950e761e8c3ee829901ee05a214ccd950cfe46ac14c8aaf0d4a04ac0fe416989aa05a4783886d067e18fc2d983b915b50a662ff869d1cde361c40689d30ef227d2133c69d1b0d07ce3f2802d804a07cc35d829904ce36243e087790eae0c5413785ff066638bc01688e08eaf0bfc48542998d7607cc0f586df004a135407e8757053236243e887b50f6e38dc6d28875066a0c542ff92ad0df20bfc34d86970da621042884299804a1d5c23e84d50bfe0bfc432886313da04645c7914705311d5e39387d105fe27ba393c2ff15491aee01286bb0e4e249235dc28f03e607ac36f802509aa03f447486bb1b121f443da8e37108e210c18a85ff255a1be434d86970da6144235dc02503e61aec474453980b60b4a0f9c1f30f0600940f9892b03d61b7c26a847d118e36243da87b71c6e369443a8335062a17fc95686f905fe1a6c34b86d310b64d0a133c2ff120d07ce0f5802503e614e4133872783e607ac33f828f0dbe135448686a5123a36243da87b70f7638dc3ca87df062a17fc95683030df2204c408869b0d2e23dc25386cd0da623d4288891702ce10243eb83c10ade4a145974267804a07ac0f98539051e1b7c26a847d0d7636243da87b70eae38dc6d28875066a0c5413785ff255a1be434d86970da6099c9a146bb88fa07cc14781eb0dbe1354557831504de17fc6ca8887110222142ed86bb1461176e33f800b264a44bc8d381a9235609fc45e8e1f00e61f342ed824e8a73249407e867f09aa2adc0058b011b121edc6d28875067e0c0c5348d890f6e36944538133264a1a9433f84f10b661d3c29c8491096e12f426186ef1e0236422d9c0ab1fc914e66c487bb0fbe1f043bc87b71b4a09bc571874f081212443d886c7147215bc1798641066618041858aef018606020f9c28f004a14e40f989248a7307ac26a8539060624742d988f684cf063c0c882668d770bcc39383328ab301cc49c453984de1aea077c025160e0c4434e84e7086a247c444888d08fa1c7c1708e97023a1cc43998e69058e1d8471b87a91b4a14e416485c10ab203ba4f4c10301fa24224acd033140524ae17f8a9691d32c0449287d11411237e06b80dd185d231e17f8a8e90fb28246c98ab690db026c19f83bd1fca2b6a3f2c883110e4c3a37ec8a712b119ce0b383c08cb31a742fe8d868b6736243e087790f6a38dc47f867f1026204436f869d062238c477986fb0da61b4447685fb235603dc2884253949203f4170825280a724b402944ad9dca0aca02dc4730ad2016a077c65908fa139c26a8435268619cc36987e50dfa1c742d9827d01de12b235dc3110ba71c7c17091e08b63) (ReplayFast.packedGroup 6 0x4cc1909247081d044e26186dd0302030c30f80358ace0922005c0250016044c01a41359cee1d8a089c4a51725023e09a81c505a500d60058025027600d499f81ca806b002c09d845f004a00d4005813b15e6023c8ac841b02262ab457c865915c9044e40e81ca811f12344af8ad922b2106c26e8f4713ee284c4728a0b14220474243808f142a1a743cd408f9416121c7ed881d0bf20b6c76e923280170bfc09d800b004a044c546400b827600d401281cb15e2069489e800b13fe2be498e891a80174c94267867f1fb61b548998ef10bf21b0c23a8491011e002c7088b0f09ee1ed418183c1043614642ca931105cd0f06047800d26221bd447c421b90fe22d20d2c1a515e2133c047821b0782056494887ed07862ac44fa8a3a878327dc5098a1513a2102418889eb1de5086e57881a5011e133c10d92911dda0f041e18ab1162e3e3c1fb8b1513b62c3a1e1d291099e023c20484fb0f6a36fc71b8d93201a2b0422c926c878324d4498890f08123e3a10dc08f099e27dc509821b14290696899818b034a0c2c57884cf011e0f041e18159099e3bb43f68931121e3bcc47743c393ee284c4e888e508123bcc71f8f308783023c0d2830b2266133c33f93151de22c3c23a84f70f6a36fc1e089f70e9a23921e0c8f31b26243a1dac5f9228d0dfe0e08eee845b10a411640b7816e114a1b4c3f91f050d1e300922c868b394473f420f86222df208fc6151fb102d61fd811f212d00d6012820f016a009401a434388063512074c2e11cde37f4727403581d22ab41a1887b10fe00d448d434383962bc453787c10ef204dc0748aad17260c0c43f8a5f0bb6045451742c98c1620fc6b140e981d20bfc43d887f12364c3c54640e986221a74170811d060e2bc45c180e9090629bc8288af701ee1ed43dc8303151a1d847348a5f0cfe0b242e0814304ee077415d81a9145d0a663058ce72325086e2048c78816b02d4012820fa68e2e4a08fcfcb09f502d605a802515f102d605a80250276047c08981cb85fe2a3208fc1a506422b645568af1041e292c0c181cb023e325a107c91b1fbe2bca0fec3fd15cd073e1fe92cc82df0fbc006413b804a2e4a08fc1c3145d02d646080b481d30b8484c40b5876202d2063c5dd21b902d60128706816711e41fc837e805b326420f87d88057136c2124025804a00ac3944025816600ac012848f03123c843734025805a02d418b816b0056009449083290cda0cc469c40b5816600ac01280b50312031c75686e6818f123c30e8a0511263b2a05ac0b3005a00ac01286e71242281426e8187206a3cd42d58aeb0c422c0c568860b0802136465c842715bd02ce015872900560094147802d060e02cc6c487b51b7e22544488315018e03a45028329016a38bc229852b0bf202c412f8aeb1b4640c420e8ad115be101469940e9851e00b418380b300561b9c1818a65112a224418a80c702de047c09981cf01d217e4305813a81d30c1c01586e70606299444a8891062a031c0b78d890f6a38dc37d8897112603a40c18adf2576339c57541cf912222546c487b70f2a1ed471b828f09aa2c0c2ff8f490df21a4434d8697094e1b343698511213e059c56f840919ce0f0c1e08aeb0b8e0d043768ad1096248820b7c3150056224444a8d890f6e369439e87b508ee139c26a843516562484333931710ea026c19f8fe515be0ed43c386d30da24d0c34d860922f502d6015802d01660da449080b51b121ed46df8a05201a045c71784d511ce385c36886d30d9a129c1818a651122225437387b70f2a0c1c1478b03213e17ec56f8511081203dc0b383c10682379c568411f816600b46c487b51c6e11dc01581cf1566248434e83111abe1bec50285f9023e005c09dca6115d5047e015802d0166073c49084771566357c50281271b121ed471b8e310da21b4c36684a706221a7437d830314ca224444a811f0f821de43db8795060e0a3c26a8b03213e3bcc2fd8adf146a144420480f702ce249c1e0411f9b121f043bc87b51c6e0c1c147802b09aa21cc56388c3118a1a741888e310df61b4c3688e6f13ea182458c8a410a2206a407b88ea820712b415a4101a34e06a470f9078816b0c5c50240b380562bf2016c025161600ae01580b3253a02d409d80b3005a00ac26a851f02b20c5c4f988c71c5e362470b8f330f6a1edc3688dbf08a636948068121023e0bfc42f885b14fe1a944b58e3b0cce2a1c8d489df068a0cfc1a18a890c06325454540b5816600ac94e80b4818b27e44ef89fa816b02cc5ba828f027600ac26a81010d4a44ec2e880c502b20c5c18381031c5e362470b87b5094e1b4c3688dbf08a64034090811f10e61ffc0588d890f6e1e542fc889d1132135457080b515da3b1c56987971fd2101433941038d4a0c1c4004101805a00ac0128101041e05bc0818bbf03fa2ad2107c101005a00945df802b1fe605bc55a8ff303fb05647998afe82df04ec9898e65155d04060168025177e0c9c0158307140e27c47f989cf05be355a05acd890f6e1e5426a83fb0c0e02d4288810102ce1eb41a3879e829f179c2148815193219442cc872e82770094495802b0f12044e7f98103a5e20c0c17340ef9cce43fa059c02b005a0094089816f02761294077931d016503be07e84a5160203bc08186a51c76148a09dc8e3094a062c5298ff31962))))) (q (q (q (ReplayFast.packedGroup 6 0x2c40ac852b13e60bfc3db873d151602bc1bf83b5152d136613385b30a3e009425687c10ef20bfc8428a1a86ff10743e280e323c63f5218cc267095a1ed46df82e71b261652173c5b30a3d099e0168d9501f60c642fd82e70bd2099c03c85d1264a00948eb81590d2600b400581a922ce4b0c0e388870b423644080852120f2424c0848ae701b63f547c64267805a099c55742e7804a00b417383190bf60c5c37985b3005a28c419485de863309742fd80fb005a002c18c837f02561ab42e891610bd23654443854b0b410dfe18c825d0bf616cc07d802d004a0c4c1bf85e9155e4cdc301437f860e00b401287e710e62b0c0d480790d2a0b8c0918d9306fe080218cc25d0bf6056401680250632174436a85e9264a0c4c4418a3115e209ac23d84d915f618148ee45d1805a1d0a18cc25d0bf6056417f83070b6600b401291fb0c120c642e8883d209a0c8c44182388ba300b401291fb062605640058a3d025211ec2e8875f1445174626c85d086332a0c18c8a1c8c1328fc18c8ac28c0f3c6c8db45a180f2459c0e381a904124c948d38d91049e424c70f8515021247c42d0454b81f604ac356916102b200b441e8f370892181c3a9855105fe152a2a8c6d523ba183430893251e76129c3bd85508a972a7c54d854b1531181e7e791f08c0b41342534551836216442a84603910e220c1918aaf08be4bb457d45fb805a16cc50040ed8aa61b4c07645e9805a231a2efc26b1a49176e8da8b0c8b6724cc07d459585fe29fa2bfc4ad0f821de417f8a1b13ea29fa160c3f70582375a173c2f5146109760168b0083d710a42f1865081db097436880ec81f707ac01282e70d2615fc07d84ad13aa1ed22bfc02d263e03ec48f84ad0f821de43da8e37004a0b9c34983151f0a0bfc68980171d86248c47f85f9123223b42f281a921260eac53342e785ce00b498f4387870e1682173c675124a3a0417380fb095a1f043bc802525da2432089cdf70226465a173c2e7005a15c60b5931e85cf19d407d88e305ce3a0449242e7923e12b43dc87af004a120489f866723b22432163c0ab144d03ee48e802d804a002c1739333053647ac07d82c7004a0b9c2bf9173005a137499985711e8e23b448a8faf236243646a083311ab915fe07d8025058e002c01684dd26660a6c2bf86d51cb23d1c84f8667122a1e3c48b457fa66624922b8d3330f050b1e07d800b004a0b9c016933305360b1c18b860308f6247c34984310bca194c32b85f90ade451c3f786b70cce44fa163c00b004a0b9c0169333053615fc07e82f70232176c05982c70e66199c07d833f1b4a39642d985710e9d15fe07d857f005a4ccc48f84dd0862472c3b185e5227e208c41086d9166115fe00582e7005a4ccc14d815905fe15fc6418603152e480453f457f89ba3d1c4858909120248d448284490a96240a26cc2f51c250b9e26c80250b2a177c173848f005a137477a90f50312141c20d89f90afe27ea173c4d90b2a009417382f711c50b9e2ef82e709b1177e26c859514060b2c26c8595140600b426c859500160a6c47180b30cce44fc07d4595805a3b7c2ca45ab8af609ac6dc4595804a165497585df005a13742d589148b2b177c2ca802d09ba16ac56745df804a177c97585df004a0bdc0c390350b2a1bcc57486210c1632b22efd035004a177c3c889188bbf247c2cacf350059136601684dd259e00942ca84d90bbe280c01684dd1e8e002c2f488e305ee359c2ba89f88bbf282426cc02d09b21b546fb8025030e135465844d9830e40d401684dd0b56002c2ca8129004a2c1c4928ad515de0bdc26c840115c6109c6544595805a13742ca91cb01f516560168f351411164e19189f119120b8c6ab44d585c649ca0c2c637235502ce26a8595004900b60058593005a0c1c18b93330c0a0a6a016c02d03120c1c2c98025030a4b3c96d908d01660fdc5078dd1142d0616165802c816712dc0c490f5091e0bfc0939035030a05e400680b10bbe2a547fe8fb71d96017c45488ad116202cc45b45df8b261bcc192402d860e17ec005829b060e19d407e8a0701f6164c18a800b053600943499035030e27cc576802d0c16005c2ef880d186a1de47618a368093012401245fb8b26009433a92eb160901267dd87311cd238dc3b980488b274ccc2c983070bf60c4c302c9230c07402c01245fb8ee217ec1838775140d17ee1838a07030e0c1c01285fb247a244a2fdd0570049176e012847b01fa3ba22e8c3191561165607e82f71c3611647d94593801604a4165829a8aff3ffc4fe45719e5a2c1a2a5c52b01720f0e1e18744863b0c7474d454196a242d2152c3210549148e76280248a330ef42a04511855a1a1a27dc4d510e9105620a8866895b1f0c012400b8d62002a253c6110c1a1854006852c8947185453384bf0ff111e67ed860d0c224adc0068e0a88eb4b0c947445f8daa413a215cb51252d1096244842a883f0c54580435d88fe38aa133c02505c6099a024ce3109461a4c18886fb05ee0ccc08e84e709123b0c00b860904ba17043b287611be21c4c3f78f87009245bc93d83730a620d72133c31704cd103e18a8b0c87871e740d243c1956a364c5034369a3ce281a173d12b004b00940058af485b7093c12285d7042d099e74d875f04ba099a10dcb8701c5072e7cf868e834b0e8c1b4413b8d5a) (q (ReplayFast.packedGroup 6 0x17441838049095a1ed46df807680930044099830700921744064830b0226103a064c02500460bdc291826f0f4102de1378b0680930c1c2e884ad0f6a36fc024807786d2008a024c049060e174425687b51b7e008c1b480770b060042024c0770092004203bc5d1060e12b43dc87af0f6a38dc01280230ee21a4c8b7856f081e45ec00b85f9217a2bb2024c6ad232e0c840998df710f2185492384c3001a08e40c080cd036a02ec8df4031804604dc0058667027a0a6a008c0b70192012409086d50432008c01282f7026e002c09484cf095a01dc3db87b90f822ac46d2877904de0ccc185829b209203f476484fb02362a4c17c856f0aea017c51081a9006231ac1028011217d04a605b802d155e04840118137005a002c1868afb04de174c14d4121804604dc005913f022f199c059829a809302dc0648023004a0bdc02484ad0f6a38dc03b8ab70d260c54895917b1156005c55885f90ade2aac2f290ea809300b40248aae81f706a40c240498046009417b8137005a002c580912b00920a6a064c2ff0bd229fc25687b91cd21ebc3da87610046009424482f70d2a0474186803f1f0e0b342b7805f0382081c2bf40b7816e07ca062c05f00e601a40a1817d022e3d0a05bc9f30ba201de25687b900460094186813e807f1a5417186bc804700fc0ac82e704ce12b43e087790f721e343db8da50f6a36fc01280fb00160c4c295830302da032408b8457016202dc0628023024204a40d0807903b61ab48b082af240a216452e82c104fe086c52d87a714b2124c1af841700ed086e1d28411214e086a160c8590d5a458499282d321a6071c807852d1b460eac52c83f10f4e104452d42af8606298a0edc4ad004a0c0c3da8e3714c64bbc53441a18016009407d8267099e12b43da87b71b4a0b9c01f8dbf0626032405880b7018a008c0908129090206a4081819b00f21684104833b0876181c42941218606307405b800b01f60314133803f02b212b43da8dbf062605b4173802300f204a422c87b90f5e009424081a922ce08242b786b70cce19ac1678d3904de2c12011c0c5016e00fc1338159095a1ed46df831302da048422b87c10ef2009418190851b260b9c14787b90f1a1edc6d285b301f6002c558920504de06840948323149206a403c8faf19a62fc455487a7004501de03b88328343099c25687b51b7e0c1c2d983c0818b02dc01f8267095a1ed46df831302b205b422b81170f821de40128303210a14ac17387b90f1a1edc6d280fb001628640628129210a28cc51692051b3228ac3d382fb145103161338025095a1f043bc9085060e28da05bc267095a1ed46df803f06260324058815902da116418182e701f6068415780b7058201e40ed92c3018a29a42248551186a1d4a062c267095a1ed46df8313019202c418181590a561edc39e80fb228e29742fc837e816f21cc15782e701f6068413384ad0f6a36fc01f8313019202c40ac816d08b21ee43d78025090206a403c81db2586459c104856f0d6e199c16780b70d5a45b47c980c4816f00fc1898267095a1ed418c80b71a710b3e16782b48633176c01242af81f6068413384ad0f6a36fc01f8313019202c40ac816d08b20c0c2958d930f6e1cf415782c1149e01e41bf85f90c2a451c52b42c185ce03ec13384ad0f721ebc3db873d004a12040d491d30136440407b91ab0cce1adc2b7845e855f068413384ad0f6a36fc01f831302b205b443980fb05ce01e422c845704ce12b43da8dbf007e364c3dc878d0f5e1edc6d28025090206a449c8209000a15bc2ce92df0d6e1af464c8aad0cd62ae43d38aba834300fc13384ad0f6a36fc18980c9016205643e08779004a0c0c842852b0b6628640d082af062628b4057841d1b3228e41948a2b228e02dc69984050bf23b1c51442af81f60b9c13384ad0f821de41898025210a1ed46df80c90162056429587b70e7a28dc4288a2d109e455c51c91c10c2a13041d6837f222a3aa20d0c03f004a099c25687c10ef242142d9802d0e6d00fe1738b7504ce12b43dd87df0f821de43db8da50f6a38dc01285b301f6002c01f8849108a280c977826f25da28244f8812b0d5a0c6418587091bf60b542fc827f0ace3b644fc84930582374c8f88077003a04a407b82af246245fc0d089fd0daa1684201883913b2173c4fd42c18ace17e450189cf00b6444417a8577247e119c1608bb4863316cc01f8267095a1f043bc802514064bb44f8884510920b9c07d800b06063b0c4ec89cf0b421eaa01fc2e704ce12b43da8e37004a16cc18c803f0de61a4c194801706060c544fe89d91f0a344c0d48a070bf2327483c90710b86107406683f0807f0c642d98a09007e0ed222fc079041103168b68591094e1c2a01fc5b3108a2124173830313b206a406284490aa241e401f913e818b16cc13384ad004a0c0c4ec82e7035203ec3db8da5099e281c03c820913fe16743358f750e1a03121dac5b30b26009218cc2e704ce12b43e08779004a16cc4248845139e0bd47618ed706161eac22f8a0885cf27cc13382e702b212b43da8dbf062605b422c84570f821de401283030a560ed417f80fb063204ac3dc878d0f6e369471b800b1516290c5488d99255a48141378a89152e102435681290f4e2a1c2498417174239e21dac0fb09b201e413384ad0f6a36fc17383130192) (ReplayFast.packedGroup 6 0x196610e82311a410e161c2838d08e518be005894c8c3b002c4d346098016268a1d4c0a3075214da2b4c56905a5181e11d8d4c8c0b089c682460381221fa22c8cf3f08523acc32b85912039173e2e7839a8ad715ac11545fb890611fc46845398ace43ec88880de834f26342048984824309b40d340f3a1aa457200dc009003603cc09040c7818e093a097c43f025e09fc29c425984b217ea143ce772049070e26881c31fd1019614a828700c917ee6a98c7a8be701bc8c845eb857a03cc15a45e985aa2e745cd805a827b12ec73b856502790b6e07f8a928367001c0d980a705b5112e23e844a8bbf380435c40118246004474145db8906046477190ae83bf049c0c181de8bab11e477845d3a3ca465a02cc4f5081615e4922405589e2015449680588ba3184c3078b5a8b9f03741ca45b38b32484a2d5c4df07d2119c75e45a1881615d482f438f8bce02ac64c84290cae2cb412591a1071e2c8a120c6d51fb61bac12086c28b2b0a0435443cd8a2a06d42f0909283b3312c61f86b518a1070e33380f7057905be0ec81c2826305bc09843ab85d20eaa080c3cd0201121e24387168b2701a47a140b5899602d2284c48d0a110a5e147829681c30e9420890a71d7a05840af80e10039160e23b848311ad15fe0d2826313b915f600589cc8aef002c4c641f78af201840fb457188ee26222accc731a7e11146a54557880618043a445538cf23e4a2a8c00b1315041e01081068a9721dc0014221844232fa299c7a3115d003691a800d091a1ef2292c51320ed148e4d1868f1329147e28f83228a4338f48fc86568a3f4b3c2588189211a0b2c24684eb1e2625ac09592f9261913ee179894c8237008408d44ef8d9e2642272c29b1311136600589c8899f002c4da44c380162712256c00b1295129e2fc84a088bf002c4c1443b8016264220fd161220a048220ac85505a5103e00589868783002c4a243b5801624fa1d6cb8707a90eae34a8e9086ff002c4c74369801624f21b2d2051bfe490a19ec00b1325073e05c81ce8677002c064432f801625d218cc00b13090c361d480a500550c1e005897c86070c044bd42ff8016233a17dc23f1b950be62dc823f0a922d2a173c46108da43ba04ac43d0db6025438242d19b16394204ac4ef0dfe0252096c12d259105be19d833d02dd0b3e1f6870106ca407a160c5d51e1d0abe2a292e480af17ac02b4267847a449a04ac4c5012a188a12ec6d51d99095e01b918a843712dc7c04205896a3ea20f9c4b71fe90796005895683b7150c6ec41c38aae14cc2be876d1b09068636b8ced225906162df8fb482db256c0e1898082b316fc6d9917f042d03be0ca80ee827f156c2b186c8827b13c49954129a04e16fc2e18c108243200c169411b8272041208bc091082a085a089c6471f7d04062a38fb081fb268c05c894081ab264c188897c81930c544c940b7861a25f2059c4dd20c900c62ff803080ef26b474f89aa8093250449f8341128900d61a089828063271c30089b6805b26bc1a089a0804716e42e18def042d005e28b85250be500464038e710fb5001600281ab0ab1002e005802d004604dc2b8400b8016004418189d8801700c41818017095a1ee4734801100162924740801110e5002e011813700161c7c14d40178606005a012c6af03c9005e25687b51c6e0044011802505ee29a434983152256005c2918d1314c629742fc825704be299c0618dc718ad00c6008802d1b2900460168023026e00440c5923d00490046059826f0046004402480770192009401a8031232e02cc25687b91cd2122417b813306421ab492393250efa223c8d380c522ce139416881c71e5209fc92d4031806a012403b80310dd217bc059832f001612b43e087790f721ebc3db8da50f6a38dc011802509120bdc09b80b7203622ac6d68d130aa61b4c317888d11122b7414d8ed701fa3c3433440b3804a008c17b8d2e806b004402480c9264a01dc099802d01aa1ab48cb8321248e00d451e91a704920b440e3827f01661394794925a816709bc45d403580160044016807701aa465c09983210d5a491c02486d501924c940118137053602cc33388f515f6221c56d84e515ce00d41cc86630202060201ac88702660c843569247264a00d46c8410181620334813918d0e350356012802d00ee008c17b8afb22562c02064c04900223a042f484ad0f721ebc0128077004624ac349916f062a12b43da8e370046009417b82ff0a46344c3178a9080ef01242f280110266008c01280c9095a1ee401887af073201dc349916f0ade0404185817b0302035405d80cd0ca2188c12541018046009425687b90f5e1a4c8b7856f05ee122480d87b71b4a1ed471b84cf0c4e04dc00585231b5a344c36985f90aa6194414d842f01fa13ec1358a93066a0de4438866880ef012403b85e5019200940188399095a1f043bc87b9099e0044740813300460bdc09b800b114e228c0808a390e6a3b0c56a830b085e05ec0c080cd0496409c328856f1d920a6a080c10104fe44ba064c049002201dc740802d083e1794011802509120bdc09b800b04ba220c44380c91462040413f8117225d03261358ec30b5636e43b78acd0ade38dc217911f1a2501de02480111d02179401180250bd212b43da87b91c6e1ebc495869322de15bc17f8315002e344c3598a8a8093))) (q (q (ReplayFast.packedGroup 6 0x6fc1e2819507521cf40bc81831f32137c411872f0f16002c3c88993119e25f41348b82843710a440e85e3029e08b40df819507521cf40bc80d709be0f4435483a70dde06543fc874903d7161c2c881ea837f137c3d081bb0d52458a0bcc429029e08b40ca81bf02f21e84141821a8473028c0b09236837f10a407280a3037d08b601e803701c506fe0968b5482b73acc3d0807d0e5d053e05d814f0bce05141e781be829f053c11680cd1d660b343d0872f0f56056a116c429029e194c3d58220829f1f543978503017602fc0ca87d5008a00740df872f0a9e02ac26f83eb105e0b341c78edb029e16fc3a941bf837e08e40048283075a08b405583a7219e0b321d6c1bf0472002414184290376150c32b42838a9206ec2f342398852065405f875f0176007402287d507aa02ec41941bf817602fc2148195104206fc00e8045075906fe4108429047219442a1828302b600240df872f0fa90a0e05f80bb104206a40d78195003a057c278843f0c0606a416680cd044108e62de8821018602ec05f8429032a16ec11c81a9036206bc3d5801d059a032c2c886250a5a1c2438384490506144433245918b0e46e211cc42910422cb441084290b7616440d680c3032a189432b823913ae05dc16345bd90422e322ddc0bb017e16f42dd8822906705140eb4511856214447a8482f85620f7c7a843cf879e075a411c4f11b3e065400e875f008a0f4a410c5e30bce2076005830513211dd619f8e1d235119a63ba8668843308646f146e784321b9a351c6a30cd1180e10c8602843f087c3344005800a19a240dcb130cd1164610c8590818f031c3344241843209022b5c2190ad5206694a8668836706cc3344817a0fa19a23b8c7710cd108b61168668879b0f343344815a34219a21c7c38f0cd1204e10c8c12861b0c3433448118432446a401c2192245125e24b8668802f086400b41138432044a07dc0fb0cd10b1e1638668826b04d43344801978a19a22f6c5ed0cd1053e0a7866880af015c334402b805619a23ffd09f0cd1022610c80888ffb08647bf41f1843207c23fdc7fd0cd1084610c82108ff308644b647ed9b3219a23f4c8350cd11f9e8d586688fcb086465347e18432449a0a2c2190289149e29386688e9f1d3c33447d9843239ea3ebc219253d1f5664c86688fa308647df47cd84323cfa3e2cfe50cd11f0e10c901c8ec71d8c33447bf84321efa3ded1670cd11ca639486688b4708642d147b1843244723d6c21922491eae10c8dc08f53086442b47a7843241d23d2d0790cd11e8e10c8df48f4308646e5479f8432371a3cdc2191b851e5e10c8d648e031c0433445dd8bba19a2121c2430cd106ae0d58668837f08640df423d847a19a2056c0ad0cd108fe11f86688f2308646ca40a5814a19a20d4c1a90cd106ee10c81ba8baf175c33445e78bce19a22fbc2190bed093e1278668835b06b433445e18bc219a20dac1b50cd1091612286688143028433440a7814e19a23c4c8f50cd117be2f786688f0f04cc7804287850e19a218ec00b1375083e367831d041d02ae05586688f07338400e4223972a08741118b7e8efb08c4624477b845234122acc5590ef6351a2acc21d04623472112c225045e08c46218c4d088a302a112c559047608923bdc2291a111dd60d482b28d1f16fc29642878d1e0a1a09ec68f0279077e34781de8ee31a3c97145d18d1e1742070c68f01c1107e347841e83431a3c0d042cf8d1e0b3a168c68f05a10b0634782c081df1a3c077476d8d1e431a3b4c68f102d0d163478344818b1a3c062413b8d1e04ea09ac68f0269014e34780528bdb1a3c2f640578d1e015a3afc68f170d1d763478b108b271a3c2c9469f8d1e1a7a3abc68f17011d4e3478e6684731a3c11c474f8d1e25a23a6c68f21611d263478f3a8e871a3c965473d8d1e3d1239dc68f1d9d1cde34792e88de31a3c37844758d1e11d2399c68f23bd1ca63478e1e8e4f1a3c40147258d1e408a0bec68f02f9165e34785968e3f1a3c807471b8d1e1fea38bc68f1ced1c5634787bc8e271a3c728470d8d1e382a384c68f1d411c1e3478e5e8e0b1a3c3f045d98d1e1762380c68f1b2114b6347852c803b1a3c00e46fda41a26b237ac99d1d3e267a373c51b20c51b7610a8bec8db3351c11d8c30875b1a3c1d642138326093c10946d3801625022d2c36b0b491b0e24a86c68d7b2e7c3ea8b5e8673314419c8c448d471a3c35189688bcb179433442d78d5a065c0cd832102660b5a35dc00b10551ade4888668833f0bac0cf827119a119760cc8195234a306c3344247848e08ac33445638d1e16d42b18e770a5a197437546b38a264302010c02124951aa625a90aa8d331a3c0cc903a81830d9c06091648cc7048c18784770cc5157634786e9055e1374246855c893b120c08c830f05c212740a14697862a3daa348c26f1db11a3e005882e8d0f033433ad027059919ce97886688cb30dd46014237846e336a166ca6b0497092c334424d8cb234341148d4c832709345288668831f0cc42d840f9990e3622023c18f03260b12010c04701f200843b0811d0e2a1d7412d82cd058a1a6413e466d85e611dc26484f90f821de43da8761062204742e0833303ba3bea18ec6cf05c20c7412d8e2c848319fc12046698016258a331c7f31de516c633386e10b61055693e81551d29) (ReplayFast.packedGroup 6 0x5560eb8244825f2b644d8899924763fba03bc07708624564005899100ee4c14005893d05960bfc03b9305086212347828155005612cc8ed90f30de64424005812f06020c144bc8285039a0ca40ea412f823201dc338820f001625d42468f05096605548ed802b096a002c275882b12fa0c147f586a50aa604bc351824a82ab1bcc982910908624564165848d00b605ac0b481170d9e002c0aa89a3132e23544d88341041e25fc2908d411fd609ac4a941558172182c0aa4117801626b446d89b5022e02e4195416b8de64c14884843122b2002c02d86d3095a250c36782c902d20ed203bc05b02d610c40b783691d1a061c81a84b70a1a11949698e4102f60c2c10982e52406002c4b886cf0de601dc13d82c905e30d044d84213a3f23f347fb834f0a2a084a172c187196d01de005807715b105be21882cb0de6002c02d8f3509ba3cb486c88c90da6252441283b500920f0449482f70d2635dc17883f91276250c826802b0eba345c88487630dd608748f6416b86fe05bc18b816b00160b2c46b805b11a61bcc1728f2d21b223441a083291ad90b96005830311b505be34983170b961fbc8b7856f05ee046439890b9061a017c3e484e7001610c432a85f91a26201c405874702de49e453d8359066e01341b9815d211e20c4172899886570f0c93c430d82320c5c2e59224849f08d412743098016136417a895a86071bcc00584e513260dfc46782f71d3d0b760058996852b1644312428d972a068610e82291745045e005899e81233e7c1f2405d80ba007202dc4db1d321fa47cc881c805b12cc928402b80b60a3401680910832136c1d2802b028a3b9a02dc2dd052a045c016841903320b2c0d0805b1b7610642c78199091a068471e828d049e194c2df80ef001623f44d6830112ed06862f287630342194a02dce3d051a00b481a8419246a0c0c28284b321e6016c2d392a707ce093a02dd1090016205c11f81a911fa016c4d5927700ed0c0e016841908c23e3486742dd883200b404887a8852b00b40488419052a1eac0a2864c852b106414a823f0cad0a561468817005909ee13d8998822f045c016428d805a04a606691d680b7002c90789bc805b00b43cf84191a560fc2016d235067a48d481a9109005a0a541af83590252002c20c84e700b60b74349820d0bf2344c4028807101636943a3828d12961b4c4a288af07690a360b792db05190b7691a9035221200b41bf416f8232122422d8a7a80b740c41868622805b106410685f91ef212cc14a835f13ce148431686b106ce04a481a923509d6189c0c4802d2682166c0b1832b07ea08fc10a816e805b002c02d88dd12ba26fc179826b005a349a02dc46f08c211b4233805b00160b7436586cf0df2202c3a3826b119625444aa8937129e0d0493c825b1a050b761948d388577002c18142958832170c1f7428d8016237446488db11b2234446b88d3228e14ca094c419246a3e5c10684610c2604a2142d341100101de03b8ae284f71bd44d0406586e20194142829484f30a3415d420d87e60fc4230903680030f6c38e827904f60004287820c85072c7458f84c48467305c65f8233194109762ad868e84971ca412542398cfe0af210dc6a50d8508663eb80e284231b543c441e19b7e1ed43a2879d218a11347aa41a3a35a095c0a8416f99ca05bc6b84173a1ee1c3a0b7cd0102de31020b6c409080618220a7c00b061104f60c18fc88107020c69b821d1a1d020e118877a806305b4018814f032a068c2a485b5027a137c36a80830c3e34ac2b285670dd605cc3d3879b1ea207843a6881083c306540f0803d03ad078639e82dd0039068e018825d103a05b20b9c0bb047105b60b681a902e648220bac26f136505ce24b803082db00c424b800b1322002c055816d049616fc10b814f129a003c886898d042213340ca800b0156092c2df821702c2001c00a81df0b06170c813814f0bf200c4278827500b2260c211815926720f5407280e30d56156c258921d071a0e143e0878702ea1de405b8cf31a6a0784199416d829e084400580ab0bf200c410c818302e6206c29c81db129a068c10d816c83472ac491c81a28437133413a8059130505b6261899f02da09d42bc8cf48433002c4a685c7042217e40a7800b119e26344c8826b245613343dd80590fbe260c31f8403081a261a108ccbd0aa1081606682cc81070e9420890a70062137c36a85ab02c2208a018c00b029e15dc04185f909c200c209ec5490431020e0a78577197a020c4e1826f027a10441d28e5d134207ae2058d44827b15dc13793448107020c0a78cbd13161b3c06486f91016396c2bb84cd09ea04f47db8982837f02ac40a413d8b0622cc30d4083829e15dc65e8083001627044e689bd0bfe0c546c487b51c6e13bc37c4083997a020c3f6800b029e15dc13786210062353a054c26f1a81020e0a7857704e615440058083049a15240eb80a9027a0f2c1a18986827b0e9472e80a30e5e137c0ca8411018615541d283e9214e1f2c2b18461027a208a041c4df037e17bc05587ff0b86020c10241bf89be08420bcc64321b613f20adc5fb09f9053e0ad80ab029e10a43fd80e282b7053c214881d0bc605e40ad80e282f320740ca84290bc60ea40a7822d0e7a05e406b81bf0436153c14181eb0e2d0a0e40e821b089210a42f1814f045a)) (q (ReplayFast.packedGroup 6 0x4ce2017cba9005e00a61188028805f00043e682b70f4201147e6843f08ce11741ab83c7044e2e543a5858d073a01fc086402980021e840228fcd0a9e065421e843f08d211745db8bad051a01345a183c90116007404785f30b3a07ec0bd8b910052079a00fc0010f42171c0228fcd0a9e065421e843f08d21174146804d16720f240458ba1003a023c2f9859d03f605ec994862b1749000618f8225051e007c15882ab005e06a4020809900ba018c5cf8b97174e02141de8b39047a2e5451b814f05be00043b54085801626b2031c225003e0ac401781a900820264198805d97322eec37086ca808312ec112801f055600bc15884b10dde08fc12181950082018c234846b05a62e5402e808480c712ec112801f005e0ac425886ef047e090c0ca843d0e020104233845d0ac2018a04cc02f01d602645ca40eb803e00bc020819504162ea41988bb7048602146048c5a813308fc5d18331176d0216233845d00c70e6c04c839480bb3024025cc5d00160cc4994897c805f00bc00f804b037601345a182311671012e234845d044a007c0258467072a0e6c0178227172a010418f843f0362466c0fc869904b601340f2874a809b08bc11d8ba2809700bc1138b95063e119c22e87b1072e074c1a7402f803e01040ca846708ba00bc146808b046a033c06c805d073607ec3d6402f88ce11740178b85073500be00f81bb063e0654233845d0f6230242ce81fb072e438c0678b95043a2e945c58263169d007e112846708d211ac22e81b50a9a0ab400f802f073636ac026804b10062e640fd859f14fa0b4c26a8920809b08940d481b508d600bc6d5801f055a0a3c0258373172a2e645af8b97164a29f4476800b05be018c08d404b88d600bc6d5801f17322d7c59c8a7d02ce233a017c01f044a06d4156828f00962e645af8b9f172e00bc02681a9047e090c5ca8b3902ce04e2026c1b5003e012c2a6831f08ce11a422e88110f6207e41ca8b8b02262e942b6874b04c22e52025c01f00962e8c146823b06e62ce2025c01f044a06d4156828f063e0dac0d4804b172a0dcc5cc8b5f173e2e5c5d18b3902ce009c1de851912a21e04179872d0209012e1b58225036a007c0d482ad051e065421981910342021c5cc8b5f16362e7c5cb8ba3169e03ac01783350a6a02142d787550eb6373438887b304fa0d2c1a4804d00960b0c32d844308820ecc8d781650271068610582cc8273253417982df020a018e000872a803f065421f8139003e2e5403181ed03420e320f6c21d0485018e19b8224803f04e4112801f036a153418f846708d211741b98b3b166a018c5a1874b047e444c408839503f20796089856c80c72cf4017822506d610f4233845d046214d40d481e5072a2cfc0bd83b7168a0d243bf806283cb0e4c5a0863503de10bc0f24139844a007c09c837306622cea0e9c64b21c504e625d84bd044a2e542358dab003e12e4258821d0352074c59d8b35050607b409c88ec83a71174233839701b60cc45b941b5853606d411a80db16f506d614d837306d606d435e8b5f173e1fac01787850e460dc414683af046a074c03e80cf164a441c5a74371897612c412186ef17461b841b84235832a10fc233845d072e0e543d8838c836b0a6c1b98b95032a08740da843f08ce11741c6839701b608d21b9c31f21c106d614d8225032a090c11e81a9036a0dcc0438b9504ab09545ab438d80d61ca21b9c46708ba0e6c1cb83730016388a1b8c00b13790a6e112800b13121af414d801f168d0a6e35e801f166a111459e4099897a12e421f806b01a6026400e4225844a275c21e846908ba0a6c2a68c3a8537089401b829b00fa467a14dc4bb09621bbc9044225871a1174233839b0a8630841b8831f087a11ac3ec82270b3a167c5ca8dab0d16438c112829b05fa25e21c6c45d08ce0e6c2a18195087a12c41c692af0d161624143438d98420a8619782a116d60a7c5dd42a185420aa45b0438584da48e21b9c6490b0a17121b8c03d032a119c22e837107360e5c960854303f61f0c06780a100b90dc6233845d13ae2e1218fc423063d0d3e5ec82311751096e59c8b3704b62cca113c227043a2ce21a1cba9066f007c5a4431f8972119c258845d07a20f4c1cb83950f62090a188c22f04a10c0e1818604861b30ac181c22f043a308a0e4c2ab039108d65bb8b59088a2dea02ec46b08ce10fc02e41bb8a9201040dd422b846a1f8411542f18b7215242fb4145828a001c94042e78c0e30da172c31106661dbc3bb8e371cb60e4471842dd8906321c91542cf85e61ce20b5c5e512c9047e08f84bf0c2a40a421582e702d507861d183fb062602e40f0817122ee115c94342c98fba1f8c3cc8e5b125e126427a42939fb63bc409f86170e190a16039859302f909ee17983330ede1dcc3bb8e371cd2396c13d845108b21bdc24d84f90aa20bcc199876f1c6e1dcc734827b08b201dc7a4857684f7017c179814304f60a1403b8576850b120c23e800b137109ee2278f4884bb046418b83331d621dbc3b984ab1c6e39a499786f68497002c17882dc80cb17ac032401b802a006a0dbc1b702a9083e848824683ab162c18f41cd87f2207a0cdc07b1589046e149811a82f7066412e40c180ce03020b7c19b0cbe14b2077c51701dd0256353809482d70b3c3b641698802121a01ac0351311) (ReplayFast.packedGroup 6 0x35ba042c08518020dec6b5408586ee196203fc22f17c101be118823b17bd01a6181830c8063085c311907e802f1c841dc83bb1ab5003e2418e6c800b01bc0078041002e433c0024017848a00140668030801f090402080870ad6005c40987e50dce11d45e0820300d201cc061807e800b01bc5258041008a003c04380850cfe278400280fa810f166c308902f068902161578c7e801f01bc52580ab0cba031c0078007002a01fc12480f280ff3d3c19081330e0901be0d48241103900c6037800d09e202fc05d90271fce01fc0ca81af035200c400e817d048210fc0af86ff012501fe10080cb02a901be16b83211f5604cc0be875721460a140bf80c30cc20a2c0d7804108e901b63b3806d130a132c4c9869d057e0354414882d065e01fc1bf806f132215c471c407f8d3a120417188ab028243248ec82e50a621ed471b86f701da1bea037c82b1312018c39d8ff3119e19b44a6406d931211dc4c9869d057e03540368d89214a1ed44c88e3715021bda036c98900c70afc4c68d890f821de4031894d016e3bca031c98d1b121ed471b80631cde264a031cd890f821de4031893d00da4bb44c7406d9b121f043bc8a4b0636233a031c36f061e0dfc1378d890f821de43db8da509920ccc16c82e1065e233c8998079103a06a44f28209130615bc0e19155130a171c055824e80bb4864755917880a308bc1188c4e809b06540cc8246809716d4384404987fe101456b402f89221b041b087128053132416d400d891a00344af804b0b6e1f1c350802925a6061c81a8db5096a3f6427686b30d1a01143648185005e09340d440458082083a014c48d001a257c02585b70f8e1aec35080490052442c20d8505096612d425b91db1fb2186430b8713021e0c8c10783df008a0b3401e87f90142007439380f4808b083c0ac8267204e038c1f7846f082900a6024851f00160124185804b091a257c00680290089012635d8724808b247c46988c911b6073c46a4029891a00344af804b0b6e1f1c33386a1008a3d5c28284b5098e3f642fc802900921b4c4a3804d1295012635984ed0bf216dc3508119130a014418e89b3009211f492183590e823694223833f07b2173c06b817b0599014602684cf0dfa412a026c5cd1a9a35fc1fe8174805322e402681170052017402880a9135101760ba8d4080a301441ad8793009101460e7899a805300a493c87450f3a0144125832b212a266a028c52313510116025848d12be003435083f7085a22e40228db5096a3f642fc804d023232dc014805124f226a44ca81cb134501467d0824a809b250c369893f128e252c3fa83c0808b10b4246800d12be012c2db87c70cce1aec350850101b6093c166854d012e013433c86c90ade05ec3b4858b008a250c369893f0d7e0f02022c4fb02322d3440a80451319013602587c72526027404a8fd8809712344af87c70d76003435086d509ba14247ed867720ca1f4409f82868093002c4a389a91366046492180b907460242022c94d130605a44c340418b7e16d4123402f801a3f646ec871903b614541074029801603f402480b904950036005848d00520104006802e8083129441d402f8d76175490440298dbe12345b487152411007e2df864e80030004022802f003e10fc03d810c803f000400f802906ae0d0c1f5402f803e000401482fb172a3f340ca87a1087a17b41e3846708ba0e74604856118ba0cc462a4029803e00043d08fcd015600047e684b909624ce200fc01f00520d3a00fc029003e1b7c00080451f9a153c0ca843d087e06a4346802f18720102017c4b9087e12c41c5806f0ee20f5a014c029003e1b7c00080451f9a153c0ca843d087e00bc0d485dd0d1a165c103807f00830444150402f80960002014c0011f9a07ec020401f80023f342a78195097210f4258802f009a0e2400f80510d0a16242f6821e803f00043e6808b055a00a400f8ba280a300047e684bb0ffd01360178001008a3f340ca84b9087e119c234846b08ba01341ce805d00a217bc29b8087047a1dc40528b950be601b48de85ad0cfe107c29d82551731017622e802f0002153c21e846900b9013601780010a9e10f4234845d009a01763648684809b00047e683c709763b32017c0011f9a12ec25c84690962117402686c7005e1bbc028805d18662ef440c8bd317b22f745d486b50c6a2c6202ec05d009a00bc25d84b10dde01440008fcd032a12e421f838b07ae021c3b8878b00c6195c2614063897612c4377846908ba1b1c184863280a300047e680410f4100be000802f00971efc025402f805e018c0d4805080c700041ab802f07d60aac1a1404d80ba00bc0008fcd032a12ec21e845d21e2072453a80851812022c3c4804d0bda018c5ca856106623172045c0010f42012c2c6874a810b00045938267000212c41c48fcd09720a3410f4063973229f400588da80bb49bc017404d847a08fc593404b972a0a341ab82268083119c22e8423238900be0008fcd09762ea4017878900820f1c2f3804d009601745da8bb30c722c1202ec0011f9a01041e3802f009a0174025c23f172a00047e68195087a17b4604856100950176233846908ba1b1c1ce819b00fa14ea026c0011f9a00bc0208195087a17b4022843f08ce11a423582d30ac2071c1f582b703360432020c0011f9a00bc25c84b10156)))) (q (q (ReplayFast.packedGroup 6 0x1194231845d1ef200b4209820d0a7a48d42758023206a0334884815500d2179490481a9052218bc6e482d50a7633ec69281dd17f900b6286850b08c225ca015c02b246a40d4194402ba06a106402d802b22ea47e422f8085246a4422015c02d0056152421085e08057016c20c8c19246a414c22f802b032a00dc32a85b50c2614b405c85f7001601dc03189af0afa272c4df8d7900920aea05cc1950bca07c436b84dd0e921baa015c02b02a902be3df85e4805b106406580d70a1a00b4285401f86220762004c5e50dd219cc05c824f0012095c0b180dd015d00262f286730d7605940a080090b3605ac00f82948013179412786730dd202e4087867d065e06f40048dc504b102e605c84950bca1ba433b8673065e093c8d681a3024a096205cc6bb0bca166c00f869e80f701ec22f40b7839a4c6c314873e815f32c499d829f065d02361cf845e80c701dc006899280ab1ab40998e78809b3c3415484d0809306a43174035862602e4201860107c205c4295917708ae12a494340339e7a328200ac3a51ff6117a009c5c70599001e1908133035208242ca813a800b001c0058991000a117c0098551002a060c46782f70066261c057898d1d12203c13786950f7625f43ef85d28067001400580150306233c17b845f000e26440098551090a0ffc1ad815b0f6a1ee43b087990f5e1e34019898d0aea3ce492c905c8067112474080b7130a25f42bf83aa802b001422f8007001626440098551002a049c7408e4112fa0b8c0198987007e26342248985042600d46ae403f8aea09bc164834680673a044be86950daa20ac05780c3131a443c2d084b7097a132c0708984802b001422f8007001626440098551119e0bdc00a8987015e030c4c6840b1d1209bc34a925712fa0c2c0dc40158aa2002c4678005000e117c1ff835b02b61ed43dc87990f5e39a400a897d02660c848cb8f5d02fd00562718485001600fc6c6842525f63e1c2b98435086e10e415481068027002c0c390351e6a3a047038013130e26344be84a7119d001e003845f0aa200341bf81870016005402d82cb10f2261427284d512fa1a5452a4015a06a002c4c3800d06fe061c4c68015265a25f4300863b0942261487a88ce802b40d40058987001a0dfc2fc863b197a2612003c45f001611fc2668007131a001427a85750f721eec3d787df007e25f48cb85f90d21001e01986ab000a0054024870b097e002c28986df16d20c041978305099a117c24281b30fd2299c0be898506a6261c003818316ba233c3da87b905ee1cd43cc8e690c5e06942c380c504be099408b40498016117c0028305009100ce22f800500160c140198049864225f434a82e30fd2261452a898880671b7c22f801516d2002c180832f060a1334019898701e21ed43e087990ef2001c0d987e902fa0f344c281830e0e06944678fa304be20dc4be40338dbe2da4180832f060a06cc061841d02610056182800b0bf21854003c4cd08be261c1ad80f10f6a1e647e387e913090016005845f00921b7c1bf8007002a050401980050c5e018c2668b69130e05640bd83ff119e02344be403386fe0054003800d0092154436f800b08be133420783ff01e21edc1828b690f2a1fa439b89850c9e0e8c2e38035077d0056005898d06fe003400381d100921b7c005845f04de048423f90bb0f761f7c1829209130e0164300835d02a218bc4c285c7037d001e25180c306fe003402486df000e138453c804d002a06840618495024e292c0c18743029a01540968e4101be1e8c0608728802b138436f803303060682003c19306fe012436f80070016351490480050309001e1bf80490dbe064c30b819b001a1044026810d0c46001c00a816103be0686005855112fa26344678fdf130904362088617021a068416680db23ad043630b8411018604140228155232a17c42db80a701b6151424a812d021a09e4904419b818604cc16b8321030205fc2608161042e066c06d8411059a05540d0c5490be1066e0618d970262429c11689610e520552019c0c3006604b4270804d0a81064e1bf845f001a0646005924d0aa10126024812186fe018e006855080b318041ff812100b21f7424c8799125d01261bf800b08be018c0a0882b132205640bd8449256e3fcc467897d134a0124046862e80c7002c21d89e11312018c4be4185870a18ba0bdc14106420d320bac67f0d761572048c0910a5905a62cd8167835208220b2c41d0bca1744329415f8cd63e1424084cd065a380a091c12309060b8489441598e3605020a8c26f1b9d050619786bb24120bf40a0414f8b860b320a0c5e508f21ba209fc6310c22183438941258256049414441398c6e0af208dc1250212054208bcd3517e20de469841139ab235841de8720822321bc1548fe8820b108411540f381e633aa07ec7ad010d03ee3df81d681eb01bc5fc40f3846208da076c4df0e2e03b433d86ea81db1c5c2ec8ecc81d72d4c2f780ab0325035605d80bf817e0ddc5f7821d17f5031e05d80bf06ea352410e8d1e817f350410e8d168177351410e8d1a8153002c05b40a5897e3e8a04cc43d044606642dc852c812f0ebc1ab907a812b0fec67390608127035c11040918e260a0415a404d8a3614a42f8804c811f4a74087401f803e0b32045c4db0a15021e02882e6810b02146038d6906f2) (q (ReplayFast.packedGroup 6 0x27c016401b88ee032a00cc0190035043600087e6820b00043d2410180021f1207ec0eb0a6d038607086e881f7000435b40f580022072076c0010ce503ae00085ee81c300042f240d986d60d5206ac36b06a103361b585a8818f0e7422f40c1872a117a05fc39708bd02ee211845e8147105c22f407580ea117a04dc59d08bd02662cc845e80fb01f422f406b80d6117a04bc36308bd024e248845e811f002c4144057801620b202ac00100ae4192002c05500090226099800506420ae2043c59f08bd01fe03f843a810b00043b1402d800a00b43508a7281072af43c79121087501460008210807b000424b4033892a0a4a00fd0150c5d000604180510002040422f91d701ae036c10a80d48003014404380010b1216342c283af010a168a000c051010e14f40008033003e03b4835401f80020214028400180a2021c29e800101122dd400f40018002026200fc03d003d022602880870a7a1c5c0ca8104803f007c044408780a2020c1ab91d70106035c06d8081043a0e7c22f8051010e023c0498377042a3462049c2151a29023e06b821d0db9021e06b821d01b60e7c22f808706ea0dec10a8be8810f035c06d821517d502061cf845f0102021c0608bf4810f0dd41bd8bf281030e7c040845e810703ec02840819a862fdc1bb8d3c80a3021c126801f0106028c028403d807a041203fc00906fd01be235825280a31e5c3764033832a0664075401f803e137c0828fcd006601fc040806f08be023c1ba8050811f1b64117877c80df137c01981051f9a007c03f806f09661374040823301a20fdc7c4808f0cae15da040c01f09be00cc0828fcd00fe01bc870809280df0fdc1cf845f00de4384070855880ff007c26f81051f9a00cc3d8808108be020c037c05106ee03d4037807e80a30144117823b1a7d0206082801f09be3f3401983f709ba12cc040907b0aee023c7fd8f890f5608148eb4081820a03f400fc1050dca137c019808103ae438c004837f012e1ec400f409783ae0fdc10c4081820a152426f8fcd00661374259803d21c21ff4040809708be0fdc05f87b1018d02061fb85770fa20fc404740338066020404d8086810300cc04d8c1f0066020404d84df0176074c0eb40bb806608bc372809b09be075c871800904a20dfa040c033045e3512028cc2d0462310a019c0510066137c082808121c21b94126408189be04143748fcd21c2025c22f80bb01b60364325810c80a300cc32e805102421b94043405189ba131c005803300120dfc066811709ee1ed43cc8051182a00241bf800b09be131c217841d08be048c04089bf025e182c4d84123801626bc99189a281033fa443780f70cce0202028c00b00a2045a090c6e9188e191c160411789ba1542028c11700a203dc0198f6f067e137c090845f1fd22612090d07b085e18bc1388c2e822f014408b818321aa4b640eb411780160f0401984dd1372137c56c8269185e078420e89b080a30144079c00b131100ce2bb827300650146028808189be307c7e6833880a3137c3728f3d01e6020402840ef84fe25f2057c31324f102962028d44808b001430a80a5031900260908009022e02bc2d9845f1fe201142cd816324ce03640864045801219fc8de862f03d201140774121822e02bc33f81050ff2021a08bc0af0cfe179408b8105028a075a08bc5e5022e1082057c6e90bca041408b81d7015e1ba208bd06b1fe60eba089c49308bd00b60a0802d000904364f18be4812315840cb8155049e16e429e8090820f08240f1862e81df036432940e186f60dd4602822917d10336240847b1371032e2648f72818b1abc2b440c19a760de46a140b9885a117a047c16d03fa1872042c21501d5020e0828081a1c20932034c1091c1a09fc8d14063885e117a023c12d0f050086170830f1e663624091928305ba12740ae87b50eca36fc0238020809f046424182f32251012e1af845e80930bbc90c4037a5d60dfa017c48b08bd00b62cc86310d42124488b813f0d0200bc28e8768805702cc72c85451d26012c7a64017802e044a011c02b004600b4307820e805b1064016804900462c8c166402d805a12cc20c804f07de0d9c01b404f809e00de01b80630046106403482cb010101a60ff865680c7012401684b300463eb433a92f48093016c0168fcd096601247d680cb23d10126094805b21c2106401684b307e20fbc23784610c1e40d487984dd0962008c91a84eb0cae0ca48848083241206542a1852d01de06a42af402d805a10640118656805b00b402484bf0972016c74c854308323de40ca84eb16ce169c0ff822d01c6022409a81a92411012620c8f7707dd00b620c802300561a1c285402b8832194c011c41900561914016820d004605dc45f40238092008c26e9208809300ac034859b00c6008c26e84190c8a083429e923500b6454c29382f1035e1ff481a804880d3018c011802b0c8a106425983ed08da43cc01684ff0826083429e92350b4e1b1416880850bae40d4066910900d1018e20c8023096643cc0158645082614f403185a7011e00ac20c8645041a00b406684b307da11b427f808522320552042c02b0c8a10646dd820c80c700ac20c8645041a00b40669235206a0b2c0878dbb0093055488480690351008e20c802b0c8a00b410680d10056191420c850508c20fb425f8f8d091e) (ReplayFast.packedGroup 6 0x60c2bb833d10960da200bc019002203d400b8167002e0dfc00580112666006c1838989025618bc13582f50066054c8dd8112802f0dfc00b80f700160044999801b060e262409580f50aa20074317826b05ea00cc0a981131fd203341638318803b006400b810b02124ccc00d8307002203d435d87bd035207140108026802f002c008933300360c1c00c898901ea154400b8a7502960dfc08981831b120da43db87c11b4a1de4842862f0352041c01381c3002b02ac18c400380160044999801b060e00644c480f50d7610ec00187bd035207140838027014e028400e8109002e149a001c62f04d64ccc2a8801b060e04ac00886bb00060dfc24a8f270d4a005c0c180f71b120da43e987bb0626199c3ef821b0ade00540ac83290bd1005637084cd001615dc01a85b122aa18f420783f7034e17e400a40038c5e09ac999801b060e154417a815f00660cf400182a506d100f6005826b067a03249248ef880330cbc00580190c5e262413582eb2666006c183812b0aa200440198f270296054c1bf80f7022615ec02e4033a66615440c18d8906d248443e04019865e4ccc005801b060e00442a886bb0032262401e8319007e060c1b481e1081e011c6c480e30f6a1f04058877908a60cf4356830108763cdc01980510aed011e1fb902b0f6e369402680a2807f04ac793815306fe460c089403da666006c1838551002200f420884290176103c2bb803f006a0dfc1b481831e4d00f6180843b01d6053c07e40198016262400880f501564ccc2a8800b065e00f40d58047034e15dc0d6801b060e40ac6ee87b90f821ebc3bc80530ade07ec024837f0d4a005c00c90ca80a709bc00880f501424ccc00d83070d76081c04081c5019e036c00e812d1e4e0da4028d24106fd011e00880f501560c640d681ab2666002c2a880471312377408880630119011e999855101ea02ac18c800b0b36026c1bf9183131100f600880f5065e4ccc00d83070aa21aec1008107038a071c2b780270156029c0508c390632007403286670a7e00f42cd809b06fe2d7417785de807b004407a8107004e02ac999800b00360c1c2a88577034e09bc01e8cd5053a34a201ec12b01b63c9c2388b71070d009e2b7801101ea4ccc2a88817049e037c07185c70c96060c1fb857706d209bc01a8179081e11fc05140218142007200bc49514e9004603c8011065e005c06e8296802f005c0108189054d008600b8011065e01e43178551052e01ec038807901ae051c010919f245d00860cf82a3049e102c2f38576802f005c96d8550802f0c64008832f00f218bc03d840505d60084013807100f2051c0db82a305f20fac00b4027852e0cba010c011065e01e406b82968023019c03886bb004206240088127008e034c97b4011804206242478079004e3834008402786d201ec03c862f00420624013848f0016017c07b8989007a4a842bb90391b3a0c6201ec03d06fd00461b4862f060e0b7c028800d02ea0cf4008843a80a30dfc1b4803d80063c8421d40278af615e41bf92a10aed008600580790c5e01ec033807100be1aec2a8801b060e008400e80ef02120acc0ce8027260201a44c4837f0382362417a857b0f721d440fa40278d7601c40338021003a042400d8307001603bc1598079056e15344088f63087e04ac2a88b75051e18bc03d813701ba035c0a480c504d618bc01e8577004e101418c85e703e5009e6178c711a46009c3ac403d8c4e102c2bc85a51a8500862a8807900f601c401080dd01ae00f402881eb0aed014601e855101ea0f340288d45080a0c6406c83d480a3179c0528318807b002c637402180f218bc135807b00f218bc2a8801b060e008400589891b121ee43c6812b00f611fc5ba80790c5e019c038805f19362dbc07a82f501420dfc07284950d4a39241fb847301ee3d4c1ac8667070215bc0b9402181a602f4207826b2615006e2a8801b087601b401082ff003610ec2a8800b1312132401e837f06de0b8c34a866b06d2420455f921b0306049c07b87f701f2396c0c880f10946103a01ec02105fe006c904843b0aa2002c4c484c908ee03d435d82bf02b212543508577007a0da418786631b1218bc3da87b70f7601e40d487bd04121d846d287df02360704043810322ba064413b80f7058a063c836403d8d7605642bb86a1092a15440c181271b36054c980862f00e201ec0298059081d008600d8b650876002c4c486bb00ae15440658f41004201b41bf802d06d1006e2a8800b131211dc00d82ff0196362400487b906fe1ebc92f80e0803715440058989099211dc15f8121001626242a8801b057e060c09380f900a2199c4378319007a03a2028c01b0306049c07c800b131202a42a88d890f821de407a82bf00a20c64088832f0fce03843178ef30aed03e6089807b029903a607d80e880371544005898901ea03dc07c82ff022e02ac00d405181d601441cc80e880371f4c00d8667067e040207cc47701f1045e00589890aa2132423b82bf022e04861b4836f20660dfc935833c822f002c4c4831901ee15447f4807b022604f2036c33d22b62034005830100d903a61928f2e81530afc05440418d021c4c156870700822e22065c57705c2032c21d927f2455032e2bb80e91fbe0cf401e8318813f06a40e18093010e1b1a04ac4cb012901661368058805b))) (q (q (ReplayFast.packedGroup 6 0xda41bf875102660c840168a250aee070413a81f6802700342a884c901e5001600b8577001a006c1838551000609bc009801906d204cc002840f0806180400f92b10c821ab4190863f0ade171c010801d01260dfc17b86328043005c2bb800d0aa2001420784030c0209bc958863f0b8e000c7b487b50f3200641b4801b060e007c190813300261aec1ac80971e160f8c18c80b10302365c07a877103e500762788473018e01bc0688b78800b00641b4800b000a0324006801b01120c1a002c04b00320da400980170aee09bc006855100060074002809306fe03cc17b8c0c800b003400d8307026613c40018473000a1a9401b833c803b12e406183ee8033004c00b857704de003400d8307000615442418119006a0c4c20787f30666013c02582f70c5e0dfc04980870e1e0304333877501e5004e00b8577001a15440098369006a0072009c3f7003e00342a880031ed21eec3ef80170aee09bc00d8307003202c4009401f801a15440018f690f761f7c3e087790f6a38dc00b857704de002c02b808f067a0cec2ff86f909de4bac00f83330d9a0dfc18c82ed1bc219fc197401382660fdc356832114f205fc0c085f901b6058431f80310025007e13785ff062a1be408a86d125d64ab4320863f0d3614bc2e485808033006400ec0a3081d0066006855100060fdc7b487b50f32005c2bb909501760c6200bc063001a154400e840f002e0cf419d860b0031005e00e840f001a006c18385510006007c1bf801705ee10ec36a80e10892477433383190bf2025200fc09301323f8a00bc003001a154400e840f002e02c400d8307026e0dfc2a5830506d2465c2fc80b50632179c00f86a91bed007e0068551067e3dd4079401d801a006c18385510d76000c09b801d023e1ab4022837f1e6e0da42a5843a803b012c00b800d0aa20cf419d801d063249a42fc80198032202c72d8d8901e500760588003001a154424184cb09f21ed422980c306d1005e001800d0aa2120c00b840f00960fcc1f785f90c2a0e9419e833b0632132c27c87b51c6e0066689928900fd0026004843a802f003400d83070006154409b80190316005c07a80e301560c6414c8a770679005e006801b060e04cc35d800300fa005c317830b064209ac13d833c803300342a880e701ca01f4317826b193e0fec07a8014802f01d40358704801b0064079800d067a007c010843b002e00740018023004e01f4317827505e609741b481871ead009e00f80210876008c013831909b6022c0c380d700560f4c1eb80390a8e0362015c3690876003419e801707420e9420785fd06b610041ee879d10120c5c9444027802e003419e85ff003e00841d880170c4e101c21d85cd0682008c0138d73233a4824006848d0d7635d42da802b0e264c0c0c3870f064e2efc6b4402b8682008c65a8016804f00e406a4023802e003419e80b9084e106c18c8a4d081d008671380dd22b1007e00e8003026e0044079832f021e03fc5f1401d802e000c02f80f30032004419780ff2412456405c842708360c6405b840e8033003419e837f002e4bac00140178aee003403b833c801b005c0c3800d0aee016c01184310632103c65d850d07f200ba006c017030e000c09b800d09ca0dfc0108f590876022c18c8abd005e141c3358019095e0ba41834019800604dc00684e50042005c0c3837f09a6022c18c8abd0b9a00bc28384af060e363401387f1093e1b8a00bc00d06fe005c1b480190876000c09b84e50cd6134c08c82f71c3603dc00e802b0aee000c17b9205060a1dcc3f387af003d00ae00e801706d2006421d800d06fe000c09b84e50cd60bdc27486bb00b6008c2188319081e360407a83f9005e3c1401384b5060e3e4c35683cd0e6500760018137001a13941b4811906fe005c00c843b09a619ac17b8e1b01ee46644b3801d09b60c641828d550aee008c1e6840f02de490c3348dbf0c5e1dbc84240278cd610d434a8d8d1efa209c3f7805f06da0cfc2128359017d0076006837f000604dc272801706d2006421d866b003a016c01184311e0a0c64207802f06b60fe426b8f2b2385007600680170032259c8cc837f000604dc272843b0cd6134c2bb80210a0a118c017857501060c6417b801d0bea1c0c19f86db230e1aa2010c00d06fe02e4213808306310076001800d06fe0bdc2bb861f240a106c3b985050f5e411c017401980060464006837f0d76137472c80550de21a0c33d85770e3e103c17b8364802f000c09b800d09ca0dfc35d832f013a043c33780ff0d1213740158e5900aa02141858525002e1f3c1b44017816613740c3850b08362f02001c00305fd004607980f500060bfc35d800b00221544006833d00ee15dc0648017060e4cfc21d84d30c3620144068da50ef211f407a8019022a18ba00cc1a90f7a07140b38103012209fc39440179cde0b8408e88071ce21f6c2e0862f03821ef2008d1d709e6000c17f8d890f821de407a86bb031600442bb8169005a18bc08a833c802313cc00d83070006062c17f8d890f821de43dc87510f6a38dc35280f504de004419e89e11f5609240e080170032024c0b3862f05e607da00cc6c707be041a00bc56f0aae02242074011822a186c317843b03521ef433f8139020e029c048400380224ccc2a8800b00360c1c00c89890006005c79380092266) (ReplayFast.packedGroup 4 0x3247a4833c801f00342a88005000e15dc40787b91cd2102c00184830286003c02f80ff00220cba004c00d0aa200140038577101e1ee43c687af0816000c24182f71d1615d479c845520ba0df422280f2800f00241bf800d0aa2001c19780031f3a03ca004c00724160022003c013000a003400d83070006154424186bb000e0dfc076859b0876133490e80f30f6e369407a81a903aa040c10181c304fe0a040e283190e9e1dc41274007801a004c001855109060bdc00a843b099a48743dc87af1cd20064333800700be2a4c07b83050fcd001e001800d0aa2120c00a843b243a1ed471b81370a960da4009801b060e03d400386970679006617b8f9b0d7237e42b7805f01ea059a00bc483243a1ee473487af05ee2afc3358f7508b24cc435c401580060bdc006801b060e004c0028551090604dc00081a9020a005427c87b70f7236943d780f30206070c13f8319007611240868e5306790056009800103520414006855109960052009c00d0aa218bc0098017007a0dfa00bc003001a1544002862f003215dc00b8013067a120c076843b243a1f043bc811480330184407840b0af21ee43c68e6925720b3a00bc0030c5e0bcc0028061001a1544197802901e5004e00182f3000a0184006801b060e154424186bb002613e42ed87350f72)) (q (ReplayFast.packedGroup 3 0x6c183920b01e60024333844b01ee21bc18c86810cf21ed471b8dbf00261aec30d833d00e6003c1b48035062639d4057840f02ae02c438f84111ec61502007c13306423eac01280408017000421d801124150026001800d000a154400385770816203c3dc878d1cd2000421d920b001203cc00984cd0f6e36947928383089603dc07a87e68013000421d920b00be0042000c00b0026003400d830700120dfc35280010aa200140038577101e1edc6d28003026e03cc00782ed065e06a433f809f027208e418c8043015a0402005c00906fe00342a88005000e15dc40787b51c6e006c183800b0006116408c836913c2) (ReplayFast.packedGroup 1 0xc0068551000a000421d800706fe005c0794007801600342a88001087613340018005000e15dc40787b71b4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25610 : (runProg 6 (evenMask 217) (s25610,get4 s25610 0) p25610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h32 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u94 := (R u30 Z1519 30)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25610 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5263 u29 29) u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2055,Z6856,Z2055,Z2055⟩,(R u23 Z2797 23)⟩,⟨⟨Z191,(R (R Z4533 u29 29) u93 93),Z191,Z191⟩,⟨Z1284,(R Z5592 u106 106),Z1284,Z1284⟩,⟨(R u43 Z2248 43),(R (R Z7291 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2987⟩,⟨⟨Z477,Z4982,Z477,Z477⟩,⟨(R u32 (R u30 Z1532 30) 32),(R (R Z5746 u29 29) u93 93),(R u32 (R u30 Z1532 30) 32),(R u32 (R u30 Z1532 30) 32)⟩,⟨Z2476,(R (R Z7545 u64 64) u128 128),Z2476,Z2476⟩,Z3255⟩,⟨⟨Z776,(R Z5136 u78 78),Z776,Z776⟩,⟨Z1862,(R Z6310 u92 92),Z1862,Z1862⟩,⟨Z2652,(R (R Z7842 u64 64) u128 128),Z2652,Z2652⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1099,(R (R Z5352 u29 29) u93 93),Z1099,Z1099⟩,⟨Z2087,(R Z6959 u88 88),Z2087,Z2087⟩,(R Z2837 u87 87)⟩,⟨⟨(R u72 Z276 72),(R (R Z4549 u29 29) u93 93),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u30 Z1320 30),Z5637,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u43 Z530 43),(R (R Z5009 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1617,Z5958,Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3357⟩,⟨⟨Z904,(R Z5164 u78 78),Z904,Z904⟩,⟨Z1890,(R Z6470 u88 88),Z1890,Z1890⟩,Z2675,Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4201,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,Z5415,Z1131,Z1131⟩,⟨Z2170,(R (R Z7015 u64 64) u128 128),Z2170,Z2170⟩,(R Z2865 u64 64)⟩,⟨⟨(R u72 Z333 72),Z4720,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1362,(R Z5697 u106 106),Z1362,Z1362⟩,⟨(R u109 Z2326 109),(R Z7399 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z589,(R Z5065 u78 78),Z589,Z589⟩,⟨Z1742,Z6082,Z1742,Z1742⟩,⟨(R u113 Z2551 113),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨Z936,(R Z5185 u78 78),Z936,Z936⟩,⟨Z1965,Z6638,Z1965,Z1965⟩,(R u113 Z2725 113),Z3764⟩⟩,⟨⟨⟨Z161,(R (R Z4428 u29 29) u93 93),Z161,Z161⟩,⟨(R u23 Z1161 23),(R (R Z5459 u29 29) u93 93),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2228 107),(R Z7177 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z401 72),Z4924,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u32 Z1419 32),(R (R Z5730 u29 29) u93 93),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z7451 u92 92),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,(R u30 Z3176 30)⟩,⟨⟨(R u109 Z659 109),(R Z5090 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1818 107),(R Z6194 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7755 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩,⟨⟨Z998,(R Z5216 u106 106),Z998,Z998⟩,⟨Z2020,Z6727,Z2020,Z2020⟩,Z2773,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5267 u29 29) u93 93),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2063,(R Z6905 u88 88),Z2063,Z2063⟩,(R u23 Z2805 23)⟩,⟨⟨(R u65 Z225 65),(R (R Z4537 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1304,(R (R Z5600 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u43 Z2252 43),(R (R Z7295 u16 16) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z2995 u106 106)⟩,⟨⟨Z488,Z4987,Z488,Z488⟩,⟨(R u30 (R Z1544 u29 29) 30),(R (R Z5750 u29 29) u93 93),(R u30 (R Z1544 u29 29) 30),(R u30 (R Z1544 u29 29) 30)⟩,⟨(R Z2484 u128 128),(R Z7573 u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u72 Z821 72),(R (R (R (R Z5142 u29 29) u78 78) u93 93) u106 106),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1875,(R (R Z6346 u64 64) u128 128),Z1875,Z1875⟩,Z2662,Z3652⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1104 30),(R (R Z5364 u29 29) u93 93),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u72 Z2091 72),(R (R Z6972 u88 88) u92 92),(R u72 Z2091 72),(R u72 Z2091 72)⟩,Z2841⟩,⟨⟨(R u72 Z286 72),Z4614,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u30 Z1326 30),(R (R Z5655 u29 29) u93 93),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2310 45),(R (R Z7356 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z547 107),(R Z5023 u106 106),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z6002,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2517 113),(R (R Z7646 u88 88) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3378⟩,⟨⟨Z920,(R Z5168 u78 78),Z920,Z920⟩,⟨(R u109 Z1925 109),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2679,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4212 u29 29) u93 93),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),(R (R Z5443 u29 29) u93 93),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2177,Z7027,Z2177,Z2177⟩,Z2872⟩,⟨⟨(R Z352 u87 87),(R Z4904 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1383,(R (R Z5718 u29 29) u93 93),Z1383,Z1383⟩,⟨(R u45 Z2330 45),(R Z7411 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z609,(R Z5070 u78 78),Z609,Z609⟩,⟨Z1754,(R (R Z6098 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3467⟩,⟨⟨(R Z983 u87 87),(R Z5190 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1982,Z6662,Z1982,Z1982⟩,Z2737,Z3774⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4465,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u32 (R u23 Z1203 23) 32),(R (R Z5463 u29 29) u93 93),(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,⟨(R u107 Z2233 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2949⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4935,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1423,(R (R Z5734 u29 29) u93 93),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7482 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z5095 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1833,Z6222,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z7797,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3581⟩,⟨⟨Z1003,(R (R Z5236 u29 29) u93 93),Z1003,Z1003⟩,⟨Z2038,Z6811,Z2038,Z2038⟩,Z2777,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4077 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5292 u106 106),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u72 Z2079 72),(R Z6919 u16 16),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2818⟩,⟨⟨(R u65 Z232 65),(R (R Z4541 u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1308 30),(R (R Z5604 u29 29) u93 93),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u107 Z2276 107),(R Z7305 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2999⟩,⟨⟨(R Z509 u106 106),Z4999,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u32 Z1579 32),(R Z5826 u106 106),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u49 Z2505 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1880,Z6386,Z1880,Z1880⟩,Z2667,Z3660⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4153 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1110 30),(R (R Z5368 u29 29) u93 93),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u72 Z2095 72),(R Z6977 u88 88),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2850⟩,⟨⟨Z300,Z4666,Z300,Z300⟩,⟨Z1353,(R (R Z5659 u29 29) u93 93),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3052⟩,⟨⟨(R u107 Z556 107),(R Z5043 u106 106),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 (R u30 Z1636 30) 32),(R (R Z6026 u64 64) u128 128),(R u32 (R u30 Z1636 30) 32),(R u32 (R u30 Z1636 30) 32)⟩,⟨(R u49 Z2524 49),(R Z7660 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩,⟨⟨Z924,(R (R Z5172 u78 78) u106 106),Z924,Z924⟩,⟨Z1943,(R Z6542 u92 92),Z1943,Z1943⟩,(R u49 Z2692 49),Z3737⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4272 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1149 23),(R Z5448 u106 106),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2214 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u72 Z384 72),(R Z4912 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1409 u92 92),(R (R Z5722 u29 29) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2334 45),(R (R Z7424 u88 88) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z615 u92 92),(R Z5080 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1779 u106 106),(R Z6130 u92 92),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2574,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2574,Z2574⟩,Z3510⟩,⟨⟨(R Z988 u87 87),(R Z5202 u106 106),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1990,Z6682,Z1990,Z1990⟩,Z2757,Z3810⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z4517 u29 29) u93 93),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u32 Z1212 32),Z5489,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u107 Z2240 107),(R Z7232 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2965⟩,⟨⟨(R u65 Z437 65),Z4948,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1429,(R (R (R Z5738 u29 29) u93 93) u106 106),Z1429,Z1429⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7502 u88 88) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R Z749 u16 16),(R Z5100 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1844,(R (R Z6248 u16 16) u88 88),Z1844,Z1844⟩,⟨Z2639,(R (R Z7811 u64 64) u128 128),Z2639,Z2639⟩,Z3615⟩,⟨⟨Z1008,(R (R Z5247 u29 29) u93 93),Z1008,Z1008⟩,⟨Z2046,(R Z6821 u88 88),Z2046,Z2046⟩,Z2781,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4105,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R (R Z5316 u29 29) u93 93),Z1095,Z1095⟩,⟨Z2083,Z6933,Z2083,Z2083⟩,Z2830⟩,⟨⟨Z244,(R (R Z4545 u29 29) u93 93),Z244,Z244⟩,⟨(R u30 Z1314 30),Z5620,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 Z2299 45),(R (R Z7320 u16 16) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u43 Z519 43),(R (R Z5005 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u23 Z1589 23),Z5869,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2509 113),Z7618,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5159 u78 78) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1886,(R (R Z6454 u88 88) u92 92),Z1886,Z1886⟩,Z2671,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4176 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5372 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6994 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2859⟩,⟨⟨(R u23 Z320 23),(R Z4688 u106 106),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1357 u92 92),Z5678,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),(R Z7385 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z579,(R Z5058 u78 78),Z579,Z579⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3439⟩,⟨⟨Z931,(R (R Z5178 u78 78) u106 106),Z931,Z931⟩,⟨Z1956,(R Z6558 u92 92),Z1956,Z1956⟩,(R u113 Z2714 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4328 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1153 23),(R (R Z5455 u29 29) u93 93),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2224 43),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u72 Z392 72),(R Z4918 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u32 Z1414 32),(R (R (R Z5726 u29 29) u93 93) u106 106),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u45 Z2338 45),(R Z7430 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z622 45),(R Z5085 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1784,(R Z6170 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2591 49),(R Z7748 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3553⟩,⟨⟨Z993,(R (R Z5211 u29 29) u93 93),Z993,Z993⟩,⟨Z1994,(R (R Z6698 u64 64) u128 128),Z1994,Z1994⟩,Z2768,Z3817⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (R Z4529 u29 29) u93 93) u106 106),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1275 u29 29),(R Z5498 u106 106),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2244 43),(R Z7255 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2976⟩,⟨⟨Z463,(R Z4960 u106 106),Z463,Z463⟩,⟨Z1433,(R (R (R Z5742 u29 29) u93 93) u106 106),Z1433,Z1433⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7511 u64 64) u88 88) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨Z772,(R (R Z5121 u78 78) u106 106),Z772,Z772⟩,⟨Z1853,(R Z6270 u16 16),Z1853,Z1853⟩,⟨Z2647,(R (R Z7826 u64 64) u128 128),Z2647,Z2647⟩,Z3619⟩,⟨⟨Z1018,(R (R Z5259 u29 29) u93 93),Z1018,Z1018⟩,⟨Z2050,(R Z6825 u88 88),Z2050,Z2050⟩,Z2787,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5264 u29 29) u93 93),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2057,Z6858,Z2057,Z2057⟩,Z2801⟩,⟨⟨(R u1 Z195 1),(R (R Z4534 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1290,Z5593,Z1290,Z1290⟩,⟨(R u43 Z2249 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2990⟩,⟨⟨Z478,Z4983,Z478,Z478⟩,⟨(R u32 (R u30 Z1533 30) 32),(R (R Z5747 u29 29) u93 93),(R u32 (R u30 Z1533 30) 32),(R u32 (R u30 Z1533 30) 32)⟩,⟨Z2479,(R (R Z7551 u64 64) u128 128),Z2479,Z2479⟩,(R Z3258 u128 128)⟩,⟨⟨(R u72 Z808 72),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1863,Z6330,Z1863,Z1863⟩,⟨Z2659,(R (R Z7850 u64 64) u128 128),Z2659,Z2659⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1100 30),Z5358,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u72 Z2088 72),Z6963,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u72 Z277 72),(R (R Z4550 u29 29) u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1321,Z5645,Z1321,Z1321⟩,⟨(R u45 Z2307 45),(R (R Z7343 u16 16) u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u43 Z531 43),(R (R Z5010 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z5962,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2514 113),(R Z7637 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3359⟩,⟨⟨Z905,(R Z5165 u78 78),Z905,Z905⟩,⟨(R u45 Z1892 45),(R Z6478 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2676,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4209 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R (R Z5432 u29 29) u93 93),Z1140,Z1140⟩,⟨Z2173,Z7018,Z2173,Z2173⟩,(R Z2866 u64 64)⟩,⟨⟨(R u72 Z335 72),Z4721,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1364,Z5700,Z1364,Z1364⟩,⟨(R u109 Z2327 109),(R Z7401 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z590 u16 16),(R Z5066 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1745,Z6086,Z1745,Z1745⟩,⟨(R u113 Z2552 113),(R Z7673 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩,⟨⟨(R u23 Z941 23),(R Z5186 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1967,Z6642,Z1967,Z1967⟩,(R u113 Z2726 113),Z3765⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4449,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1167 23),(R (R Z5460 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2229 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4926 u29 29) u93 93),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u32 Z1420 32),(R (R Z5731 u29 29) u93 93),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z5091 u29 29) u78 78) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u107 Z1819 107),Z6206,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨Z1000,Z5218,Z1000,Z1000⟩,⟨Z2021,(R (R Z6763 u64 64) u128 128),Z2021,Z2021⟩,Z2774,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R Z5279 u106 106),Z1042,Z1042⟩,⟨Z2066,Z6913,Z2066,Z2066⟩,(R u23 Z2807 23)⟩,⟨⟨(R u65 Z226 65),(R (R Z4538 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1305 u93 93),(R (R Z5601 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2273 107),(R Z7296 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z2996 u106 106)⟩,⟨⟨Z499,Z4990,Z499,Z499⟩,⟨Z1572,(R (R Z5751 u29 29) u93 93),Z1572,Z1572⟩,⟨(R Z2485 u128 128),(R Z7574 u88 88),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3263⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R (R Z5143 u29 29) u78 78) u93 93),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1876,(R Z6354 u88 88),Z1876,Z1876⟩,Z2663,Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1106 30),(R (R Z5365 u29 29) u93 93),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2092,(R Z6974 u88 88),Z2092,Z2092⟩,Z2843⟩,⟨⟨(R u72 Z289 72),Z4616,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1341,(R (R Z5656 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u45 Z2311 45),(R (R Z7357 u16 16) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z548 107),Z5029,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1623 u87 87) u96 96),Z6010,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2518 113),(R (R Z7647 u88 88) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3412⟩,⟨⟨Z921,(R Z5169 u78 78),Z921,Z921⟩,⟨(R u109 Z1930 109),(R Z6494 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2680,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4245,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5445,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2178,(R (R Z7030 u64 64) u128 128),Z2178,Z2178⟩,Z2878⟩,⟨⟨(R u72 Z380 72),(R Z4905 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1384,(R (R (R Z5719 u29 29) u93 93) u106 106),Z1384,Z1384⟩,⟨(R u45 Z2331 45),Z7417,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z612 u92 92),(R Z5071 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1755,Z6102,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7683 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3491⟩,⟨⟨(R Z984 u87 87),(R Z5191 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1985,(R (R Z6670 u64 64) u128 128),Z1985,Z1985⟩,Z2746,Z3794⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4467,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u32 (R u23 Z1206 23) 32),(R Z5475 u106 106),(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,⟨(R u107 Z2234 107),(R Z7190 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2958⟩,⟨⟨(R u1 Z414 1),Z4940,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1424 32),(R (R Z5735 u29 29) u93 93),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7485 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z724,(R (R Z5096 u78 78) u106 106),Z724,Z724⟩,⟨Z1837,Z6226,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7798,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3598⟩,⟨⟨Z1004,(R Z5241 u106 106),Z1004,Z1004⟩,⟨Z2041,Z6812,Z2041,Z2041⟩,Z2778,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4079 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1091 u87 87),(R Z5299 u106 106),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2080,(R (R Z6920 u16 16) u88 88),Z2080,Z2080⟩,Z2819⟩,⟨⟨(R u65 Z233 65),(R (R Z4542 u29 29) u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,(R (R Z5605 u29 29) u93 93),Z1310,Z1310⟩,⟨(R u107 Z2277 107),(R (R Z7310 u16 16) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z5000,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u32 (R u23 Z1580 23) 32),(R Z5839 u106 106),(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨(R u113 Z2506 113),Z7612,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1882,(R (R Z6398 u64 64) u128 128),Z1882,Z1882⟩,Z2668,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4166 u78 78) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R (R Z5369 u29 29) u93 93),Z1111,Z1111⟩,⟨Z2102,(R Z6978 u88 88),Z2102,Z2102⟩,Z2852⟩,⟨⟨(R u23 Z314 23),(R Z4676 u106 106),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5660 u29 29) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2315 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3054⟩,⟨⟨(R u107 Z557 107),(R Z5044 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u32 (R Z1650 u16 16) 32) u64 64),Z6030,(R (R u32 (R Z1650 u16 16) 32) u64 64),(R (R u32 (R Z1650 u16 16) 32) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7661 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3433⟩,⟨⟨Z926,(R Z5174 u78 78),Z926,Z926⟩,⟨Z1949,(R Z6546 u92 92),Z1949,Z1949⟩,(R u49 Z2693 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4300,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1150 23),Z5451,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u43 Z2221 43),(R (R Z7052 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u72 Z386 72),(R Z4913 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1410 u92 92),(R (R Z5723 u29 29) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2335 45),(R Z7426 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z616 u92 92),(R Z5081 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1780,Z6150,Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3517⟩,⟨⟨Z989,Z5203,Z989,Z989⟩,⟨Z1991,(R (R Z6686 u64 64) u128 128),Z1991,Z1991⟩,Z2759,Z3811⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4520 u29 29) u93 93),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u32 Z1216 32),Z5490,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u107 Z2241 107),(R Z7234 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2968⟩,⟨⟨(R u65 Z440 65),Z4949,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1430 32),(R (R (R Z5739 u29 29) u93 93) u106 106),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2435,(R Z7504 u88 88),Z2435,Z2435⟩,Z3211⟩,⟨⟨Z752,(R Z5101 u78 78),Z752,Z752⟩,⟨Z1847,(R (R Z6254 u16 16) u92 92),Z1847,Z1847⟩,⟨Z2642,Z7819,Z2642,Z2642⟩,Z3616⟩,⟨⟨Z1011,Z5249,Z1011,Z1011⟩,⟨Z2047,(R Z6822 u88 88),Z2047,Z2047⟩,Z2782,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4107,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,(R (R Z5341 u29 29) u93 93),Z1096,Z1096⟩,⟨(R u72 Z2084 72),(R Z6934 u88 88),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2834⟩,⟨⟨Z247,(R (R Z4546 u29 29) u93 93),Z247,Z247⟩,⟨Z1317,Z5627,Z1317,Z1317⟩,⟨(R u45 Z2300 45),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u43 Z521 43),(R (R (R Z5006 u29 29) u93 93) u106 106),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u23 Z1590 23),(R Z5907 u88 88),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2510 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1887,(R Z6462 u88 88),Z1887,Z1887⟩,Z2672,Z3683⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4182 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1115 30),(R Z5404 u106 106),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6995 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u72 Z328 72),Z4696,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1358 u94 94),Z5685,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2323 109),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z586 u16 16),(R Z5060 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6062 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7667 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3451⟩,⟨⟨Z932,(R (R Z5179 u78 78) u106 106),Z932,Z932⟩,⟨Z1959,(R Z6562 u92 92),Z1959,Z1959⟩,(R u113 Z2718 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4425 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1154 23),(R (R Z5456 u29 29) u93 93),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2225 43),Z7120,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u49 Z2911 49)⟩,⟨⟨(R u72 Z394 72),(R Z4919 u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1416,(R (R Z5727 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u109 Z2357 109),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z631 45),(R Z5086 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u43 Z1789 43),Z6174,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R Z7750 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3557⟩,⟨⟨Z994,Z5213,Z994,Z994⟩,⟨Z1995,(R (R Z6706 u64 64) u128 128),Z1995,Z1995⟩,Z2769,Z3823⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R Z4530 u29 29) u93 93) u106 106),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1276 u29 29),Z5500,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2245 43),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2979⟩,⟨⟨Z471,Z4962,Z471,Z471⟩,⟨Z1437,(R (R Z5743 u29 29) u93 93),Z1437,Z1437⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7523 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨Z773,(R Z5126 u78 78),Z773,Z773⟩,⟨Z1856,(R Z6286 u16 16),Z1856,Z1856⟩,⟨Z2648,(R (R Z7829 u64 64) u128 128),Z2648,Z2648⟩,Z3620⟩,⟨⟨Z1019,(R (R Z5260 u29 29) u93 93),Z1019,Z1019⟩,⟨Z2051,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2051,Z2051⟩,Z2792,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1038 u88 88),(R (R Z5265 u29 29) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2060,Z6865,Z2060,Z2060⟩,(R u23 Z2802 23)⟩,⟨⟨(R u1 Z206 1),(R (R Z4535 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1296,Z5597,Z1296,Z1296⟩,⟨(R u43 Z2250 43),(R Z7293 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z2993 u106 106)⟩,⟨⟨Z480,Z4984,Z480,Z480⟩,⟨(R u32 (R u30 Z1534 30) 32),(R (R Z5748 u29 29) u93 93),(R u32 (R u30 Z1534 30) 32),(R u32 (R u30 Z1534 30) 32)⟩,⟨(R Z2482 u128 128),(R Z7570 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3260 u128 128)⟩,⟨⟨Z810,(R (R (R Z5140 u29 29) u78 78) u93 93),Z810,Z810⟩,⟨Z1867,Z6334,Z1867,Z1867⟩,Z2660,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4122 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z5360,Z1101,Z1101⟩,⟨Z2089,Z6967,Z2089,Z2089⟩,(R Z2839 u87 87)⟩,⟨⟨Z283,(R (R Z4551 u29 29) u93 93),Z283,Z283⟩,⟨(R u30 Z1324 30),Z5646,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2308 45),(R Z7351 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z542 107),(R (R Z5011 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z5982 u88 88),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2515 113),(R (R Z7644 u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3372⟩,⟨⟨Z906,(R (R Z5166 u78 78) u106 106),Z906,Z906⟩,⟨(R u109 Z1918 109),(R Z6482 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2677,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4210 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5439,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2175,(R (R Z7021 u64 64) u128 128),Z2175,Z2175⟩,Z2867⟩,⟨⟨Z341,Z4723,Z341,Z341⟩,⟨Z1381,Z5703,Z1381,Z1381⟩,⟨(R u109 Z2328 109),Z7406,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z591 u16 16),(R (R Z5067 u78 78) u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1746,Z6090,Z1746,Z1746⟩,⟨(R u113 Z2553 113),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩,⟨⟨Z970,(R Z5188 u78 78),Z970,Z970⟩,⟨Z1976,(R (R Z6650 u64 64) u128 128),Z1976,Z1976⟩,Z2731,Z3767⟩⟩,⟨⟨⟨Z165,Z4451,Z165,Z165⟩,⟨(R u23 Z1168 23),(R (R Z5461 u29 29) u93 93),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2230 107),(R Z7185 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2942⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4931 u106 106),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1421,(R (R (R Z5732 u29 29) u93 93) u106 106),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7467 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3201⟩,⟨⟨(R u30 Z677 30),(R Z5093 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u107 Z1827 107),Z6214,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7759 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩,⟨⟨Z1001,Z5219,Z1001,Z1001⟩,⟨Z2022,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2022,Z2022⟩,Z2775,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1067 u29 29),Z5281,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2076,(R (R Z6916 u64 64) u128 128),Z2076,Z2076⟩,Z2815⟩,⟨⟨(R u65 Z227 65),(R (R Z4539 u29 29) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1306 u93 93),(R (R (R Z5602 u29 29) u93 93) u106 106),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2274 107),(R (R Z7297 u16 16) u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z2997 u106 106)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z4991 u29 29) u93 93),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u32 (R u23 Z1577 23) 32),(R (R Z5752 u29 29) u93 93),(R u32 (R u23 Z1577 23) 32),(R u32 (R u23 Z1577 23) 32)⟩,⟨(R Z2486 u128 128),(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1878,(R Z6362 u92 92),Z1878,Z1878⟩,Z2664,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R (R Z5366 u29 29) u93 93),Z1107,Z1107⟩,⟨(R u72 Z2093 72),(R Z6975 u88 88),(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2844⟩,⟨⟨Z292,Z4642,Z292,Z292⟩,⟨Z1342,(R (R (R Z5657 u29 29) u93 93) u106 106),Z1342,Z1342⟩,⟨(R u45 Z2312 45),(R (R Z7359 u16 16) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z551 107),Z5031,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u32 (R u30 Z1626 30) 32),Z6014,(R u32 (R u30 Z1626 30) 32),(R u32 (R u30 Z1626 30) 32)⟩,⟨(R u113 Z2521 113),(R (R Z7648 u88 88) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3417⟩,⟨⟨Z922,(R Z5170 u78 78),Z922,Z922⟩,⟨(R u109 Z1931 109),Z6518,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2682 49),Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4247,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1146 u94 94),Z5446,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 Z2212 43),Z7032,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u72 Z381 72),(R Z4906 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1385,(R (R Z5720 u29 29) u93 93),Z1385,Z1385⟩,⟨(R u45 Z2332 45),Z7419,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3105⟩,⟨⟨Z613,(R (R (R Z5077 u29 29) u78 78) u93 93),Z613,Z613⟩,⟨Z1770,Z6110,Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩,⟨⟨(R Z985 u87 87),(R Z5192 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1988,Z6674,Z1988,Z1988⟩,Z2748,Z3799⟩⟩,⟨⟨⟨Z176,(R (R Z4472 u29 29) u93 93),Z176,Z176⟩,⟨(R u23 Z1208 23),Z5476,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2238 107),(R Z7192 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2960⟩,⟨⟨(R u1 Z420 1),(R (R Z4941 u29 29) u93 93),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1425 32),(R (R Z5736 u29 29) u93 93),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7488 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z747 u16 16),(R Z5098 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1841,(R (R Z6230 u64 64) u128 128),Z1841,Z1841⟩,⟨Z2626,(R (R Z7802 u64 64) u128 128),Z2626,Z2626⟩,Z3613⟩,⟨⟨Z1006,Z5242,Z1006,Z1006⟩,⟨Z2043,Z6813,Z2043,Z2043⟩,Z2779,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4080 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1093 u93 93),(R Z5302 u106 106),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2081,(R Z6926 u16 16),Z2081,Z2081⟩,Z2821⟩,⟨⟨(R u65 Z237 65),(R (R Z4543 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1312 30),(R (R Z5606 u29 29) u93 93),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2278 107),(R Z7315 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z5003 u29 29) u93 93),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u32 (R u23 Z1581 23) 32),(R Z5853 u106 106),(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,⟨(R u113 Z2507 113),Z7613,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5157 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1884,(R (R Z6446 u64 64) u128 128),Z1884,Z1884⟩,Z2669,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4168 u78 78) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1112 30),(R (R Z5370 u29 29) u93 93),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6980 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2853⟩,⟨⟨Z315,(R Z4680 u106 106),Z315,Z315⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5661 u29 29) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2316 109),(R Z7377 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3067⟩,⟨⟨(R u107 Z558 107),(R Z5046 u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6034,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7662 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3434⟩,⟨⟨Z927,(R Z5176 u78 78),Z927,Z927⟩,⟨Z1950,(R Z6550 u92 92),Z1950,Z1950⟩,(R u113 Z2708 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4308,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1151 23),Z5452,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2222 43),Z7087,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u72 Z388 72),(R Z4914 u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1411 u92 92),(R (R Z5724 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2336 45),(R Z7428 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z617 u92 92),(R (R Z5082 u78 78) u106 106),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1781 u106 106),Z6158,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2578 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3521⟩,⟨⟨Z990,Z5209,Z990,Z990⟩,⟨Z1992,Z6690,Z1992,Z1992⟩,Z2762,Z3813⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4524 u29 29) u93 93),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u32 Z1219 32),(R Z5494 u106 106),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2242,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2242,Z2242⟩,Z2971⟩,⟨⟨Z455,Z4954,Z455,Z455⟩,⟨(R u32 Z1431 32),(R (R (R Z5740 u29 29) u93 93) u106 106),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2456 u64 64),(R Z7507 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨Z756,(R (R (R Z5116 u29 29) u78 78) u93 93),Z756,Z756⟩,⟨Z1849,(R (R Z6256 u16 16) u92 92),Z1849,Z1849⟩,⟨Z2645,Z7820,Z2645,Z2645⟩,Z3617⟩,⟨⟨Z1013,Z5251,Z1013,Z1013⟩,⟨Z2048,(R Z6823 u88 88),Z2048,Z2048⟩,Z2783,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4108,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1097 30),Z5347,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u72 Z2085 72),Z6942,(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R Z2835 u87 87)⟩,⟨⟨(R Z268 u8 8),(R (R Z4547 u29 29) u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u30 Z1318 30),Z5631,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u45 Z2301 45),(R (R Z7335 u16 16) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u43 Z522 43),(R (R Z5007 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1591,Z5954,Z1591,Z1591⟩,⟨(R u113 Z2511 113),Z7623,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3339⟩,⟨⟨Z883,(R Z5162 u78 78),Z883,Z883⟩,⟨Z1888,(R Z6464 u88 88),Z1888,Z1888⟩,Z2673,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4184 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z5408,Z1127,Z1127⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6997 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2862 u64 64)⟩,⟨⟨(R u72 Z330 72),Z4708,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5691,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2324 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5062 u29 29) u78 78) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6074,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7668 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3452⟩,⟨⟨Z933,(R (R Z5181 u78 78) u106 106),Z933,Z933⟩,⟨Z1962,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1962,Z1962⟩,(R u113 Z2719 113),Z3762⟩⟩,⟨⟨⟨Z139,(R (R Z4426 u29 29) u93 93),Z139,Z139⟩,⟨(R u23 Z1155 23),(R (R Z5457 u29 29) u93 93),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2226 107),(R Z7129 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z397 72),(R Z4920 u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1417,(R (R Z5728 u29 29) u93 93),Z1417,Z1417⟩,⟨(R u109 Z2358 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z633 45),(R Z5087 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1807,Z6178,Z1807,Z1807⟩,⟨(R u113 Z2603 113),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3560⟩,⟨⟨Z995,Z5214,Z995,Z995⟩,⟨Z2017,(R (R Z6710 u64 64) u128 128),Z2017,Z2017⟩,Z2770,Z3826⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z4531 u29 29) u93 93) u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1279 u29 29),Z5507,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2246 43),(R (R Z7277 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2983⟩,⟨⟨Z472,Z4963,Z472,Z472⟩,⟨(R u32 (R u30 Z1530 30) 32),(R (R Z5744 u29 29) u93 93),(R u32 (R u30 Z1530 30) 32),(R u32 (R u30 Z1530 30) 32)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7526 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3237⟩,⟨⟨Z774,(R (R (R Z5127 u29 29) u78 78) u93 93),Z774,Z774⟩,⟨Z1858,Z6294,Z1858,Z1858⟩,⟨Z2650,(R (R Z7836 u64 64) u128 128),Z2650,Z2650⟩,Z3632⟩,⟨⟨Z1025,(R (R Z5261 u29 29) u93 93),Z1025,Z1025⟩,⟨Z2052,(R Z6840 u92 92),Z2052,Z2052⟩,Z2795,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5266 u29 29) u93 93),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2061,(R (R Z6873 u64 64) u128 128),Z2061,Z2061⟩,Z2804⟩,⟨⟨(R u65 Z221 65),(R (R Z4536 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1301 u93 93),(R (R Z5599 u29 29) u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2251 43),(R Z7294 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2994⟩,⟨⟨Z484,Z4986,Z484,Z484⟩,⟨(R u32 (R u30 Z1535 30) 32),(R (R Z5749 u29 29) u93 93),(R u32 (R u30 Z1535 30) 32),(R u32 (R u30 Z1535 30) 32)⟩,⟨Z2483,(R Z7572 u88 88),Z2483,Z2483⟩,(R Z3261 u128 128)⟩,⟨⟨(R u72 Z812 72),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1869,Z6338,Z1869,Z1869⟩,Z2661,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4144 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1103 30),Z5361,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u72 Z2090 72),(R (R Z6970 u64 64) u128 128),(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z2840⟩,⟨⟨(R u72 Z285 72),(R (R Z4552 u29 29) u93 93),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u30 Z1325 30),Z5652,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2309 45),(R (R Z7354 u16 16) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z545 107),Z5021,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5990 u92 92),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2516 113),(R (R Z7645 u88 88) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3375⟩,⟨⟨Z908,(R Z5167 u78 78),Z908,Z908⟩,⟨(R u109 Z1924 109),(R Z6486 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2678,Z3712⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4211 u29 29) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5442,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2176,(R (R Z7026 u64 64) u128 128),Z2176,Z2176⟩,Z2869⟩,⟨⟨Z344,Z4732,Z344,Z344⟩,⟨Z1382,Z5705,Z1382,Z1382⟩,⟨Z2329,(R (R Z7410 u64 64) u128 128),Z2329,Z2329⟩,(R Z3102 u92 92)⟩,⟨⟨Z602,(R Z5069 u78 78),Z602,Z602⟩,⟨Z1748,Z6094,Z1748,Z1748⟩,⟨(R u113 Z2554 113),(R Z7678 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩,⟨⟨Z971,(R Z5189 u78 78),Z971,Z971⟩,⟨Z1981,Z6658,Z1981,Z1981⟩,Z2734,Z3773⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4456,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u23 Z1170 23),(R (R Z5462 u29 29) u93 93),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u107 Z2232 107),(R Z7186 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2946⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4932,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1422,(R (R Z5733 u29 29) u93 93),Z1422,Z1422⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7478 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u30 Z688 30),(R Z5094 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u107 Z1828 107),Z6218,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3579⟩,⟨⟨Z1002,Z5221,Z1002,Z1002⟩,⟨Z2032,(R (R Z6792 u64 64) u128 128),Z2032,Z2032⟩,Z2776,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5283,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2078,(R Z6917 u16 16),Z2078,Z2078⟩,Z2816⟩,⟨⟨(R u65 Z231 65),(R (R Z4540 u29 29) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,(R (R Z5603 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u107 Z2275 107),(R Z7302 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z2998 u106 106)⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4996 u106 106),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u32 Z1578 32),(R Z5803 u106 106),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2499 49),Z7608,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z6382,Z1879,Z1879⟩,Z2665,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1109 30),(R (R (R Z5367 u29 29) u93 93) u106 106),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u72 Z2094 72),(R Z6976 u88 88),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2847⟩,⟨⟨(R Z298 u78 78),Z4644,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1343,(R (R Z5658 u29 29) u93 93),Z1343,Z1343⟩,⟨(R u109 Z2313 109),(R (R Z7360 u16 16) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z554 107),(R Z5042 u106 106),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u32 (R u30 Z1627 30) 32),Z6018,(R u32 (R u30 Z1627 30) 32),(R u32 (R u30 Z1627 30) 32)⟩,⟨(R u49 Z2523 49),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3418⟩,⟨⟨Z923,(R Z5171 u78 78),Z923,Z923⟩,⟨Z1939,(R (R Z6530 u64 64) u128 128),Z1939,Z1939⟩,(R u49 Z2688 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4270 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5447,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u72 Z383 72),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1397,(R (R Z5721 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u45 Z2333 45),(R (R Z7422 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z614 u92 92),(R Z5079 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1778 u106 106),(R Z6122 u88 88),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2558 113),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩,⟨⟨Z986,(R (R Z5197 u29 29) u93 93),Z986,Z986⟩,⟨Z1989,Z6678,Z1989,Z1989⟩,Z2750,Z3800⟩⟩,⟨⟨⟨Z177,Z4508,Z177,Z177⟩,⟨(R u32 (R u23 Z1210 23) 32),Z5483,(R u32 (R u23 Z1210 23) 32),(R u32 (R u23 Z1210 23) 32)⟩,⟨(R u107 Z2239 107),Z7200,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2962⟩,⟨⟨(R u1 Z423 1),(R Z4946 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1426 32),(R (R Z5737 u29 29) u93 93),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7500 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z748 u16 16),(R Z5099 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1843,(R (R Z6246 u16 16) u88 88),Z1843,Z1843⟩,⟨Z2628,Z7803,Z2628,Z2628⟩,Z3614⟩,⟨⟨Z1007,Z5246,Z1007,Z1007⟩,⟨Z2044,(R (R Z6817 u64 64) u128 128),Z2044,Z2044⟩,Z2780,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5308,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u72 Z2082 72),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2827⟩,⟨⟨(R u65 Z239 65),(R (R Z4544 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1313 30),(R (R Z5607 u29 29) u93 93),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u45 Z2298 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z512,(R (R Z5004 u29 29) u93 93),Z512,Z512⟩,⟨(R u32 Z1582 32),(R Z5859 u106 106),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2508 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5158 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1885,(R Z6450 u88 88),Z1885,Z1885⟩,Z2670,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4172 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1113 30),(R (R Z5371 u29 29) u93 93),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2856⟩,⟨⟨(R u23 Z317 23),(R Z4686 u106 106),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5662 u29 29) u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2317 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z565,(R Z5057 u78 78),Z565,Z565⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6046,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7663 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3437⟩,⟨⟨Z930,(R Z5177 u78 78),Z930,Z930⟩,⟨Z1955,(R Z6554 u92 92),Z1955,Z1955⟩,(R u113 Z2712 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4326 u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1152 23),Z5453,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2223 43),(R Z7097 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u72 Z390 72),(R (R Z4915 u78 78) u106 106),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1412,(R (R Z5725 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u45 Z2337 45),(R Z7429 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z618,(R Z5084 u78 78),Z618,Z618⟩,⟨(R Z1782 u106 106),(R (R Z6166 u64 64) u128 128),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u49 Z2579 49),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3536⟩,⟨⟨Z991,Z5210,Z991,Z991⟩,⟨Z1993,Z6694,Z1993,Z1993⟩,Z2764,Z3816⟩⟩,⟨⟨⟨Z181,(R (R Z4528 u29 29) u93 93),Z181,Z181⟩,⟨Z1254,(R Z5496 u106 106),Z1254,Z1254⟩,⟨(R u43 Z2243 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2973⟩,⟨⟨Z459,(R (R Z4955 u29 29) u93 93),Z459,Z459⟩,⟨(R u32 Z1432 32),(R (R (R Z5741 u29 29) u93 93) u106 106),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2457 u16 16),(R Z7509 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3234 u64 64)⟩,⟨⟨Z758,(R Z5119 u78 78),Z758,Z758⟩,⟨Z1850,(R Z6266 u16 16),Z1850,Z1850⟩,⟨Z2646,(R (R Z7822 u64 64) u128 128),Z2646,Z2646⟩,Z3618⟩,⟨⟨Z1014,(R Z5252 u106 106),Z1014,Z1014⟩,⟨Z2049,(R Z6824 u88 88),Z2049,Z2049⟩,Z2785,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,Z5348,Z1098,Z1098⟩,⟨Z2086,(R (R Z6945 u64 64) u128 128),Z2086,Z2086⟩,(R Z2836 u87 87)⟩,⟨⟨(R Z270 u8 8),(R (R Z4548 u29 29) u93 93),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u30 Z1319 30),Z5633,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u45 Z2304 45),(R (R Z7337 u16 16) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u43 Z525 43),(R (R Z5008 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u23 Z1592 23),Z5956,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2512 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3352⟩,⟨⟨Z894,(R Z5163 u78 78),Z894,Z894⟩,⟨Z1889,(R Z6466 u88 88),Z1889,Z1889⟩,Z2674,Z3686⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4194,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z5410,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u72 Z331 72),Z4716,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1360,(R Z5696 u106 106),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z588 u16 16),(R Z5064 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1731,Z6078,Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R Z7669 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨Z934,(R (R Z5182 u78 78) u106 106),Z934,Z934⟩,⟨Z1964,(R (R Z6628 u64 64) u128 128),Z1964,Z1964⟩,(R u113 Z2720 113),Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4427 u29 29) u93 93),Z141,Z141⟩,⟨(R u23 Z1158 23),(R (R (R Z5458 u29 29) u93 93) u106 106),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2227 107),(R Z7173 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4922,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u32 Z1418 32),(R (R Z5729 u29 29) u93 93),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u109 Z2363 109),(R Z7448 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3158⟩,⟨⟨(R u109 Z657 109),(R Z5089 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1815 107),(R Z6186 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z7754 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3561⟩,⟨⟨Z996,Z5215,Z996,Z996⟩,⟨Z2018,(R Z6719 u88 88),Z2018,Z2018⟩,Z2771,Z3829⟩⟩,⟨⟨⟨Z187,(R (R (R Z4532 u29 29) u93 93) u106 106),Z187,Z187⟩,⟨Z1283,(R (R Z5587 u29 29) u93 93),Z1283,Z1283⟩,⟨(R u43 Z2247 43),(R (R Z7282 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2985⟩,⟨⟨Z475,(R (R Z4980 u29 29) u93 93),Z475,Z475⟩,⟨(R u32 (R u30 Z1531 30) 32),(R (R Z5745 u29 29) u93 93),(R u32 (R u30 Z1531 30) 32),(R u32 (R u30 Z1531 30) 32)⟩,⟨Z2474,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2474,Z2474⟩,Z3252⟩,⟨⟨Z775,(R Z5131 u78 78),Z775,Z775⟩,⟨Z1859,(R Z6302 u88 88),Z1859,Z1859⟩,⟨Z2651,(R (R Z7839 u64 64) u128 128),Z2651,Z2651⟩,Z3635⟩,⟨⟨Z1031,(R (R (R Z5262 u29 29) u93 93) u106 106),Z1031,Z1031⟩,⟨Z2054,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2054,Z2054⟩,(R u23 Z2796 23),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25610 ok25610)
