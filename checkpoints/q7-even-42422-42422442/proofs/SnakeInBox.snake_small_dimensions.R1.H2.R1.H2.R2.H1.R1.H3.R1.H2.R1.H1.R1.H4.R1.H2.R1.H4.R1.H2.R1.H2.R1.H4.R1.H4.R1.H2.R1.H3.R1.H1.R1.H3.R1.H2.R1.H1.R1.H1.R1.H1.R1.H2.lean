import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304291885296) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 98966247473176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 16912449632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990851)) (node (node (lf 4899282953) (lf 3309875) (lf 4899282953) (lf 4899282953)) (node (lf 128104984289417) (lf 14227767324) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772262603) (lf 114358605185036) (lf 15772262603) (lf 15772262603)) (lf 15906726091)) (node (node (lf 3288440841) (lf 3244397) (lf 3288440841) (lf 3288440841)) (node (lf 12953460905) (lf 9298239969427482083368) (lf 12953460905) (lf 12953460905)) (node (lf 7583965257) (lf 15570567272) (lf 7583965257) (lf 7583965257)) (lf 62129856946257)) (node (node (lf 10330573028832560971784) (lf 12080021539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 8855392020763685584954) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368537) (lf 1062946276330946608) (lf 14564368537) (lf 14564368537)) (lf 1135041812513980596))) (node (node (node (lf 1335435) (lf 3178765) (lf 1335435) (lf 1335435)) (node (lf 1324080283297005574) (lf 113259898847256) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 4899528711) (lf 140752455024682) (lf 4899528711) (lf 4899528711)) (lf 15638241445)) (node (node (lf 1138699) (lf 3506497) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 7084387480700872769566) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323595) (lf 1044923084413141012) (lf 130306155323595) (lf 130306155323595)) (lf 139104396091627)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816485367955) (lf 112161729544268) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728707) (lf 7674638258362913259556) (lf 1728707) (lf 1728707)) (lf 141303419363561)) (node (node (lf 7969822190145161560200) (lf 1144019869408149568) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288604825) (lf 113262583201856) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826971) (lf 134152767569976) (lf 1826971) (lf 1826971)) (lf 8389615723))) (node (node (node (lf 10000343173) (lf 3440925) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 92365419511836) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 10738532360) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040911047)) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 9372026940224896368670) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 1153035863748902932) (lf 61028331806735) (lf 61028331806735)) (lf 9298240007368016167116)) (node (node (lf 99516071190661) (lf 864780748853870616) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 9371783757939645825076) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 96768163708966) (lf 729159) (lf 729159)) (lf 8892402629997261095088)) (node (node (lf 1279072873654468620) (lf 138549404860512) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 69823350956063) (lf 116561655005256) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 17181769832) (lf 6241755165) (lf 6241755165)) (lf 1711436586065756252))) (node (node (node (lf 10134560903) (lf 3211559) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 1135009369000722460) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311039013001) (lf 1153018270757289992) (lf 119311039013001) (lf 119311039013001)) (lf 128108474212521)) (node (node (lf 5301723143) (lf 3473761) (lf 5301723143) (lf 5301723143)) (node (lf 16040386703) (lf 7600977385056530694184) (lf 16040386703) (lf 16040386703)) (node (lf 1712209) (lf 11409817642) (lf 1712209) (lf 1712209)) (lf 140203907735783)) (node (node (lf 10268893331) (lf 13087522846) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319140) (lf 116560312827956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023635) (lf 97868346441776) (lf 2023635) (lf 2023635)) (lf 64329148440629)) (node (node (lf 10805821592) (lf 6198817661073102192664) (lf 10805821592) (lf 10805821592)) (node (lf 140750441873584) (lf 116562057658446) (lf 140750441873584) (lf 140750441873584)) (lf 1585320401457315920) (lf 14093884496544902398014)))) (node (node (node (node (lf 155659) (lf 3162371) (lf 155659) (lf 155659)) (node (lf 99517145063557) (lf 102264782405656) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377215173) (lf 139654889193596) (lf 125908377215173) (lf 125908377215173)) (lf 1876069)) (node (node (lf 110511187370119) (lf 3277113) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 16107044892) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 1153051256375050252) (lf 1679437) (lf 1679437)) (lf 16040943787)) (node (node (lf 1225023080049508360) (lf 3244399) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 132503030833321) (lf 837768498280611892) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595529) (lf 1044949473497514064) (lf 132505178595529) (lf 132505178595529)) (lf 62129856716849)) (node (node (lf 88520954912905) (lf 864793393975787578) (lf 88520954912905) (lf 88520954912905)) (node (lf 11511056563710483300376) (lf 1135009369001033786) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1007709) (lf 8707908134668730171440) (lf 1007709) (lf 1007709)) (lf 1135041811574325428))) (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384615) (lf 10201333784) (lf 1384615) (lf 1384615)) (node (lf 15503794375) (lf 13154017348) (lf 15503794375) (lf 15503794375)) (lf 16443547845)) (node (node (lf 2885804043) (lf 3195205) (lf 2885804043) (lf 2885804043)) (node (lf 15772115115) (lf 9297996769550045495326) (lf 15772115115) (lf 15772115115)) (node (lf 114912724033677) (lf 765693304674533396) (lf 114912724033677) (lf 114912724033677)) (lf 139104127639725)) (node (node (lf 46732801122323) (lf 3441021) (lf 46732801122323) (lf 46732801122323)) (node (lf 16308920467) (lf 116559776055380) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1153019372147982372) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363505)) (node (node (lf 1946378251) (lf 13825761358) (lf 1946378251) (lf 1946378251)) (node (lf 67624193450027) (lf 1080969471202164800) (lf 67624193450027) (lf 67624193450027)) (node (lf 2056395) (lf 1153055657374416952) (lf 2056395) (lf 2056395)) (lf 17114833147))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 102266124582940) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 6125057697579801018376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9076870068535266164902)) (node (node (lf 5167620109) (lf 3457359) (lf 5167620109) (lf 5167620109)) (node (lf 1062946280693907596) (lf 98967321215016) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644900102929465358) (lf 792723705108496420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9298240007367613317292)) (node (node (lf 810731505810817156) (lf 92369915805724) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363716797751741415444) (lf 109963242962996) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 974931) (lf 7674674288259443916838) (lf 974931) (lf 974931)) (lf 1990771)) (node (node (lf 10551960965571011592206) (lf 16912449571) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 131954818023496) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 17181868148) (lf 16980353229) (lf 16980353229)) (lf 141304224768245))) (node (node (node (lf 11208351879) (lf 3326247) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 927851479636181020) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 114358336749576) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855486620552901755048)) (node (node (lf 10671480971) (lf 3162467) (lf 10671480971) (lf 10671480971)) (node (lf 130853696258190) (lf 7822347321140702724136) (lf 130853696258190) (lf 130853696258190)) (node (lf 53331750412361) (lf 96767761170480) (lf 53331750412361) (lf 53331750412361)) (lf 17114734831)) (node (node (lf 10671546515) (lf 1080956277062393896) (lf 10671546515) (lf 10671546515)) (node (lf 12416606375) (lf 131953475846196) (lf 12416606375) (lf 12416606375)) (node (lf 2023623) (lf 7674674293757002055728) (lf 2023623) (lf 2023623)) (lf 64328208916533)) (node (node (lf 1335331) (lf 9297870665461944008728) (lf 1335331) (lf 1335331)) (node (lf 1153027619828400288) (lf 138552290541646) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1892581) (lf 141304358985975)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 9371810764144247308312) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 14161182740) (lf 125907840311429) (lf 125907840311429)) (lf 7852630117)) (node (node (lf 110512261111941) (lf 3211583) (lf 110512261111941) (lf 110512261111941)) (node (lf 1400875) (lf 810742501530304542) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 140748226936846) (lf 59928551710733) (lf 59928551710733)) (lf 1941613)) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 98967590010932) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118984) (lf 140753461575790) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129454063665)) (node (node (lf 119307817394313) (lf 12482797626) (lf 119307817394313) (lf 119307817394313)) (node (lf 12416622761) (lf 139650460008506) (lf 12416622761) (lf 12416622761)) (node (lf 1007643) (lf 129754318340146) (lf 1007643) (lf 1007643)) (lf 17114783987))) (node (node (node (lf 4630585349) (lf 3277077) (lf 4630585349) (lf 4630585349)) (node (lf 15503532199) (lf 756691601501437980) (lf 15503532199) (lf 15503532199)) (node (lf 15503777927) (lf 2097375) (lf 15503777927) (lf 15503777927)) (lf 1892455)) (node (node (lf 11476770955) (lf 3342661) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 112160789856286) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1153022669609173012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057823917)) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579221) (lf 1409120) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 1153022670682914852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 132507057856689)) (node (node (lf 10671579275) (lf 14228414548) (lf 10671579275) (lf 10671579275)) (node (lf 102816283967642) (lf 138551351017536) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810525) (lf 114362363281476) (lf 1810525) (lf 1810525)) (lf 17114816755))) (node (node (node (lf 13221798021) (lf 3490079) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 131952938975260) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 1153011673687425032) (lf 128107132035271) (lf 128107132035271)) (lf 13282160193960349040712)) (node (node (lf 94567463469188) (lf 3490133) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879669903) (lf 102265856147496) (lf 11879669903) (lf 11879669903)) (node (lf 131405666967695) (lf 1044925284241702948) (lf 131405666967695) (lf 131405666967695)) (lf 69826572574799)) (node (node (lf 954862087049461892) (lf 1335324) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 112162266251316) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 1153035864956862502) (lf 581655) (lf 581655)) (lf 16846332147)) (node (node (lf 88521357615247) (lf 17046683715) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028272) (lf 113263388508236) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 1153051260938453072) (lf 778271) (lf 778271)) (lf 1153060609606975724))) (node (node (node (lf 1122313) (lf 3309867) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 954875276826345500) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 1153049057083326472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976939)) (node (node (lf 13892837519) (lf 3342691) (lf 13892837519) (lf 13892837519)) (node (lf 4362477609) (lf 8855392010868080934952) (lf 4362477609) (lf 4362477609)) (node (lf 7583965263) (lf 140749300826160) (lf 7583965263) (lf 7583965263)) (lf 16040943823)) (node (node (lf 1237127) (lf 1409059) (lf 1237127) (lf 1237127)) (node (lf 16577355943) (lf 9372080995515052818484) (lf 16577355943) (lf 16577355943)) (node (lf 1777753) (lf 114361021104176) (lf 1777753) (lf 1777753)) (lf 139104664576213)) (node (node (lf 417827) (lf 9371702677753190219800) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1144030862041153620) (lf 1614019) (lf 1614019)) (lf 1876131) (lf 1153061709118619870)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 918817893310365720) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 1004399484933111844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6778560549)) (node (node (lf 900812293645844612) (lf 3375425) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 10994736881380117200906) (lf 6862999530218191224862) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551661581) (lf 747685509006147604) (lf 59928551661581) (lf 59928551661581)) (lf 68726792429645)) (node (node (lf 10403094675) (lf 3228021) (lf 10403094675) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 12483657786) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 696403) (lf 8560036937906308562980) (lf 696403) (lf 696403)) (lf 132507192107241)) (node (node (lf 7969714099905612644488) (lf 918839882200670272) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416524441) (lf 109964048269376) (lf 12416524441) (lf 12416524441)) (node (lf 2056413) (lf 12348538936) (lf 2056413) (lf 2056413)) (lf 2023655))) (node (node (node (lf 2483200005) (lf 3424537) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 10603446300) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 78074452492296) (lf 57729796874309) (lf 57729796874309)) (lf 16040927463)) (node (node (lf 13624270987) (lf 3260747) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 9298113863140357341214) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 129752305074196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127590605)) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 7600896326860307644468) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 1153035864822644772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132506789224625)) (node (node (lf 837756402512576650) (lf 786467) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126002723126591642) (lf 8855355999663247949896) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321693) (lf 130855843250256) (lf 6510321693) (lf 6510321693)) (lf 16846250171))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 57727112224777) (lf 12080021532) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 1153012773199069192) (lf 114912455598217) (lf 114912455598217)) (lf 132506789404841)) (node (node (lf 918828891447050372) (lf 3318163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468623) (lf 105564391079976) (lf 16040468623) (lf 16040468623)) (node (lf 8191291231262545068174) (lf 11141382182) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13503521126143666995278)) (node (node (lf 2080579607) (lf 954849988058832926) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025317) (lf 113261777895476) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777863) (lf 1153018273038991402) (lf 1777863) (lf 1777863)) (lf 9224480056519836713138)) (node (node (lf 999887088878043278) (lf 837753097467166744) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 141300197695665) (lf 131955086458956) (lf 141300197695665) (lf 141300197695665)) (lf 12986944728738600517712) (lf 1153060609204256988))) (node (node (node (lf 1677795333) (lf 3244337) (lf 1677795333) (lf 1677795333)) (node (lf 128104984289445) (lf 13825064988) (lf 128104984289445) (lf 128104984289445)) (node (lf 7181295691) (lf 87970325970956) (lf 7181295691) (lf 7181295691)) (lf 7449960491)) (node (node (lf 5435940877) (lf 3309929) (lf 5435940877) (lf 5435940877)) (node (lf 1369155863667154984) (lf 1080956277062631464) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 6510223437) (lf 140749837697080) (lf 6510223437) (lf 6510223437)) (lf 17114718415)) (node (node (lf 10330428896601853558792) (lf 864790095440904244) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107986675349635222) (lf 109963645616186) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288969) (lf 134152230699056) (lf 6510288969) (lf 6510288969)) (lf 139104664461493)) (node (node (lf 1466531) (lf 954857689203769368) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 138552693194836) (lf 46734412161093) (lf 46734412161093)) (lf 1892515) (lf 141304359002353))))) (node (node (node (node (node (lf 90117) (lf 141304291885248) (lf 90117) (lf 90117)) (node (lf 10773348927598900822020) (lf 7084387477402337886232) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747322053) (lf 17046683744) (lf 117111747322053) (lf 117111747322053)) (lf 1990819)) (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 131948912312348) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 17181016076) (lf 13758980235) (lf 13758980235)) (lf 15906726059)) (node (node (lf 5435924489) (lf 3309933) (lf 5435924489) (lf 5435924489)) (node (lf 16174686377) (lf 138549740404776) (lf 16174686377) (lf 16174686377)) (node (lf 7584096337) (lf 16375873652) (lf 7584096337) (lf 7584096337)) (lf 62129856946225)) (node (node (lf 88520954929289) (lf 12080930868) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953542169) (lf 116560715481146) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564270233) (lf 1071953475719905328) (lf 14564270233) (lf 14564270233)) (lf 1135041812513849524))) (node (node (node (lf 1597579) (lf 3244301) (lf 1597579) (lf 1597579)) (node (lf 1324114368224616482) (lf 9298086838244058185752) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 5302181895) (lf 1004403883784994864) (lf 5302181895) (lf 5302181895)) (lf 16443613413)) (node (node (lf 1006739467) (lf 3522881) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 7822257243650597011486) (lf 102815948431499) (lf 102815948431499)) (node (lf 112713566560397) (lf 140748226986004) (lf 112713566560397) (lf 112713566560397)) (lf 132507057873101)) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 133603213615283) (lf 13691617356) (lf 133603213615283) (lf 133603213615283)) (node (lf 1990867) (lf 8560081973902582349860) (lf 1990867) (lf 1990867)) (lf 132507192074449)) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (node (lf 864792845361676440) (lf 8855392024062220468288) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728715) (lf 17181376568) (lf 1728715) (lf 1728715)) (lf 8389615675))) (node (node (node (lf 11074084997) (lf 3473693) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061863) (lf 1080956277062172700) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 936836692550746120) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040911015)) (node (node (lf 1946263563) (lf 3490125) (lf 1946263563) (lf 1946263563)) (node (lf 792728653582860428) (lf 138549069316126) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028197556239) (lf 1153049057888632852) (lf 61028197556239) (lf 61028197556239)) (lf 9298240007368016167084)) (node (node (lf 117108257235077) (lf 10200834072) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363446580124630417428) (lf 864790090944610356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 974937) (lf 7674638259462424887334) (lf 974937) (lf 974937)) (lf 9445818464107209818288)) (node (node (lf 10478164980977407000588) (lf 138551552344160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705567) (lf 9371900862525073948744) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369885) (lf 130857722298476) (lf 8389369885) (lf 8389369885)) (lf 1711436586065690716))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824421) (lf 954868679756480540) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 101164197019656) (lf 128107132035209) (lf 128107132035209)) (lf 132506789159081)) (node (node (lf 5301854223) (lf 3490145) (lf 5301854223) (lf 5301854223)) (node (lf 96768433111182) (lf 8855355982071061905448) (lf 96768433111182) (lf 96768433111182)) (node (lf 44535523156041) (lf 801737501433020464) (lf 44535523156041) (lf 44535523156041)) (lf 132507192058063)) (node (node (lf 10671562903) (lf 864783498371137576) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319124) (lf 9298113875234985246772) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728663) (lf 1153019372953288752) (lf 1728663) (lf 1728663)) (lf 68727329300565)) (node (node (lf 105563922088088) (lf 6641539518842936737816) (lf 105563922088088) (lf 105563922088088)) (node (lf 140750441873568) (lf 9298113889528636407886) (lf 140750441873568) (lf 140750441873568)) (lf 843877) (lf 14093884496544365527102)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 7527136356769936703512) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853765) (lf 9127485448) (lf 117111478853765) (lf 117111478853765)) (lf 7315726437)) (node (node (lf 110512261111943) (lf 3359035) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118005452542083208) (lf 16912449564) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162635) (lf 792721504877281294) (lf 59928820162635) (lf 59928820162635)) (lf 16846250155)) (node (node (lf 1225023082331226124) (lf 3285391) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 132504104607917) (lf 918833291573428276) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 1071971071261786192) (lf 132505178579145) (lf 132505178579145)) (lf 62129722695761)) (node (node (lf 101715631349909) (lf 878307492936286266) (lf 101715631349909) (lf 101715631349909)) (node (lf 1405158271937314856) (lf 131953878499386) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 761883) (lf 1153049059767681072) (lf 761883) (lf 761883)) (lf 2023543))) (node (node (node (lf 1089541) (lf 3457297) (lf 1089541) (lf 1089541)) (node (lf 11342766215) (lf 131951596797976) (lf 11342766215) (lf 11342766215)) (node (lf 13490512007) (lf 2097235) (lf 13490512007) (lf 13490512007)) (lf 16443547813)) (node (node (lf 5033517067) (lf 3227973) (lf 5033517067) (lf 5033517067)) (node (lf 129205167022219) (lf 8855301933377975222302) (lf 129205167022219) (lf 129205167022219)) (node (lf 121510062301325) (lf 96766955749396) (lf 121510062301325) (lf 121510062301325)) (lf 130307900154029)) (node (node (lf 15944596496389) (lf 3473789) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929061900174174208146) (lf 1080980470345105492) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632900) (lf 101166076067876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507191877809)) (node (node (lf 3959660571) (lf 13826023502) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909018) (lf 12885688384) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1663131) (lf 15838576702) (lf 1663131) (lf 1663131)) (lf 16980599027))) (node (node (node (lf 13221601413) (lf 3408159) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 109962706092060) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 6493992579054663139336) (lf 114912455614661) (lf 114912455614661)) (lf 1908841)) (node (node (lf 9887797112474035109892) (lf 3539279) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1062944631225090188) (lf 9371756729744811786280) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929432590) (lf 828752502127525924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999)) (node (node (lf 954846693886673028) (lf 98966985670684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973740197) (lf 9371846808334429126708) (lf 101716973740197) (lf 101716973740197)) (node (lf 679959) (lf 8560118003799113007142) (lf 679959) (lf 679959)) (lf 7852679219)) (node (node (lf 10551960982613777399830) (lf 16913031292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356228145) (lf 138551887888456) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 1153035866970128452) (lf 794719) (lf 794719)) (lf 139105067245805))) (node (node (node (lf 13355835527) (lf 3162411) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824393) (lf 1080973869248479260) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560226109437932765320) (lf 127552476479496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1049465172316979368)) (node (node (lf 13892706443) (lf 3195235) (lf 13892706443) (lf 13892706443)) (node (lf 130853696225422) (lf 8855364989270316662824) (lf 130853696225422) (lf 130853696225422)) (node (lf 5436465225) (lf 882802294725836848) (lf 5436465225) (lf 5436465225)) (lf 16175194319)) (node (node (lf 1237139) (lf 13087604776) (lf 1237139) (lf 1237139)) (node (lf 16577405107) (lf 9372026952319524274228) (lf 16577405107) (lf 16577405107)) (node (lf 1630359) (lf 8560118009296671146032) (lf 1630359) (lf 1630359)) (lf 13724936101522781798452)) (node (node (lf 303139) (lf 6862945483724127797272) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 139651802185806) (lf 1597507) (lf 1597507)) (lf 1925349) (lf 141304358985967)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 900803494800850968) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1826976) (lf 125908377182341) (lf 125908377182341)) (lf 7315693637)) (node (node (lf 110512261243017) (lf 3244351) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342104577679573002) (lf 954857689606422558) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928820162629) (lf 96766553096206) (lf 59928820162629) (lf 59928820162629)) (lf 68727060930667)) (node (node (lf 1543675923) (lf 3506545) (lf 1543675923) (lf 1543675923)) (node (lf 11289668610479358230546) (lf 12081004596) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 131955422773452) (lf 6494001601647080685604) (lf 131955422773452) (lf 131955422773452)) (lf 13577312605488510795824)) (node (node (lf 119309428072601) (lf 13087752250) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416622745) (lf 7527172407557188288576) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 134152364916786) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2023667))) (node (node (node (lf 1409392645) (lf 3293461) (lf 1409392645) (lf 1409392645)) (node (lf 1368199) (lf 94568603435036) (lf 1368199) (lf 1368199)) (node (lf 8486430125394151096454) (lf 140753864646772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449944167)) (node (node (lf 13624254603) (lf 3424585) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577771) (lf 113260301500446) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 9932619796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104396091597)) (node (node (lf 46731190509573) (lf 3383707) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864371) (lf 16107536496) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 127554355527716) (lf 134704470204565) (lf 134704470204565)) (lf 141303419347153)) (node (node (lf 12550660251) (lf 14228676692) (lf 12550660251) (lf 12550660251)) (node (lf 137451504287914) (lf 139650862661696) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510321749) (lf 17181474884) (lf 6510321749) (lf 6510321749)) (lf 17114816747))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 1409052) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 6494001586253917896712) (lf 114912455614601) (lf 114912455614601)) (lf 13282160193960349040680)) (node (node (lf 112159649513604) (lf 3359063) (lf 112159649513604) (lf 112159649513604)) (node (lf 16040468651) (lf 7527136365566029725736) (lf 16040468651) (lf 16040468651)) (node (lf 131405532717199) (lf 140748495519780) (lf 131405532717199) (lf 131405532717199)) (lf 69826438324303)) (node (node (lf 954862087250813060) (lf 548892) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573477) (lf 9371864822732938641460) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 1153049059096592422) (lf 974871) (lf 974871)) (lf 16443662515)) (node (node (lf 88521357582479) (lf 17047249022) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441187619047669808) (lf 116561923440716) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 1153052360450097232) (lf 1827023) (lf 1827023)) (lf 1153060609606975708))) (node (node (node (lf 1677795335) (lf 3326251) (lf 1677795335) (lf 1677795335)) (node (lf 128104447402121) (lf 1080976068271767580) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 720654015100207116) (lf 1663051) (lf 1663051)) (lf 7315742795)) (node (node (lf 927828394254614662) (lf 3178857) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62126769446953) (lf 116559507521576) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 11946688562) (lf 53331750395977) (lf 53331750395977)) (lf 140203773452495)) (node (node (lf 1253401) (lf 1409187) (lf 1253401) (lf 1253401)) (node (lf 101167016493206) (lf 7822284280641524072506) (lf 101167016493206) (lf 101167016493206)) (node (lf 6510288981) (lf 127555160834096) (lf 6510288981) (lf 6510288981)) (lf 139104664576181)) (node (node (lf 1351843) (lf 837764098891923480) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 131955623329876) (lf 1630403) (lf 1630403)) (lf 1925351) (lf 1153061709118554334)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 8855355973274968883224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 1004403882979688484) (lf 1630279) (lf 1630279)) (lf 15906709733)) (node (node (lf 7379454317793297612932) (lf 3408193) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736881380117200906) (lf 7822230222052832739358) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939109294114947140) (lf 792721505279934484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429788193594314408036)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 12886310976) (lf 12550840499) (lf 12550840499)) (node (lf 680003) (lf 1153012775078117412) (lf 680003) (lf 680003)) (lf 141303419363565)) (node (node (lf 7969822190145161576596) (lf 954868685058244672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288703145) (lf 7600977398250670227520) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810587) (lf 107764488110136) (lf 1810587) (lf 1810587)) (lf 2056315))) (node (node (node (lf 4630683653) (lf 3522841) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 1134993975837704220) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 738678308946083848) (lf 44535120437257) (lf 44535120437257)) (lf 16577798375)) (node (node (lf 11476885643) (lf 3293515) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 9371900839435329765406) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 130851816718356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127590573)) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 8855274923874838855732) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 1153049058962374692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303419117745)) (node (node (lf 1279038238836817932) (lf 1335392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126002723126591642) (lf 7822347338732888768584) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369941) (lf 17181573200) (lf 8389369941) (lf 8389369941)) (lf 2072701))) (node (node (node (lf 2617368583) (lf 3309861) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 864793387331960860) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668906181) (lf 6789194527430081380360) (lf 128107668906181) (lf 128107668906181)) (lf 128108608430249)) (node (node (lf 112161729912964) (lf 3375457) (lf 112161729912964) (lf 112161729912964)) (node (lf 11476983951) (lf 7527172394363048755240) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297806) (lf 936839992696242214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13503584176538450182222)) (node (node (lf 1677910023) (lf 10603487262) (lf 1677910023) (lf 1677910023)) (node (lf 134702591025301) (lf 9298086853637220974644) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023641) (lf 129753781469226) (lf 2023641) (lf 2023641)) (lf 2007157)) (node (node (lf 999887088878010510) (lf 918817891967795224) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 141300197695649) (lf 138552156323916) (lf 141300197695649) (lf 141300197695649)) (lf 12986944728738600517712) (lf 2089087))) (node (node (node (lf 2751537157) (lf 3326257) (lf 2751537157) (lf 2751537157)) (node (lf 101716168319113) (lf 1135020364117164060) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302214667) (lf 936836692819181580) (lf 5302214667) (lf 5302214667)) (lf 7181262891)) (node (node (lf 3288457225) (lf 3342697) (lf 3288457225) (lf 3288457225)) (node (lf 11879686313) (lf 11275075624) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 1310782) (lf 7583965261) (lf 7583965261)) (lf 9372026984762366017742)) (node (node (lf 10330573011789929414664) (lf 927840490224205876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135252279607446) (lf 112162668904506) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510288921) (lf 17181311024) (lf 6510288921) (lf 6510288921)) (lf 139104664330421)) (node (node (lf 1351717) (lf 94568201322520) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 139652204838996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1990891) (lf 141304359002305))))) (node (node (node (node (node (lf 155653) (lf 141304291786944) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 7822257240352062128152) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840344261) (lf 138554572243056) (lf 125907840344261) (lf 125907840344261)) (lf 1597603)) (node (node (lf 79791760605869319544422404) (lf 3424565) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6789194545579406164104) (lf 786460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772278987) (lf 1153029266142167052) (lf 15772278987) (lf 15772278987)) (lf 16846282987)) (node (node (lf 5436219405) (lf 3342701) (lf 5436219405) (lf 5436219405)) (node (lf 16174817457) (lf 139649252048936) (lf 16174817457) (lf 16174817457)) (node (lf 114912858317001) (lf 2097312) (lf 114912858317001) (lf 114912858317001)) (lf 62129856913489)) (node (node (lf 101715631349911) (lf 12080144436) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339638497305) (lf 9298113878533520130106) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311240331416) (lf 140749300023344) (lf 119311240331416) (lf 119311240331416)) (lf 1103514964915290292))) (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 10847144904496058220550) (lf 116558433779736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6912794631) (lf 1044957720908464176) (lf 6912794631) (lf 6912794631)) (lf 15906676933)) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 8855274911780210950174) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 90169885884436) (lf 130305886871693) (lf 130305886871693)) (lf 132507057873069)) (node (node (lf 15944596496403) (lf 3391869) (lf 15944596496403) (lf 15944596496403)) (node (lf 12550824083) (lf 954876382243618894) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1153018272636338212) (lf 1728659) (lf 1728659)) (lf 132507192074417)) (node (node (lf 2080612379) (lf 13691805772) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 116561118134336) (lf 1531963) (lf 1531963)) (node (lf 2056403) (lf 1153035866164822072) (lf 2056403) (lf 2056403)) (lf 8523833459))) (node (node (node (lf 13221568645) (lf 3490077) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 11274616860) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527523827993837576) (lf 1044923083607834632) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16577781927)) (node (node (lf 5167489035) (lf 3359055) (lf 5167489035) (lf 5167489035)) (node (lf 1062946280693907620) (lf 139648580960286) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465414) (lf 1153055654958497812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8855504637150434525356)) (node (node (lf 117110136316053) (lf 10201096216) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716797751741530132) (lf 105565196386356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729111) (lf 8560081975002093977638) (lf 729111) (lf 729111)) (lf 9445818464106941382832)) (node (node (lf 1279072873654419468) (lf 16107462768) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1432179870104240158) (lf 1080973869248675912) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 14832804045) (lf 17181802604) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675347548))) (node (node (node (lf 13355786375) (lf 3260711) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 12885426204) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 8560117987306438590472) (lf 128107668906121) (lf 128107668906121)) (lf 1080992019110461640)) (node (node (lf 43432789794827) (lf 3514795) (lf 43432789794827) (lf 43432789794827)) (node (lf 130853696258214) (lf 112161460944936) (lf 130853696258214) (lf 130853696258214)) (node (lf 53331750412365) (lf 828759099197292592) (lf 53331750412365) (lf 53331750412365)) (lf 16175194343)) (node (node (lf 10268893319) (lf 878307491728326696) (lf 10268893319) (lf 10268893319)) (node (lf 1098977826827436180) (lf 12080382004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 101166881374256) (lf 1827015) (lf 1827015)) (lf 68727329300533)) (node (node (lf 12886220958) (lf 7822131139562495524888) (lf 12886220958) (lf 12886220958)) (node (lf 140750441808032) (lf 13825212494) (lf 140750441808032) (lf 140750441808032)) (lf 876647) (lf 14093884494345342271550)))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 7600923333064909127704) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 9395920908) (lf 125908377247941) (lf 125908377247941)) (lf 7047258181)) (node (node (lf 92919001325701) (lf 3391803) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123400) (lf 17046683676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551710789) (lf 10738581518) (lf 59928551710789) (lf 59928551710789)) (lf 15772246187)) (node (node (lf 1225023082331226120) (lf 3342703) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 132504104607913) (lf 927840490828185652) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080978823360118984) (lf 140751448309840) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129722695729)) (node (node (lf 101715094446217) (lf 12482723875) (lf 101715094446217) (lf 101715094446217)) (node (lf 1405154423310975000) (lf 9372026955618059157562) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1007691) (lf 1153052358302613552) (lf 1007691) (lf 1007691)) (lf 8523800691))) (node (node (node (lf 872488965) (lf 3522833) (lf 872488965) (lf 872488965)) (node (lf 15503532199) (lf 138548666662936) (lf 15503532199) (lf 15503532199)) (node (lf 15503843527) (lf 2097363) (lf 15503843527) (lf 15503843527)) (lf 15369543845)) (node (node (lf 9597722763) (lf 3260741) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 105563719991326) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323533) (lf 97866467393556) (lf 130306155323533) (lf 130306155323533)) (lf 139104396091621)) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 14228488276) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 7674674287159932289060) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347177)) (node (node (lf 3959676955) (lf 1080980466318344227) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957843482) (lf 131954281152576) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056347) (lf 16375513150) (lf 2056347) (lf 2056347)) (lf 16980599019))) (node (node (node (lf 11074183301) (lf 3440927) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 112161729380380) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 90169080578056) (lf 128106595147973) (lf 128106595147973)) (lf 62129454243913)) (node (node (lf 112711552835723) (lf 3391829) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693858444) (lf 837761896110571560) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644899552838074382) (lf 11007164452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574827)) (node (node (lf 954862087250813074) (lf 13087014940) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973740181) (lf 7600977391653600460852) (lf 101716973740181) (lf 101716973740181)) (node (lf 778263) (lf 107763280150566) (lf 778263) (lf 778263)) (lf 7986896947)) (node (node (lf 10551960982613777399822) (lf 17046683683) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047669808) (lf 139651399532616) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 1153049061109858372) (lf 778319) (lf 778319)) (lf 141304224719085))) (node (node (node (lf 13356032135) (lf 3195179) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289447) (lf 13422362652) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262138234951729288) (lf 130851011411976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080992019110232232)) (node (node (lf 10671480967) (lf 3228003) (lf 10671480967) (lf 10671480967)) (node (lf 130853293572238) (lf 9298086847040151207976) (lf 130853293572238) (lf 130853293572238)) (node (lf 62128917192783) (lf 936845490254381104) (lf 62128917192783) (lf 62128917192783)) (lf 140203773485263)) (node (node (lf 10671546503) (lf 116559775957027) (lf 10671546503) (lf 10671546503)) (node (lf 12416508055) (lf 138550545711156) (lf 12416508055) (lf 12416508055)) (node (lf 2023575) (lf 1153022671488221232) (lf 2023575) (lf 2023575)) (lf 13724936101522781667380)) (node (node (lf 319523) (lf 756688306724732952) (lf 319523) (lf 319523)) (node (lf 565315) (lf 14227865684) (lf 565315) (lf 565315)) (lf 1990885) (lf 140204578889967)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 8855337958876459368472) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 17181179987) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693605)) (node (node (lf 756688309476966532) (lf 3326271) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1342130966965346338) (lf 1080958479173025822) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535388872717) (lf 114358739402766) (lf 44535388872717) (lf 44535388872717)) (lf 68726792478797)) (node (node (lf 3422724115) (lf 3359091) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357093109794) (lf 1144013272942362676) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 131955422773448) (lf 6789149506826970382372) (lf 131955422773448) (lf 131955422773448)) (lf 13577312605488242360368)) (node (node (lf 119309428007049) (lf 900825489529700416) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526441) (lf 7600959383852160712768) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 17181327410) (lf 1827037) (lf 1827037)) (lf 17114783975))) (node (node (node (lf 2483134469) (lf 3375385) (lf 2483134469) (lf 2483134469)) (node (lf 1892519) (lf 864777994168942620) (lf 1892519) (lf 1892519)) (node (lf 1646665) (lf 720652915320127496) (lf 1646665) (lf 1646665)) (lf 7047274535)) (node (node (lf 10403045515) (lf 3457353) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 954849988864278558) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 114359142055956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104396091565)) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 16912842876) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 134151425392676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507057660081)) (node (node (lf 12550627475) (lf 1135023665269669972) (lf 12550627475) (lf 12550627475)) (node (lf 137451504287898) (lf 7600977402648716738632) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510321741) (lf 127557308317776) (lf 6510321741) (lf 6510321741)) (lf 17114816699))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 139649520484380) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 6789149491433807593480) (lf 128106595147913) (lf 128106595147913)) (lf 108807456308923179341512744)) (node (node (lf 918828891447050372) (lf 3359067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879637135) (lf 864783493874843688) (lf 11879637135) (lf 11879637135)) (node (lf 131405532684431) (lf 792724804620124198) (lf 131405532684431) (lf 131405532684431)) (lf 69826438291535)) (node (node (lf 1237015) (lf 1597468) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 927840485727911988) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 96768432144426) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577880243)) (node (node (lf 8191075032088930599054) (lf 711652306021744664) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926222979120) (lf 1080976068271931468) (lf 175926222979120) (lf 175926222979120)) (lf 2089183) (lf 1153060609606910172))) (node (node (node (lf 2751537159) (lf 3178801) (lf 2751537159) (lf 2751537159)) (node (lf 101716705222821) (lf 13690830876) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302231115) (lf 78074720927756) (lf 5302231115) (lf 5302231115)) (lf 7315742763)) (node (node (lf 1006739465) (lf 3211625) (lf 1006739465) (lf 1006739465)) (node (lf 7583703081) (lf 9298113868637915480104) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 12349341752) (lf 5436448841) (lf 5436448841)) (lf 17114718439)) (node (node (lf 31337759301641) (lf 1409091) (lf 31337759301641) (lf 31337759301641)) (node (lf 135252279705766) (lf 8855301948771138011194) (lf 135252279705766) (lf 135252279705766)) (node (lf 5973385289) (lf 129754184122416) (lf 5973385289) (lf 5973385289)) (lf 134706483601589)) (node (node (lf 1368227) (lf 900814493675225112) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 9298239993616737894484) (lf 1663171) (lf 1663171)) (lf 1990887) (lf 1153061708850118878)))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 112160387203096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302198343) (lf 1044957720103157796) (lf 5302198343) (lf 5302198343)) (lf 16443580645)) (node (node (lf 900812294652502150) (lf 3440961) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12550774955) (lf 98966650126366) (lf 12550774955) (lf 12550774955)) (node (lf 100344237589254090412032012) (lf 10738630676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13429734148749317144652)) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 918844286689706056) (lf 12148170899) (lf 12148170899)) (node (lf 942163) (lf 6789194542823244169252) (lf 942163) (lf 942163)) (lf 132507192107217)) (node (node (lf 7969822186296669536392) (lf 12886237248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703129) (lf 112163071557696) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 114361557975096) (lf 1827019) (lf 1827019)) (lf 8523849851))) (node (node (node (lf 4630814725) (lf 3375389) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 918826688060915740) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 747685508200841224) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863)) (node (node (lf 13624500363) (lf 3342667) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 10603986974) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 134150351650836) (lf 1695823) (lf 1695823)) (lf 130307497500845)) (node (node (lf 117108257235091) (lf 116559171977283) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864357) (lf 102266661453876) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1153055656032239652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445818464107210014928)) (node (node (lf 10478164980977407000588) (lf 786499) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244511) (lf 8855365006862502707272) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820701) (lf 129757942218856) (lf 6241820701) (lf 6241820701)) (lf 14020088513050675347548))) (node (node (node (lf 2617434119) (lf 3326245) (lf 2617434119) (lf 2617434119)) (node (lf 57728186064937) (lf 954865381221548060) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 96766150443016) (lf 128106595131529) (lf 128106595131529)) (lf 132506789388489)) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 900812290893873192) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125265038) (lf 1044926383753330726) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203907735787)) (node (node (lf 2080563219) (lf 10940039198) (lf 2080563219) (lf 2080563219)) (node (lf 134702322458773) (lf 9371873829932193398836) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 17181261866) (lf 1777815) (lf 1777815)) (lf 68727329415253)) (node (node (lf 999886538786652302) (lf 1080947480969052184) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197630113) (lf 139651667968076) (lf 141300197630113) (lf 141300197630113)) (lf 1585320401457348696) (lf 69827243663423))) (node (node (node (lf 2751668233) (lf 3162419) (lf 2751668233) (lf 2751668233)) (node (lf 128105521160357) (lf 116554675683356) (lf 128105521160357) (lf 128105521160357)) (node (lf 99740291179273090748661770) (lf 96766418878476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040960235)) (node (node (lf 5435940873) (lf 3178861) (lf 5435940873) (lf 5435940873)) (node (lf 12953460909) (lf 1134999473396383784) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 13154648132) (lf 62128917192777) (lf 62128917192777)) (lf 1974385)) (node (node (lf 10330573028832560988180) (lf 954862087988478004) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135251876954262) (lf 113262180548666) (lf 135251876954262) (lf 135251876954262)) (node (lf 5973286937) (lf 936845484885524528) (lf 5973286937) (lf 5973286937)) (lf 134705544077493)) (node (node (lf 10773348927599102173218) (lf 1080958478770372632) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 97926681079912863791333380) (lf 9372081013107238862932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925315) (lf 141304358904001))))) (node (node (node (node (node (lf 90119) (lf 141304157569216) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 8855274908481676066840) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342661) (lf 139654083887216) (lf 112713432342661) (lf 112713432342661)) (lf 8929278100447367282850)) (node (node (lf 92919001325703) (lf 3211577) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 138546787385372) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634004080183119200394) (lf 1153035863212032012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943819)) (node (node (lf 5436219401) (lf 3162479) (lf 5436219401) (lf 5436219401)) (node (lf 106114751766697) (lf 9372080988917983051816) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178595533) (lf 17181179966) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913457)) (node (node (lf 101715094462601) (lf 13087703092) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953443865) (lf 12483035194) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 1153035865627951152) (lf 761931) (lf 761931)) (lf 9298262528114529304756))) (node (node (node (lf 1597587) (lf 3375377) (lf 1597587) (lf 1597587)) (node (lf 10847144904496058220550) (lf 1080947480969609240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 1044957721445335096) (lf 13893181639) (lf 13893181639)) (lf 15906676901)) (node (node (lf 5033271307) (lf 3178821) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 102265185058846) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 1153011674492731412) (lf 130306155323589) (lf 130306155323589)) (lf 139104127639757)) (node (node (lf 46731190509587) (lf 3416479) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308986035) (lf 13825835086) (lf 16308986035) (lf 16308986035)) (node (lf 1744981) (lf 97867541135396) (lf 1744981) (lf 1744981)) (lf 141303419363537)) (node (node (lf 1946378259) (lf 954876381639639118) (lf 1946378259) (lf 1946378259)) (node (lf 34638576115755) (lf 9371900858127027437632) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 1153049060304551992) (lf 1728667) (lf 1728667)) (lf 8523833403))) (node (node (node (lf 10000375941) (lf 3522845) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 98967589650460) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 140748226887688) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15503777959)) (node (node (lf 1946263557) (lf 3440975) (lf 1946263557) (lf 1946263557)) (node (lf 8707655931444491223180) (lf 11544100904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100948774286038799349235726) (lf 747687708834709540) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298240007368015970476)) (node (node (lf 117110136283269) (lf 13087473688) (lf 117110136283269) (lf 117110136283269)) (node (lf 11363716796102272647188) (lf 7600959377255090946100) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 680007) (lf 1153018272770555942) (lf 680007) (lf 680007)) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (node (lf 1432213954964701214) (lf 13422559304) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 16980353237) (lf 17181818990) (lf 16980353237) (lf 16980353237)) (lf 1711436585663037532))) (node (node (node (lf 10134610055) (lf 3309863) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 918844280247222300) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1153022668803866632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080992019110461608)) (node (node (lf 43432789794823) (lf 3539297) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071953479747289230) (lf 9298077839840896450600) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436465229) (lf 11812470832) (lf 5436465229) (lf 5436465229)) (lf 140203907735759)) (node (node (lf 1253527) (lf 107213658783784) (lf 1253527) (lf 1253527)) (node (lf 1098979476296204436) (lf 1135006070466150452) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023647) (lf 7231952435987167510576) (lf 2023647) (lf 2023647)) (lf 68727329169461)) (node (node (lf 12886220952) (lf 86871619387416) (lf 12886220952) (lf 12886220952)) (node (lf 1153027619828400288) (lf 131955220676686) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 106994141370981130044981282) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 105563317338136) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 140752454778892) (lf 117111747289221) (lf 117111747289221)) (lf 7047258149)) (node (node (lf 110511187370117) (lf 3506491) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118009301034107016) (lf 92369580261406) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 42336231399437) (lf 936836692953399310) (lf 42336231399437) (lf 42336231399437)) (lf 9224444023324234301610)) (node (node (lf 1225023082331209736) (lf 3457393) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1080969475564863656) (lf 954862088592457780) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912791199944) (lf 140753058922600) (lf 114912791199944) (lf 114912791199944)) (lf 62129722499121)) (node (node (lf 101715631349897) (lf 12483584058) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526453) (lf 138550948364346) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 1153022671622438962) (lf 614427) (lf 614427)) (lf 8523800679))) (node (node (node (lf 2483101701) (lf 3178773) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 139648178307096) (lf 11342766215) (lf 11342766215)) (node (lf 13893165191) (lf 2097247) (lf 13893165191) (lf 13893165191)) (lf 9003074085041038983332)) (node (node (lf 10403029131) (lf 3293509) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 109961766567966) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 101165002326036) (lf 130305886822541) (lf 130305886822541)) (lf 132507057823949)) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 1144030865128407124) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 8560118002699601379364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 10671579283) (lf 1080980466318344259) (lf 10671579283) (lf 10671579283)) (node (lf 11585104749883086422042) (lf 9372026958916594040896) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956932425629850) (lf 2097214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980598971))) (node (node (node (lf 13221666949) (lf 3473695) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061861) (lf 113261241024540) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 8560027915313891016712) (lf 110514274869385) (lf 110514274869385)) (lf 62129453998121)) (node (node (lf 112711552835717) (lf 3424597) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879669927) (lf 8855274917277769089064) (lf 11879669927) (lf 11879669927)) (node (lf 114912858267791) (lf 90170691403812) (lf 114912858267791) (lf 114912858267791)) (lf 62129856897103)) (node (node (lf 7822230218758660702340) (lf 286748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025331) (lf 8855355988668131672116) (lf 134702591025331) (lf 134702591025331)) (node (lf 974919) (lf 17181229094) (lf 974919) (lf 974919)) (lf 111830139851395719213236274)) (node (node (lf 10551960982613777367054) (lf 17046986878) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028280) (lf 8855365009061525962828) (lf 175926223028280) (lf 175926223028280)) (node (lf 1040479) (lf 1153051260133146692) (lf 1040479) (lf 1040479)) (lf 9445872513900345131228))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 927853678659469340) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 17180983304) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080992018976014504)) (node (node (lf 13892706439) (lf 3260771) (lf 13892706439) (lf 13892706439)) (node (lf 1450033) (lf 954855486422417448) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 1044931881311469616) (lf 6510223439) (lf 6510223439)) (lf 17114718443)) (node (node (lf 1302679) (lf 116559775957059) (lf 1302679) (lf 1302679)) (node (lf 16577405095) (lf 139650057355316) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002143725928598) (lf 11811668016) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13724904574675183108148)) (node (node (lf 352291) (lf 92369177608216) (lf 352291) (lf 352291)) (node (lf 614467) (lf 1135023662652194900) (lf 614467) (lf 614467)) (lf 1876163) (lf 9445881521099734106334)))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 109961363914776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 17181696160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7852564549)) (node (node (lf 900803497552822404) (lf 3350935) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1342130965958639626) (lf 11544018974) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928820162573) (lf 17181032462) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930637)) (node (node (lf 10134659219) (lf 3178869) (lf 10134659219) (lf 10134659219)) (node (lf 11289920812058490978322) (lf 954865387127341114) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 131955422757064) (lf 7674593222366639472676) (lf 131955422757064) (lf 131955422757064)) (lf 13577312604388730732592)) (node (node (lf 6789122479188201341064) (lf 918839882200645667) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 7822320312737077985344) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 1153055656971763762) (lf 1810635) (lf 1810635)) (lf 2089207))) (node (node (node (lf 4630618117) (lf 3408153) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 954849988058529820) (lf 15503515783) (lf 15503515783)) (node (lf 57729259987013) (lf 76974940848136) (lf 57729259987013) (lf 57729259987013)) (lf 7449927719)) (node (node (lf 11476787339) (lf 3244363) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 116558836432926) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 127553281785876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057627309)) (node (node (lf 83418980732527781374738436) (lf 3473791) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64324987412517) (lf 17047060606) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 17181212708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419314385)) (node (node (lf 12550627467) (lf 1144030864524427348) (lf 12550627467) (lf 12550627467)) (node (lf 137451504222362) (lf 918844281589432392) (lf 137451504222362) (lf 137451504222362)) (node (lf 8389402717) (lf 129756331606096) (lf 8389402717) (lf 8389402717)) (lf 16846315707))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999397) (lf 864790088797028380) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 8560036922513145774088) (lf 128107132035269) (lf 128107132035269)) (lf 132506789404873)) (node (node (lf 112161729912970) (lf 3391835) (lf 112161729912970) (lf 112161729912970)) (node (lf 16040468647) (lf 8855301938875533361192) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297862) (lf 828753601639153702) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13503584177088541573222)) (node (node (lf 1677910035) (lf 954849988058570782) (lf 1677910035) (lf 1677910035)) (node (lf 101716973625493) (lf 8855364995867386429492) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827033) (lf 7674638261661448142890) (lf 1827033) (lf 1827033)) (lf 16846315699)) (node (node (lf 999887088878043286) (lf 756688302966538264) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115288670369) (lf 13690994764) (lf 106115288670369) (lf 106115288670369)) (lf 1826975) (lf 1139548161054703836))) (node (node (node (lf 4899020807) (lf 3211569) (lf 4899020807) (lf 4899020807)) (node (lf 97318121808009) (lf 1080977167783411740) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167996939) (lf 10738565132) (lf 5167996939) (lf 5167996939)) (lf 7449960523)) (node (node (lf 3288457229) (lf 3228009) (lf 3288457229) (lf 3288457229)) (node (lf 7583834161) (lf 9371900844932887904296) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 1044936279357980728) (lf 62128917192781) (lf 62128917192781)) (lf 16040911055)) (node (node (lf 31337759285257) (lf 1597612) (lf 31337759285257) (lf 31337759285257)) (node (lf 135252279705750) (lf 105565599039546) (lf 135252279705750) (lf 135252279705750)) (node (lf 5973385241) (lf 130853695766576) (lf 5973385241) (lf 5973385241)) (lf 139104664461525)) (node (node (lf 1400995) (lf 918828892184739864) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (lf 1892547) (lf 1148555360443678942)))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 8855364980474223640600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6912811079) (lf 140752454991910) (lf 6912811079) (lf 6912811079)) (lf 15638241477)) (node (node (lf 900812294652502148) (lf 3473729) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11611234443) (lf 9297969747952281223198) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 87970862841876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13429788191944845590604)) (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (node (lf 16308936883) (lf 13423181896) (lf 16308936883) (lf 16308936883)) (node (lf 1745107) (lf 96768029491236) (lf 1745107) (lf 1745107)) (lf 132507192107185)) (node (node (lf 7969822190145161576584) (lf 13087801408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973658265) (lf 7822347334334842257472) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056415) (lf 127555697705016) (lf 2056415) (lf 2056415)) (lf 8389615731))) (node (node (node (lf 9463472261) (lf 3391773) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 927833887449874460) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 792721504474628104) (lf 57729796874249) (lf 57729796874249)) (lf 15638257831)) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 131951999451166) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028331806795) (lf 17181081620) (lf 61028331806795) (lf 61028331806795)) (lf 139104127393965)) (node (node (lf 117110136283283) (lf 1597475) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864341) (lf 9297996781644673400884) (lf 64325255864341) (lf 64325255864341)) (node (lf 729171) (lf 6789194543922755797030) (lf 729171) (lf 729171)) (lf 9445818464107210014896)) (node (node (lf 1279072873654468628) (lf 1597536) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 69823350956091) (lf 8855392028460266979400) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369933) (lf 130857453863016) (lf 8389369933) (lf 8389369933)) (lf 1711436586065756268))) (node (node (node (lf 9597689991) (lf 3162407) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 12482723868) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 8560081958509419560968) (lf 128107668971721) (lf 128107668971721)) (lf 132506789388457)) (node (node (lf 2080497671) (lf 3440993) (lf 2080497671) (lf 2080497671)) (node (lf 16040419471) (lf 109962437656616) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 140748629737510) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194347)) (node (node (lf 2080563207) (lf 10603749406) (lf 2080563207) (lf 2080563207)) (node (lf 828761849185206420) (lf 8855392017465150701620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728711) (lf 1153035865225297962) (lf 1728711) (lf 1728711)) (lf 68727329415221)) (node (node (lf 106113677910169) (lf 10200776728) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115221553312) (lf 8855392031758801862734) (lf 106115221553312) (lf 106115221553312)) (lf 1585320401457348688) (lf 14093884496544902529118))) (node (node (node (lf 4899151881) (lf 3227955) (lf 4899151881) (lf 4899151881)) (node (lf 128104447385737) (lf 1080980466318344220) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 101164465455116) (lf 13893214411) (lf 13893214411)) (lf 16846266603)) (node (node (lf 5436219407) (lf 3195245) (lf 5436219407) (lf 5436219407)) (node (lf 16174686381) (lf 131952670539816) (lf 16174686381) (lf 16174686381)) (node (lf 6510223433) (lf 13959954512) (lf 6510223433) (lf 6510223433)) (lf 62129856946281)) (node (node (lf 10330573028832560988168) (lf 107214464090164) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1515577) (lf 954865382027067450) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 1044931877553029168) (lf 14564368585) (lf 14564368585)) (lf 1135041812513980628)) (node (node (lf 10773348921001831055364) (lf 11543969816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681115941660810297348) (lf 16107044960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925283) (lf 141304224686273))))))
set_option maxRecDepth 524288 in
private def p33793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76a798c5d71dce3a640d780289df315e427f85da9d9f16e476748499132228449988e51092238c77c81ca9e5f3b3c0ac88e70396214e45288529e5b33d4681833d19993cae2d687d29e5316e42bd8ecf1e4f05f4792c8df1073247441c4f2392663ada790c7af0fa53c7e44c88a11266239442488e30396162c2ee4ea99d5224c248cc91b12313c2e1df8f0a9e3b175c6f34f0b8b9e16e47854e9b8bae3a6a774cee910913c6e3d987b10c0d3c6629187b10eb13c5e2ea87b50fed3c5628f85c50a713c4e28f85389e23100c29a4f0f8a3e14d2786c8e511c53c2e2bd8ee10bb93c260d581be9e0f06fc782cead106d3a860d281591d42072a41ac83502f9027e0ac8eca813b0274006809e9e0717543f84f0190923bfe4998efd91320f42738c6390c3639c277dc0d70192320a77cc5450bb93bde45288e69deb1bbc37a86069de70b741d84ef18dd21fba75ac5191d691e1e30e87869ddf0c6c1d84eed8f461f02775c31b07691b8636e86e10c0d3b8e2e78ee29dd324cc46d4eb78b9e3ada773c5d71dcb05bc0eb4ee38bba236c4998eb7909224c475b49258b9e249275cc5c31d713b861e788e311ca228276fc8db1dbb24cc4984ebf8a321d6c75f4edb86360dda76cc5c90d661f52769c5d71da53b5e46d8de29dab0aa43034ed382de379a75cc3c11d713b4611a837c9d9f15ec2ee4ebb8fc224c44998899079d24962db8ea31d7624942a1892711ba1772766c92712493b2e2e883bd035a072a467c929119e14ba764c8dd1bc53b1e46888e5125a1f02762c7c11c0a378a467c91d119d3b0e2de8ec18a3215cc75fc52f1d7b38346f14ebb8b9e1e7475187e1124a249c49a4eb98b9e1e747518925124e212c49a8eb78396154c3f04eb58a5e233c48e8841037d3ace3e085dd1c0b38144924eb181c60432428c8e510a13abe70381be9d5b249c41f4eab90923aa649988989d4f059c752c79706ed3a8e3ce87c09d4306fc74fc8491d3b24cc41e4e9b82c6379a74cc1b103ad07fe01e81fe9d2f171420185368c8b191c322856e9d2b1ed4749c7970fe117fe2fd85ff023e0caa748c2a10c0d20ee41d88549d1f1874333400583d60c4c00282029d1b07ac1d3868081b7188c3e940d781ae003c06d4e8b8e62186c31f826d0ccd0d560fc83549d1318a43c04e878cf23a121aac11b06aa38f2742c0a9052d3a0e7228854915f23644574e8190be215234fc6750d3d39fe31d86069cfb10ac0144e7b814a032a73cc3ed0a520ffa73bc57f0add39d630d86669ce7013c29981509ce31c6433448f7923623da737c1b7036a00a2736c86f10c60892404c8090015088e0f68637044539ae114828c9cd306d41da480d901a002a733c91b120139961f686170a52100243ec57f0a7120ee48f887c903705fc40d883a9cc721fc48d886e8fb3179c47e891f11d11f463e885990fb13986035856e88330fc420c469b8d360be4719ce3311fd2046052829710de204443f8316901719d40f7880a90d721ac48f88a69c67248443b480b814a1264405490583e638ca405c69d11fa202c435829690332064482485f923e217a14cc0a5093238bc14c4e5f83e60144316821c9cbb18e43334e5b91fa1a72431c81110c523c62f3881911e113561f9806b09aa190421946818cea0a5233fc6c10cfe1a042d74e5985f2395e42f891f10e939563038029046e181c01487991ca705c41bd4e5190c221b6490886c9c9f21f448f89169c9b04541894e4b9c8a2082724c3f100a218b420a4e4787e201443168416906707b41114815827220544194e45923e21aa25dc55d06f512d625d85970969390e0658903104b23644124e41904638fe48d88aa9c7b1d4c1954e3b83e60144316821a9c73240442cc91b10b138de30a8039040538d634680bd055938ce31587530656004410f4e319042229c0658135080123b640888ed0bcd38be34e86c990d6247c47e46c78d8e17ac364422583de016c1124e2d92662122715c6250f9d38a63a983530f09389e7138e291772139c5de4e2989f613c45da4e278a0213d42758bce9c4b280403f8b4888e3015c2384e23958e193c58f4e21851a0a1470fc6210cc9387605e85ae916b1d4c30e877e8cdf244445a466d8cde17a43364c4f848e08ec6274e1b81620ac40684e1988b611342b74e178d0a1bea70ac7b90f6e181a709cdf103ba1a1e0d8802888e318d4113446b88e2156423546858d0e1a142d74e118b060672707c583033d383646e88cd924e2332705c5bd0a5a06f4467891d108138262dc81bd0bb6381e41f8e05924e237224ec475093915362a9854d0fc1380e2e9842708fe141426c4e018f5e37fe14e83b689bb109c26e4dfd8f6a1fca5b3c7af0fad2d562c1851f0806171429b814516222d545b386bf0a0a37ee23f84b09bf317543cb87b50fee0b7c1db47578f6a1d5c1954df798a6316c1258c5e906b212449988349beb1f8442888e512710ece3cc8606834306ac1d54197834215740cb43b1876616b41d84df38c6619e436c4df182d206bc0ee4def8c3a19926f6c6a70d72181a6f5c2f709f603240854de98d521aec3034de78366075a6f2c9871306181a6dec7050e0236f26f1c5cb0ae616cc2ee4de18b6a13e424e4ddf8b96140c2bd85e09bbb16d42e584f91bb715ec2ec4dd9815e02cc2d74dd783d607fa6eac04701a5) (ReplayFast.packedGroup 6 0x15ba7f4c1c90b1e131a6edc57b0b9605fc7928dda9fcf11fc25b481b9036239a7f2c2350c913f8e01f80949fc317d433345358a3e1ddc29a46a18d423d2a7efc5d3084e15ba695c33f068234aa7eec88d10953f6e0b783769fb31d9c6bc48cf8ece233a7ebc1671c21399e34e88ab9cce22aa7d9c5c31e113c1e3b38f069f0b24b4461c8e51185233e28c85c3119d3dd60d281be9e7718843344f0b8f3a170c3e04eb38b963aca467c7c1026a233a767c5cb1d9d3c1e2e180e68bbb172c2ee4ef79e0e05e275bc5ab0d1d238e1c981451eb103960728b308e9b17440ac81ca8aaf16f40978f0881cb03942ab8b1b158e1d3459948a389d239323a6cf750b960bcc1ea89ff11463bdc76740e58e9a155c58d80e50ab615c42c18b310f52175456385cb0b722ccc17985dd11c6239448987f7163e388c36584fd0e2920fe0f98eb681cb2c6c07285570e9a2cc43d485d5158e172c2dc8f0b06fe0e044bb897316662c6458982f302ce1e5c7d988dd11c6249c472883f1142244c78483d102460ef40ce87f706f62a5c36586f905c208cc5938e1309da023c71187149e1716e42e58f848e9b2c6c0728ac70e9a3c2a77fc1231e2524c6091819a8e9b2cc42ab8b1b01ca2b1c79d858116322cdc2e587a7077e1d342a185730fc22cac49882f31dfd1eb63d687ab0c0d3cee58d80e51e753f3e2cd85ad0fad22ce48e88b29de33c940bc48118d960b922abcb1b01ca2b1c7e785570ab620443d487f91de13f5675a83cc914b239c7848847914a211a7e9c1791e0a3c22408c57110222cc27e8c1e71dc93f3e5638b1b1f9e03947a98f0b96623dd458c89ff1e162cda7e7cb1b01ca3d4c79dcf3b158d137637584dc9e772cc458c8b370f4e0efc3a685430ae63aec59683811e762c4a7e6c7f90f523ec27e5c9330b9e24c43f04f918baa3e427d8c5d51de1204658c8b370e9b06ac2dc85cb0f4e0efc2ee88db11ba238c499892711ca222c498883f11420eac1d687e10fc63c240e08fb103e204543a68679102121fe48d887e9f9316e43d38fc783560f0c771cee31f8b15146fac5431be93f0e3d487f91f793f063d48e938baa3a4a0ebc5d703ad3efe2c08f3a9f7b175c74944dd8bae03c426e452d8a3214b27ddc0c909f2321a7dbc12d1f360f527bac38713fd3ad6756889a905322cc48e88289c9b10742234ce3918a209a645c2f307a125d6026814a87a704d40df40e7826a3ad2072cb311eea2c6c2e881c70f5e0e94563897112ea3edc59982f307a62c4c7dd85d50f2e0c6c7c687f70762078c4ff86f905be0b4c671838702b23ca45938c8b1c9a049409580e501ce2204409c00b11b2204a7ddc1c7166e20147dcc3c103ca341a1e9c2f30b7217443d7838107a60f5459b88a10baa23943cb88e30fee177c37c84ed164d3ede7db8b371f271ebc7c94fb78b723dd458d81a50ba2071c56383c110923ec45898fb513fe0c6c1c981e507620dcc17882cf19d10f4e1e085d10b72069442482f107a53ed62dc81a51e5f17447974fb38bba378c2b88b2d1e771dec79d4fb187020f3a7d7c15902f914e628f85c70a713eb61e083ce9d2b175474a4fab8a32048c2974fa991ba249c41f81c09f4f059c7074fa582ce15ba7d1c1670331234647288d0905b229441648c5926623124fac7af1dd5060603e808113e905e60c0854502f13e4e2ea8f929f4316442c481be9f3f142c25a4f9d867206fa7cdc17d1f3320e444e4f9789de16e42e584751f2a209c41589331222231447084c70a82176a788c51f1e213e5606484e702153a5e28f8e969f271fe47c8c6e90fe5243e488890e9f1f172435987ce9f0f17243e74f759f0e3dd454b4f8d86363df229ac4090a6921f628f85c70ef621f27c3cf87166d3e2e0b78de69f0f2c6c7c38a969f13068c0df4f878b9e1ebc0d983b506362cc42dc8ac716260e047c2c2f107aa228447288e30bbe378c77c84e10a0613bc27c8b2d163e2ccc5938b230b8e100c3598dfa9bcf175c0f38de69e7b15dc79e4f3b8a3e171c79d4df79a8a09846fb4f8391c6239445083d49f030bc41ea4f7f825e06fa7bec3931d4d3dee28f8f3a9d570ef40ac83cf1d563b2a7bccecd11353dde2e1812d1e6a3c140be4f7583663dce6fc8f6e9ee30f0c6fac5cf1be93aee2e78eba827f051c09f80289edf175c0b781b303b93db60d58f349ed715ac2b483769ed3171c3eb4f678ffe3d9618283e09ec71e5c2ea8e950f6a3d7c3fb4f61827a00a21b2c36706d20d927afc6e9100d3b7e2e585b70f3a3b7a1bac2cf06e70dcc2b683749ebb2114472892c9eb71ff41f14df59bea072a3f8c7970fe13d660b3858103351fc62ea87fb0fe13d5e2cc859b07693d5675583d29d533aa41e84f538dd217543cb87a90fed3d4609181be9dcb166c2ca8ee49e9f1e8c7634f31872e3cc2446c92711193d363778f4a91a702b401445559266234c2aa4f4b8f221e5430345398b0214e27a4c8a511453d1e49b88c9922223227a2cde11e87163c0e047f18f521fc27a0c1230eb60d8a79fc2f707a93cf6097817c9dbf1f8476f85dc9e77051429c4ed59c2a3b5279cc33f02f517662bc84fd0bb13b561da83b7064e3b5279bc63f0cd13cd609681be91df22242f3890b11dd3cce03f817a9d6f188410c4e9d834a1e741e181bf1d3a3ada798c19b033e01042eb8f3100be)) (q (ReplayFast.packedGroup 6 0x13fc58e50dd87ea16ba86dc62b0efd0c361ca830d07c1436637487f49bfb1ff43748dfca1af020408650d591ce20b408650d38b66176a868c7671dd936c61fc8db0a19f1be43fa50cd8ada0772865c233005143262ae855b1db527d60d989f492eb0c6c4fa836306c204644ba50c7835a0f0c3d38ee2a18b0c04330c229050d022e146808b012200a232dc65b0cc2181a861c2cf07c1430618d87b5076942fe170837aa17b202441080caa0db038c83684c8a1770aa41db50b981c6042282fc0e3039135b618083e0965306b482f49fb84a235b24fcc9fb13f215ec59449fb8aee15cc4fd46f391622172376c6f30dda181a85bc625082942d60d281caa16710cc2b750b1826a32fa857c7a30b2542b63b38135197941de83b81c8a15714a422450a98392154c3ef50a78bea1e02852ce070bb9428e78685dc8ea31d443c050a1815a034284fc167033d427621384d69faf024c1cc8fd6a137237480bcead1d9a405a84cc58d093d425e49690959e1a177a350c6ad0d41424e23a8592a123202447e508f8ada066a846c0e30399422e20e8f34a047408c297508983ba421e07480ed0051421606e902b8a0e11fc8155057a0ae1f5a6fdc5071bf5396e2f38e5aa10719cc2c950818d96411283fc3270eb141f62ac856b033941ee40b800a916b0d7c45a8366a0f3232447050778aa2131a83ac4e51e693fbe17a8feea0e715842d750718da241be26584c90aa241b62c781c8a0d7109c28950699dba23143ce86d10fbe153c26550678cfa1b12832c063050d418e2b484dea0c31b2c3ef505f87861d3282ec04b082921360ac80e302f620e4426505b9166110a82cc5bb02621d9c2974ea582de3a9282bc5a90971415606084b8a0a71e5c3fb505181ba0772827c49f117e210a826c05f012d412e04b904980320522823c8c9109d3eae3ad8faaa08b1e743ef504387223ffa820c045007e12d281fc793063e1d6281ec58d0fbd40ee2c887e0a0730a9c1db50378ce2182c32a869d118223d281ac1b303b940ce0208096a027007c0a448c782d6404a426c84d118e24ca77fc75b1dfd134e34284d3090d40c620e84c6a05f194c45e88f49c1305c4704502d82b206940e4502b8dd6136a706ce0d0a5540a62dc85dd034a409e46d8e2d0391409674f81c8a047233446e85dca04314b4466901f91ba176a80ec1690051406e3ce87e0a03316ac26f50179f421f0280ac77b0a79404e18e8120a02318a420a500f88fe135a806c6cb01ba1e2620e84ca8f071e242f68782a017163c263500982d20482803c31d0051401630f8414a007170c776500184520baa7ffc22906f5394e1178e529ffb201c74a482f901220ba7fdc0510c5a087a7fcc7a91e053fa671688db0bc13ede3d487ee9e6b11d42624f299d5a23fa78fc5b91fe93be618d83729d8b126c2c687c29d83013c20a4ea184520dca250c4a10b5d3a7621384669d0b048c78a4e378082011429b4e3182e201942b74e13824614ea705c04d0a7538260b58028989f0fb471849338b9a3fa2493c3831f6d0a66309829881cf16f407349218b6e3b1248fc5c31d3924762e58f289237172c78f49158ba23a82424c5cb109124462eb8e12921b1464705490b8b963822483c5b31d8123fe2e18f3491f7172c77c41ff8c3207fa475c1ed1d0923a61228c4e88e30934238468183de1a02472c1eb1c6d07362e881cc844307b411045e18b96178218cc1f106310c5e0f88316862b07c418a431383e20c4a14bc1ef052d0a4e0f78292852b07bc14a429b83de0a6a1fec3ed07f90ffe1f683fe87f70fb41fd440187da10020fec1eb03f9080e0f58202898f1734263452f8a3214ba295c5190a5514c628c85308bbf172c2ef47e18b9e1f820e4c5d10391073e2e881ce8fc7173c3f147df8b9e1f7a3f3c5cf0fcd13362e684cc8997173426544c58b9a1312264c5cd099108060f58200908b2394422480f9236203a45ec92111792036490880c9153248445448579242215a460c92111fd22fe48888c0905724444154885923a221245cc9271171225e49388be9107249c441474f92661d3a2c9c9330b25222e499888a902f225c40b48d9912e243246bc89711f522c644b88b09177236445d481d91b22072444c90b111120c648588308bcf247c2f34809923e202246ac91f120d1d3e48a874e8bcf23a42f348bd91d6179a2c9c8d50b2522e646b859288fb22e423e48bb917611f245bc8b708f9205e45e847c8017205c005480f901e002a7b8c7a7035a3dc27fbc635044f07b411345d98b9617620e5c5d103953fd62bd85db8b96176a788c57f0b8a3c423f2c5cf0fc914d62e3853489bb142426e4e998bae3a62732c03b1cc93a1e0f78e869c5318ac7144e3d83f238f2482c353120937f62ea8dfc8eaf07e43ab421f83e6087a10ec1f30439105e1f884168eb3148c3ac41218a4a048210cc1f30431086e0f9821a842f07cc10b453d8a3e14f229bc51f0a6d14ee28f853a890f0fd4243441587e2105226cc5d309b110ce1f98432855b07dc15644db8ba6136a26bc5d309ad137e2e984de8fef17543fb47ef8baa1fba3f9c5d50fe50cae0fc832a83b7175c0ed41d58bae07520ecc5d703b11fd62ea87f49e331e4478c4e3583ee38d26f8c5d71be13fce0b081989fe303ac0144fef8182043a7f6c16f03bb175c0ee4feb8852) (ReplayFast.packedGroup 6 0x306660c8c271846094c60d4c1d867634d260ccc1d184a095c60c4c1d849e097460e51e986c214cc1af51e7805e375a8f2c61523c2478e71c869ca2b718cc307915b23c300d46eb51df88b239222f1c5e30bca1a728eec8b1103d476e0528296923b04b41c2891ca3b3107427484c6a30b13b42644da581e23dba5e4c57917912f3e01f9184977b2ef45dc84e9179d2ed627b84ed09fa2ed25dec4e509e62ef2660ccc11a720cec6d246e38dc610b426b51d78b8a11fc28386af23ab103425851d388ba187c0228416a173139c85c51d18af213a42ed40b5823202d401451798af245e28e7c5790bc147362a085510bb63ba40e551cb89da1b4449c87df0a86153c2ed9079098924e649b893911923c3426285410bb53b862dc8ee10bb94726022861f08ba10528e3c6830c4e0adc36251c5856a012406c51c3856e46428e0c90f11c1314e2b4855b18a5466631286290fa1314e2898466989710e45dc4c499896094c123825f1891312e62582590482314a625d199189546fe31583590f0946f621a83fca377172435c87d4a373311466e823f19a1388e7118b32a36f010404d4d6d873635b28dac241048e347a8d9c7191ce946c60c48094a35f189c10d51ad873646ae18383e0a3530e9c6ae51a7905a239a8d2c1df03ad27e62b989f8a347032408742198c560862715c5c70eee38ac78751a1906e467e75681ba81cf06ac073519d9d5a407a8cdc08d010e00a28ccc24d1a25465e8728f6ca32b37640ec80d0a3273c3c0a851918c4e08620e2c04702a106ee0dd858b0389286e27c850314351f3e2e386ad0eee1f3a8c7c4c9231b161c2ed518b8b6a176a8c4c5b509ee176a8c3c04b230b02b40694f4591ba225c75685b91e89460e05880d2a303143c8bfc74709a21cfa8bec04d0a7945ee02680510a6d45e62db85daa2ef188c3c0516d9e1e45b478951759bd21f528b9c1b303c145c63c086290a6d45be7898f0f023645b60278148a2d716642cd83b6a2d30a7416251678f5a1d428b2c0c909ea04228b1c5150d0e144a74bc5ab03b91a1e2bf8e9683b3011c025853682db454c0ed81d902da1a1a8b0cf4b0fe9457e78d8f4d9e063d343f9512589fe44928aec57b0bb9456e32a88d710b939ae3d38e6aa2b306cc0ec51578ffe3b628aacfdd0755454e0d7816903ad45463b38906a04716cc811514f8de60ff2804c1af201145360ac9108a2970a7416451498b92451e35f87d48717031c1c5514591ba3b3a8a1c4d10a25450601f80d29e873d0c24f513f8d6a1f5289ec29d076144ee2d487f2a27304b464e5137825e327280ec16d203944d6374873ea2671ad43e8512f8d2e44ba898c0c90b820702897c7a30f85213620e884c9d8f3b1c297512d855a0b7c3d987f6a0b321644114f4f8aee16ec3b38f4f20b144ae35a82cca25318ac10f51278d6a0b1241ac159106a1d32892c07f1bb5213603f884ca24716242ee445188be11442b751218c7a18ec2b7511fa23a284e2b985770aea284a88eca250af62fb287bc61d21ed446e0f781fea23337246ca83371a6d445688a8d029cd739ac2ed4f279e4e377288bc0a90525445667983371999444e02382cca2230c1c166510f854a181a886c1ab0b860702885c5030bbd3dd62dc8f749f4f024c1cc8fa680f301e45965109825a2472880c7790fa13f2e40c869c8d9319d4308869d0d920a5a7ddc1ab03813afe18d8f5680f301e44ff4e6b9f96236a608c845111d27e677490d280f339ac6088a53163601e4598812f13f216f475f8fba9d933ab476441538b921acc258414d82a600440a64fbb861a3eec8808ac69f770dfc1f087d10e6a1acc06b8fbb1645441e27c80c91215440e097891c80f301e459950fd81e2380a87ac07d1ded39ae5298b1b13fe2cd44fc8b311bc6438c73550eb9d5a3eca870c5bd21c2378a608c079163630443ff8b3298232c6c4fc8a53182227fa735d0f511b930465988b351bc6237487a81c703c1221e1ca8d6c8d9b1fc459b44a185ea35ea03ccb2d13fe01e4598448f860239aa1c5c0c901860ff4458800a80f3294c09789f90b7a378c46e88cd0a5a0fb4297875b1d5a2c6c87587f10d9a440c2eb8b370a0601e41c58b131eda06fc0e28b19034603243d783b516460c942e4814d0fae30442508cb4871725c42de812f1bc62374466852f0a5a185c46f88391d5a236c2e58b1b065a43c458c81ab037a031c064838b02f6154c0ab815b091d0e2e03e807f07160ff4454888680f31fc459b89711bc6237c41c88dd1d5a236c2e5812f123a05e42a9815702b601e487e8b190f5e06cc87883b5064a0534657510580920342881c37f072a2b1c5989101825e378c46f883921ff01f40bc46cd94a62cc409785bd1bc6237475690fe891f0fb476e85bd0a3206ac3d381bd0b261f7c01b80a7091e1b3287fcf75152d22de47688b6a1fb3b742de851903561e9c0de85930fbe032406186cd8da21b3483d50f78c361f42875c9f914a643ac87b8b2ca1f711fc87cc0f109bd43de5988b1b1bc6237459a89ff21eb2334756812f20b23ecc54b8b1321e72c64878c38f1ede0c6c1b982db076143be3ce88cea1db179c45350eb94a62cb44ff90e3166143a609785bd1d5d439e7d990e59c0e3b3a871c12f0b7a3b3c870c8dd1d5a3dd2757ceaf1d9d437e3cb90d89fc7018c7f14b1d89f2))) (q (q (ReplayFast.packedGroup 6 0x8441624e7d87e639f299ac62505894cce1c882291df14cc61c88e52a62f1eb498b532f840a0bec8f582c50542196a996c2f716014cae17d8b1aa5530bec9544d9185f63642994c6630e813b1e0988ec6a64f186c332532581ba0b8a991c7d7207e37a26c8c2291b2149ee1b3862324f51a863d487f90d423f32990c7790ee63bd298fcf031ebe1fda98ec7771e251aee3bb86bb0fad4c6e3bb86ad0fad4c66228866aa62f1f543e987711bd14c5623a88c50b26151c79a53138be2180c3c04171803208bc0b88e3d06f94c4602492c4a14f17a4853530f8bde18043c0530d8bde17dc333530b8bde17dc3325309872e0f7a983c665050d4c1613b9240a607059c1bd530186f60dcc3c9832aa5ff0d5c97ec04d04394bee231866ca5f308141b352f782360caa97ac7990f2637a2215c42b0a954bce0f981f705854bc617a8d64a5df0a3c142863f1bdd44461029110a00b115c80252ed85ea2bda975c11b07694ba61ca92e786020f7a972c62704394b8e2ad855d06ed4b8607184c6a5bf017c04a52418c560aec92052dd84524b6e1b9837b02d60caa961c2b1259517ee2fd92c2a5b31e5c3fa52d784520b8a96ac75325451b0631186250a7917ee2f685fb0d814b4e17e83dea15f174485752b585464ad2968c4e523154b3e313821ea59b122c2c952cb81620352964c2a3076d4b1e34882c8a58b18ac10e52c38c461dfa960c75b257f0c441b152bd885e137a95dc29d05d120463ef829d0452204295cc5d3084e152a95bc29d05c94ad61178028a56702dc17552b181de00a2957ce051dd9419618583e0977b083c16646a58d4a181a25dc55b0975025e5de820520ca025a956c6e10ffa4362955c38f060a0f7a865c2eb21960ba2954c20523d5437e3fe90de8d431a843ea506b88da41ac23552a78392037426f52a580c60262706c4f307f238342ed52a38c561e02950c3b106d20b9294fc6f90fee16a494ec4db09be109c28b4e1d8baa1ed470e83b6a5370fdc29e529983e60d7a247c395091d4a5e04882090509022e0fb830104520aa4153865b01153c967d78f2522b93ffe2ad855d1ffd4a5671b81989ef33de41e8529385e22b1a948cf7907a942663e1858921314a3e195837c8f7f1a5c3df524f877a493a6d5c6e905d536461c882050509356e6d58d5b074e3642946c3f30a4215ba7f9c581027a3fca6c4c7370e663622945c2d70fed4a26190812182c20482847c55b211d01be0b2806ea50f07e40fa8378a50b1584291832b06f111be215806e883311bc234861f08314a0e02f803f013142be0d690aea5031e5c93fc16724a70e647ff4e2b8f523c0c7a6855b1c5549460b781daa25f16fc897512d816e44b2490c76712411a0e3419252977b0e6c9284bb5976a2ef28d8c61d1cb9307602091b08e9f0cfc60e451d8a3a1d3a45dc3ef1175205e1f7881688fb0fbc23e4eb9834a3ae220bc629082d49f61358fe2a36718e48d951a582c646928e2c0b1238943261c790c883ff07ac0ff50218ae616cc8104e7782c639da29ac57f0a693c661918f18a4db0c441d782910591438609a90e09dc71e741e08ee290a30eac447888d10a224d4936524f9e020732105c31b041608249274edb8ffa0f8273bc1df1e391b863ca87911e361b843f9454b8a3e39da269ce2d0ba21e8c76581ad0a96164a05cc5af0172134a227c7971db50196032844f086549ee1b3835f0ea61dfa93ccf070b22233a93bc1b30bae1ebc2e485aea4eb11d48ec4ec78ece3b1a939c3f10c0217bc2c085371e1e05143c0525d84ee086a624c5ad0fa923a6624925d11d234641288c56a4e30fc41f9858308d949be17e83e0a4db06b4935c3c324d31f84933c5530395376e03e8ddaa4cb1ebc3ea52638baa14841f98fa58f2e3e92846c3c321194986283815387e20fd40a9525f87e20fd42e486b3097136c62718db0a4bb312462f8d23047e351292dc5b31f523a0a92cc2792485495e78f8e071ed927e64fc81caa4ab05bc1bd525385661b12928c205060e0a3a927c373045e08c47378e150769493610283609d3b142474e47c7853a0b141a983b0882f14cc20b47bf8f7e16243e3524b871e0f7a774c5df1dd20732924c6e50dbe181a923c22906f10ee60fc81f7077111c60f68470a48b018c04a51af809246ba921c6212483012410d520fa41e21ba91fc253158d48f636587408e9b06b43a6523b8c4209fc91cc043043548de0728a52a46b1cc418752338b42167c6ff5231859e0df2917c463013148b6031805f05cd48ae14f82c2a1970a7c865522985420b128f6c7d323da1f5a913c85911c9202e309880aa44b398c18b483b8cea0a5a189c3131076080a911c13b118d4886338869ca43f13046f94eeb8b42167c775521d8082026290dc70705f1486674091faa42f08a41424b978af22e5a90ac5b7218d08de11b8378a42716cc863521185f221e4907c86310653f1e2e187a31f8d483602b91f0a41702a414b520980ae089a903c5d5100948162569142a407174c2eb80ad1845480633c8296a3ff1c1c8fec6330ca947ee02d91f0a3f3016c11051f780b6089a8fac85523e7217c11051f18c6e089a8f7c6ab0c0d47b635a8804a3d70e443304ff780b63fda869c1a50b7206f2575c4ef0a062baa741c57321a5309e2eb81e4984b235c4344c2380be03ca60dce83052d) (ReplayFast.packedGroup 6 0x73e0e781cd0aa2154c2c78591099a3d1c3f350a78c3a429c3354c4f8c261264627544d805a182c24c944b887a0ff2a24c2f71f06442a86dd0db06c5511e2dc85dca0cb1ffc8325445825e2452a21c1ad077a07322a6c3c10a994a9e0aa856b254d4af607792bca8833c6c9bd4fc5835a1e9c7e285e08a9b3b74716854ca31f2314716906ea1af0bc486b4541909e463c46485410995232e2ef85e10b0e232aa1fc5b70bbd411e1e0900b89de402c46d90469fd33fa43a64d898e763622a03c3831d554dce0da9406a39b15cc9b9507f8f2641fa8d8c7212361082e0f9820aa32b147c8ca4c4f806e313a771c5b71dc50a660f78298a0c7418c3fa4ddb870a376a846c3c3035a038c277908d239a4632a1ec4810d1d50ce2db92af26d9418620d854f20c2137a456c5b7115949ae0d68edd1c5a1e9c93552e18ece2e0a823c0e309de50cc2f0858b0b0e15040e6904725c1232e2a288caa877162c2ef48cb81c6232c264506d81c613bc2ef88db0fee38b446286cb20d94e169c288e6a8734db42bc8b1e9e470f04791543789de402a2a6c1cd039e16442a6543589fe473aa19c4ef0bbe402c46d54318e6e1cb425a51238852119a3f2ce2d1dba1f8c3f2859124cd246e1e088991142246c76e8f0d22461532a17c2c925ca0b0aa16c0f90bbd50ae46d85dea8531dc43bb8e54a84f0fd41f884b8a84b1e743e14f399e7205fa8abc7af22ad508e35b91d695bf01fc56f476b922e1daa95ec47f257950862db85b317f13e463fe8f909e4b15ec792500b918a38b407181cf039a154480554198af64db2991c797278a4dea990c7a920a64c8437a93228cbb1974a0c541f840a0d7aa0ec2a105d1506e1bf8376a833195c303446f811211baa0bd3c90ee6505a7efc5831fbd505e30387792791437629090dca82b1e5c78a840d0aba4f1478d541383120a3286dd0db06bd504628185e0972b13bc5ca540f897212d423f8514a48f059c1cc9246a81b021c9a1540b8b6e3a8a7cfc6b31f3d5026359850b0961501e19281209267038c2778932a80b08cc77c529983f24a62a01c08f1c2150060448e1089b711fc26d53ff8d7e1f5a9fec7a30b6e4db4456ce050f8520c641888aca6e716cc295422b88fe4dcc26f406f845601ba9fdc47f0a0e12da9fcc0710339475e182914a8dc7147c2e9847f0a0e1b8c8eb53f789de038c83bc8c51c5a16442c69076a7eb103c29b53f381c641c29f8c09d0cda23a29f6c68706aa3c42958c0eb256141b69f6906ca7df22a447a506d89de41b2837c0e320dd4fb62a884caa7d71be49f253e984220b329f3c081088d4f9623f850521394f8e03f810ca31b213c71688c911b64634263533f89de16d42ed88db1c5a23149f051d7a3ae4cfa9f0c47501c641da8c7c84f1c5a232446d918ea3a31014258505b89d2416c8e853dfa5160dea852c5b9214a434a9eec23300dd10b6216856ea7b7448433350399cde40e401453d98f521fe476c452f825e14ba012c013004a05223e7c1230a791b863d487f90f9e1b8478153d79d764f0e9e183ce882f013c20b53d589fa17829e9c28d050a197c10f4e579cae08829e8c8d910d14f3e29b90111e2541d620e91cf11b6231483a53cda14622829e5c04d042d4f2681f8ded0fad311e6238cd3047e337a944c13b25114f1e2c1814326fd3d467a88f12a78b07e40fa837ca787226c7568fa0a7830b6482951c1a3821c529dfc849079d4ef618d913ca7771dc483f53b9841e0b0a9dbc24524194ed64028d04a7670f2c673465b863e196a9d8c6ed0fed4ebe0fc81f707614eb63b8937a9ed31dec7b44f8f8ff21ea47c7466f8cde23829d5c6250c463c3a9d4cf59274f048c7ba48cb9196214c0e453a5840a45a29d1cf5d0f854e862cc931ea73f1d6c29d4bbfa1ca44325ddcbbb09fa13a45ef4bbb977e13b45dd4ec78b763b1a9cec775207d3cbe2db8f2e9e4b16dc7924fdd9fba0eb29cdc39126f14e661e88eb59d6a07029cbc205053a0a1c39682c4a51306d494453958c7e19aa48bc5e7122d4e4e18883aaa7230ef4770538f8b5a4c7a428c1ad10a1205608a8814a63f1e5c98f538d8efa103429e538b90064e263da9368a70f183c10153859e920f42440c2f707a1205640a8880a70706b4846524f85ee038c927538183b2034a9bfc40b1c6e07648bd80529e033c040e5537d8d2e170c06484fb038242664218847117e24bc84c508b89c6422a9bdcef520a54de611493778f2e0dea9bac37f02463d629b9c55f0b5d4dc637c8b5aa6df201c6834f798f463de43e0521d8466487282dd05b11bd1d463c185a90b321d44206862309614db62db85dca6d7236442e53698dd2414a9b3c6f920a54d964428840a6c7236c46e8ead1d9a07042df859309221f0a9b0c8031a093a2629b8e891e254d7e1e48ffc9d8b16fc762535d9eba07029adc6eb0e7d4d6626a856ea6af170406482f703823ad41ea53558782341a9a9c2f307a9413e064904f22614d4614e916aa69f0b6c163533988ea4ce2215c16508554d36114830305d53fae3cc8feaa697174c21385230f2615ba9a4c2b525954d1e71b819ca68b1e5c78b534382ce0e640ce53358ef21dcc3034f559eaa073270ece49266a1052346c7b51c3a0edc243c68d090d4d06273849ca67f38542d7533d8636493299dc3f708814ce627384c6a66f)) (q (ReplayFast.packedGroup 6 0x18d46125529aa5223ca612c655184a0892a97c8d50db154b62c08f0eaa5700fc8504e79807639e20c3c061030e025279bc26d1e6d482642f9208a9bb18d4a6e525d808649728c8c045216d09d61ac8275232154a642f8470aa4f030416655258d6a4992a27c233289d548e8438910aa433c4c29b93431fae0114808551f870644223f2c3c10fc95476429893b109e2324071951b8da21322a0dc1ab283554661df8ee08de718641ff86f303fd545e1df8d06a2fb01448be513f8ffe44faa8acee70b5a414aa89c1e729e20792a88c5bd025e0ef448a550f872e4dda77ec3c124d63bf2a86c41d09d6132aa85c0c129cd542623991d8aa0f469c86b4f01834a3c041e885531132226c76e8ead1f421f8281fc7ab207d54162e486bf24c9540e097852caa030f047da4f859f0a1f0a297c5bd0a5d46860968383234206ec4208ead1072226c0bc810707a9468608281031f330f547cc8178a27704b48d08178a0c744ec83150b9819220c441390b8a9ff069489854fd802e034aa7dc5bd025e06f2a7cc2f102194d062e080c9268153de2e385ae9dc706947714f5d9eba3c2aa7ac83d1d5a3b7446e94f38fc2150c2ee54f182c640d2a77c0711c2153b60d283c1038220f47168edd216a154c80d54eba6ba3a8a0e1cf5d038553a6046819ca9cf514c2ef53f987aa04341bf93f8a9cb14a43e053a791ba3ab49d34f81870e3e0282bc5c90d7e415aa71c4a9230d538631093da86bb18ac1ae54df83f207d41b9544b8c1a512aa48c1b30f6a0eda2b5c6370cf252422b2c85f1c8a08942f288ea8abf15942ac856b0abe448414084550cd153761138c250ca5338e23a8ce3098d536e2e284030961536607887f70b5216b426f856b03b9535e1f082d725b153561618b1aa9a7454c8434ef19de21772a62cef9298a0ec20bdc0f502f553462898f110a2902be05780d2a99f19d47a180a518354b869708b8ea99b00d4a65c675014a032c9d8ce4b052d148e291832a8937126c37f84409b072a746c0cac30ece2ada6bfcd7f1b061bfc6c04fa59e364ec2720ce410195370e2ea8fa49b7f2ec45d28767168936f64d989870ece272a173c1f503ee0b9a6dccc0516d21d9c5f94db78c7638643364db59b7236f46da86ff1b6d36e66dc8dbf0e16370aa64cda31a6e08f46a752c9995e34ac6d0510184f220fa356c0291cde4b221e9c6ad22010c4e2de83d28013064c0c2856e800b0014437829b00060024189400590b221fc0024f438c2a4782461c5c301925094496884511863d0a79ac8c51dba3cd42a787de86eb0f641ba54c787b6339aa62c2cf07bd530e27b85dea9830e3c1f054bf808602528c5c55b28d93816702918aa97b05bc0ef91a507be076ca3682d50ab60deaa5dc2fd24d952e609690e6a96f1e8c0d054b5836638029e6d3cd07a1428e2a190a2922f0e0c48b876ea9671d6c78554b187924c7a81dc38126a5246e44c891b10923b742a1903a9c1f05940448e0e9f8b3f1493588daa19b43343fb46af8d5e181a82dc579083a416aa57ce37279d52b610886bd058e52ae06680cf005152a60b781d6a94f13948c5903d11b5075e0f381d6a76733ec9d98cf4a94b0be443c886323f539b673688eaa9473274681833f19e9482e33a920aa943124c21d83fc99c333ec1d38ce0a93f1adc25a52198682239271cce390405364e22e948a840348641004d35802e003c04c4d27999a339c11d8cd8995b32b46528d350672349a656cd93195a0cdc65e4d9386820cd46c9549d802e003c04a549b8e06488209cc03b027152663809220a92f00fc70d5495832a119404e549388be19b218bc74b062d21a643488732923089c0038296a91f05bc829948d8b5a0772a45c61f0cd539f62c18e7d0052022423441d5835e0752a44c0f127c3079c9284831918a38b40d293e0827304e441884009a8f08fc1288d46a90f016404254859a6e32fc19a8d94a90731bc21e8db2a90318743c04485890a137a05bc00f016d046608c81b8a8ff236ca3ec6d128bd29c62d985b50b7229c2a3dc1a5204e177a05bc0b7285d434e72f82c4a04b42942a281a5204a434aa3cc5b921a651de75688dd0bbd11b672f821d0c4211b2774c1a51dd151d69f19453a34e042a672cce528a5483e9078292a8e74b941648216a8e3381c7d9546f925a3c34741546d833e066c02f8041016951ae02194698c42087297ec2d507cd4a562c08143252946762df80c9233a44321aec35d25f910fe3058635087e1c2c32a54678c1a11c4a32c3fd28c722a44305461831e02529bfc10118814ace277943e9ef715142a8844685574acc156422f8b023dea105c57f26fd04fe105831b07620dcc1af8361046208bc09f877d0eea0aac303468b8d160ab2a0dc8db11ce222c7a483ab079e0c44a0d545f918a3b7426454458b765112a2ec38f07c5516e2c091718b8a45c478a54599bc63814801545786b24b12a2ac25323c1026e03182670135347668e8d2f048e3452a29ccc9199609746685451870a27fa672cce504a6093c67b4ce599de095c672544f8c8a42caa1dc2ff24921cfa417c12d122904de4178136a7c716d427c85dea07b17342da909299c7338c7ca4f47998a36a419d8d3c919704640a447e789fe4f8a203c50b080e12c4259872d007e11aa264c4cb0992153c81e44cd89de463c46d943b1195) (q (ReplayFast.packedGroup 6 0x236caba8edd0f161f7a1f5c4ed0fe2274c36887a70f7624fc1f5857b1bbe236c46e88c51dba3cd4a2f88cd0fbe269406e854f0f1e1e342e4816f098a25540ee858708f2495c2d6876b130e25dc4d9877b27fd407e4aa8c2900ee26fc7e487f113a5054e6148077135640f480f894712aa437c4e98b291c5a236c4df857b1e3e4b4427081531349407e4df87f113a625541e184ef0b72407c4d985732119407e2dc83f10b8e160429b81231eea072c7568545203d40f603b8c290ffe258483a8077185226ac4a38955137e16e4277925712ee41e44c34c2980ee26ac4aa8c29137d31ce0698c729853272c2e181ab0f460fc4848894709de4624acc89a50bbe236c46e903d0a7e30a28c4c9cb2122251c27789b321a2261c1ce89cb0f46170c4d98e8311ba3b343e1869120063ab446d888b21a2261c8c48976a12306ac8488ecf136623747568f7ea12306ac3d183f10af63b3c46e8c29134a1714848518983561e8c1f886011f66443409185290182561486d4f7f8b723dfa8bcc58307e20fcc233846901264c32872d51505c2076a848cecf212223726d8c1230eb636c2848c5c307e20fd47568ecd0382550c3e14c299d9a3ab42dc81ab0f464434a5387c3093230a283cc38f20c9268e2e383f1002a009c4d18536a0eb0e5caa04edb871e3b6a0fec38f25a501de03b899f135607f44d989bf0b66255483a89c709da177c46d88dd1dba3ab4abc855713a6563c4a35075835607f44d983f109de496c06080c9134a25dc285949ea02b43942ab41fd83fa26fa6d8c5c30b633ecc423892f1dd907f62bf81fd12aa06ac2d889cb2b321e8c4d2957b09ca14fc8ce45b187e225542dc85c70a6e048c784883d1d5a3b7446e959713a617743d383bf0a861f820fec9470afe0fc400a802703fa048c2d885c71347424478745b18af6272c2db936d114a25520fec57f07e214dc29d89550b62171c3ad8ecf255e272a03bc9ab07e201dc0fe8db10b8e271c4df89a309da15e483a894727aa237475689550b72495c7849015130d41d62bc83f10b02255429b85b9024622949ea5015824640526e6d18920f2422a6d8c07703fa26ac1f883f5137e271c4d189b309da16cc74188dd1d5a25540d581c1018236c424d89a50a2a12ca24dc4ed1d06237c45988dd112e16cc2bc841d08ea0fe424d90749b63268c4d583f10b9214346d889a483fb01dc98589ab07d6201c92f89c7137e24fc4d19421139626cc27691790f46434446e89871d5a3b3477687c30ec61d7434989771b9a193c326870d12d6179c102885503fa0bec6924dcd87e237342948fb312a9497e4e389ab07e20fd44df89a3139613b48bc87a30b6e2374766912f0f86269434885c50a2a12c2848c77b029101de4d1899f135626fc2bc807708ea16d496888db118a49d484580dd0d9625540d5925f13a64244a478960a4bf4b4446d8edd0f4e0efc3f08549294d424686384d313a63d4c4e54077934a26ac4df84e90af21bf42e683eb12aa06ac2dc85e111ba3ab47668f09038200cc060925f018624fc4e589770f461f043e186b70c22509c2e289b30a3214a409388b920b611e403b90910d3956662e29272ab2f14841f985811b8556567e1938eab2716042e38536ab23142c35b94daab1f14841f9958d8b06370aac5c16f273556267de948d82de5232ac3c2e103b956166d98cfd2b070f749364e0d8ae63832ac0c8db25a155060ef954098e7038c639557f8eb63bb2abece4b107555e61df9578aaf7139481e88db287d55e63d386d10fc54d4e1c39352a1bb1ebc86e55778aee3b1a86ec5d703664372a35c27f28d555d62eb816f251953fe75694feaae716942cf856e914715e44515453a8a6176a624c59b189155c60e0810903464142ab7c80f112555b60418ef6aad716e492b4b8d877a2e32ab4c5c71e1d1a9635886a4aacf236443955658f2e201284dcecf025a426a1d9c7531c7a4b6c01383b2aac70abc92e556184f6515aa37c67523b51b6e33c86daa1a316dca3790d0916f0514343441f883a107c45b555f88ea164caaec83d2261556e786943eaab34db42a1901aaaaf397c88a4f99825a3e62aaac3bf1b5d554e7188e3701295546078902aaa9f08f46b5503f8ee640faaa6c7a710a1552e18881a08ed714bca8186170ed5552616a837aaa8f04b47ba538f82de4e3c0eb55458f260c9c1bb55438d224152a62cd2127c54f7e06493e31c0e06ea76bc7e51dad4ea675693a8a2531e5c9ef4ef3a68a0c6c1c78ef31df142e62ee85451d9535a66b4920c9e6703747b74e9f89ce42e20e7c6d12a3a038c0e74e818df254526b4ce8123cd0dd61c7831b07620dd41ef4d4986360e3ca624d438afa3cca639c0c918e534b68bd9128839706947ba8e9f03953486703913099bb118c28b4cc799ba095c6634d179a2e35a46a4823b1a59345e6a18d210486345a6a1c23d049e350aaa0c30507cd54fe2fa879906560dda825c04120953cf62ab8f059e0a3cf2a25c03128951b7636e868eaa7b352c1298d3eaa77072446d95398a8a176a0a7c041029d1b8e2e286e2986b0c141f241b98046009c0dc90dc830303240c08c34aa6f06046224fd38b7204b47e94f77834a05647bb4835834a20d2a9ac61b0e321b0a625c495189554ce9f78650a00b12a480255298c3e417221fd529087d54c61b7856e984b) (ReplayFast.packedGroup 6 0xb6c303820b0c4618aca398e5f0a7a030406984b109c2177c46e8ead038206ec0d581351709188e1628b348417189c311874e824316b4794801d02de07743cb93c50f621ecc3d485a50b3217541bb837d0326062c11a944f0242181c843820b0f0632b41098b34874f16b40b781dd0f2e1ed43d493a527760df411482d505b62e2457e82f1074d4eee2d687a902de07743cb93bb06f64de416a93c8a7a30e0458153c995fa0e041788d64a77716b43d483c9272e05bc0ee836903ae4a040c78afd05e235048dac2d925b2201c17f8b349a831d5c00887b50f624bdc6558c5d1a8209348da92c91ae54e962d6816f03ba1e5c6b087b50f521e6c9d2928117122bf41c082f1079a35bc44c82d51116552c1be53a58b5a0f24a5453978b5a3b9a9a6c88b113146d63d887a91a3e46d41a08d73290235e298dc3ab06220df26b0c7a915150e9e6b083a71aa9148e2928522a4cf0f04933901aa1471e9c1df83cf1d76428c45050b1829a42c2595cb2b164a1b4459748138146209406580e1024e204a71cc6151c721a7298ac61523c62392986c393033949ee1b387cd24f53fde1238ff690cb22244324919850e289c563476f92321dba90dc25d24354c2e021827b28c123e6457890311f2178c32a5307a7de1952964c27d28d139e630782410c6a195253ec5291cca39e42798a7ca28312248a052af8e46450a0a7c18d029d4a5e21e92569ba3015c1104dcf8bc6194a6e5c63723f64f4436c4ca584220d82644c73b0a2d2ee627f850317712ede27d8503176d32166448c851b96125c6e74c89994a374424a8c88994b124c24c8c868e9f4b243a78ca5067a32f2728c679241a394414b4e7f8f2639fa942c11b0295498621c8c5e915b22b42f04ccf999e33241e58ccaa4bf0624a7e9032a4b31cac8a1491b8782246a92bc03128cd02de05680b6a35f16e4a3d519d89f246727e2c3bd1f89317e01e8c5e935715cc4d5519f8b865092426c57d10991b763d986dc986b1ffc61a406f810e01ba379c03d0de546360b3950ea31315dca8151598c26528234fc6150d3d38362da8e0c9da3149476844018c3210028a7c67d2a6914be2bb852ea19b0a0ca4a4e798c2e39e204dc043013535163db8d44a197010cab0509185764962846c2c1235d121e05e8486a117498400e507f83f250a283cc3f1282941de2e49416a0eb17249e4506386064e5a173c2e72195025e183809681170e540454e55a9be3952346c5970d190e2e1f6838aa09f13c49f9503d8b9a4c52115c5d304553b462b19284853319d414c4df78b9250226a5c57927a935163c993ba9a7f1e647684d1d8b8e4c6a200c03d080124ae27c94748b1b1704495858f0b1a4e8c898492b8b82032424f904f117e164449587c29a33541c47d4d159bd24bd4689c23506f531963db907e98bf18648a781fe98b701341ab8216964318546eb49f793ee2c8484d8a4c98af17149fa4c5598b631546fb825d04b6315a62acc5b18aa34fc12f8d4a98b7317c62d8245048e319262dcc5f18b609346b54c5f8486092c1248c5e944f344c5138d1d0486092c6914d139a2654f412782571a89344e68a8d1304ba3462513c23b0482553a50cca1b144e13ec50c50278c2a479a104c209252e4c1a811c16f26013f862f68fe09dd316e47744f1d9e3a15b478b501f85f64e9280cc6f929b13ca637c80f120c653643f490cc9e4712e425b851508b2384278fc6f902c603c4a6c81dd0ad240623f9c7a90ff21fca685c83d062532462de80c7026606f23bfc39d002a18042f78ebf063649cc3bf836126664ef410d4c8f8b72426a639c125101d2136275884c92630dfc4984c29829214f24d5c12f204524fe2e390dc92730c6c1c790da839f13c40e747d9834a07323b5c4f12a3917f6a2f942a8bb715e484588c52b01148617f92ba87d716d423a89391e6a1f7c46d85430bb50dd6a89915882a7184434e875d0fb101de79488dc803b01dc4c9815312c23ccc0a98961003a251c4df89ab09de01dc4c983f50a420dd41f589cb24ee43744aa89a50b8e3c7c06489b311ba04bc8cf43eb928e26fc27783eb0b6e3fd446d88e7105a4d144e99069138e1dac4cf89550bfa25ac03e8109018203244d2942312ed17f64a389bf09de16dc1f58ff511b6239c416934513a641a44e3876b133e0c1411485fc8ed71dac4b5807d29f11dae11483030bfb4adc4bb43eb8d960b7c4aa8f1f11b6517ca4889d286eb01dc4c981531ede25820a9c01d128e26fc4d584ef01c605644aa81a5204e3c7a00ec077132626ac011801d02a603cc4b089bf09de038c4aa85b90a821b2c1ba81e507d615142a885db231a236c9a288c513a641c44e38305257625da1f5c9bf0b7213bc071947a86eb26fc4aa85b909de038ca3d83eb09de038c64789550a821b2c2dc81a5002a009c00e85450aa2176c8c688db268a231483b89d320e23c8c4e3899f1922142c8ab934d06ea0e5cacc809902a2065a2a0c5b9034a13bc0718541231e54ea1f5c955002a008c63989a482a726fc03b89931cee054c4e989770f6a52d498f415380ee264c4d584ef07e225542dc85df12ee2374a5a93bd1d9a272c9878f0b1b7a1604acc853b134a048c9ef4077935617f42fb80771852054c4e3901f12c21fc44e986fb0f4e1b444df84ed07d6251c0ef89551a1616e428a85df0b06))))) (q (q (q (ReplayFast.packedGroup 6 0x434427084e909ae3582608cc1125b13bfe3d887b502ce0e5c75392f70335391e52c8e4708d632f43d887a90f6a16643cb8ae711d23bfc3fe8a89150a2a0428190d09dff391c65e8ec7872e535c8c64e47970a277a098c13122a12e165c28a849b5b0e548624da1872a4b726b0d0df14ed32f61a48a64970b0d245328b8514b132ce0b78ee70f2e32cc1bb83db25b12e165c28385148a1e5c1bf87b10f6a4b725c2c46b170a15ec2db87b10f521e6c6b0875b1b4232f42a8936d11b623744628ecd0f861a442d6816f03ba03742d485991e52437c53c8a8929a24ce42778a75099612dc381950a9b4335845c2857b08d616dc3d887a90b3228e40ac8f2522ba048c46f8e89107215742bf8f3914da020c5228d79872a4de26b0c7b514be15eca19846a997b15ec2cc912514da15fc7888e8914ea048c7934b8594b215ec235879b1d8e2a0253dd3ab1a821cfa33bc6f9099a29ea235c7a9151616b465e846b234a2e12235c7a9180219dc2354d418c3e18747874677997a19dc3d887a90f6a16645c2879702ce0e5c1bb92f711d21ea45c4944711ba3ab40d2831317f132f665e87a90cee30043d487b519b316e48a28ead1eda2e3a65ec7a91459288e37c8a22996705bcac3837c98230e5c8c682d707cd2e262b98bf8970b0d243d48bb094bb17a42d2859922da3c3c00c8117081242ca51bc5b9232d28168558ca093cb004404c49218f2e433a40ac57f1d111b3e2dc88fa8cef1ea45b643498f5204841a48b6c83e307c40d585b70b963ab44468ecd117244c41d687c10f860fbc33b80ab052e1d2c308886f10e221cc47688bb10321b3c34e462385a635721a4c1210f520f241a48623271e1ed459e81ab0b8616b4773816f0f2e1ec43d485a90f3616645738b6511d2172c5b085191bc615cc46d88dd233a222c2c98ead1d9a2d4488687c3018220545898691250212e41d78e5f06220b2c91882cc8c47048452c45d187924e3a1a4c12114b2188c1a48121153a174442588dd1d96151449045d18b861ec43d485991d5a3c2409185d1140251143a68b611c5a3a2446d857112434db45b245d18b863ab478481230f3606ac44683ad221a3b342e887b10f5216644748b610a3222e440ac291018216a43cd85990f861a442488b1316a20b2c25c8e5f1fae391a3e2c1150066205418b46238f6a048459e43498f6a048459e83bd153904861a481210f52188c29387671409188e31183c90f8a1ea49c781e28f8b188c1a481210f521ed43d8879b0b321f146cc838112424a0452249219b321ea449089e5140b1e0c6d649e58f621ea43da85a50b32160447492f71ed6370a490c7b10f521ed42cc833f066624845c189d991d227563cb8ae692433ecc60894b68f8b0dfc0c583cf11d2226444d8b831502222c7568ecd03560eac2e18f9d2005188e67d83498b5a248477389d90c4604843da8349077a28141c18f770af62e1a1a4c1210b861ed43d889e525ee048c4ea85ad12423b9c311879707921e6c2cc89e7070633d41d18239154e06ac7d98ef71082211c1148885125e33641be80570aba05ac110916d029221843ad804710ae0d243e28f4318ed27962d689211dce188c3da8c9d13ca04b44f38a05877a28224f2c5ad12423b9c4ecca390f6a0ef452f49d58b5a2484773862302421ea43da814d13b21e0c4ea49d9946e44e44f283bd140927563b38cbd026a04c44ec83bd13a928de52e83bd146d248631183c90b5a52a44904afd85c24b62490c3c903c5188e3cb81210f521ed43d8879b0b32188c5738afd170a23a43c18cbd17120dfc1cc89211502170c3e08cb315e524863cd8921026a2a12659c2f125212e2665e92db0e9e36841c083cb1af2098c579813514892e163b387b50f621e5c57387a90b5a16644748d8117da3ca49408be115e64acc1c082f11f052bf63da87b10f2e188c57387a90b320ef447492e1077a1ed43d887970c462b9c3d4859911d21e0c65e8afd026a297a57ec7b517052b9e0b392f703160dda311c7a90f6a1ec42cc862325022b441c08cf515ce340c3c18781254618744748ccd1a02063412c8c4095cf1d6c970858111d23c3c97b95568c4716b477387a90f6a1ec42cc83bd0c464bdc47487831b02340a474c5811d11188e1de85ad1dce059c3cb87a90f6216641bb862306f9070e2e181ab0386400a311c39902ce33cc67088e91a061e0c9878781254618742c08e89252a04f46668d01059e188c16d82dd05ce48fa474c75b1b0244542c08e5f1e1d0e9e1708d4e8327170c3cd85991d5a3b340df8eff0f81048609087a903260e9c561462399e6339c1678ce0874f1ea43da83bd171d064e3da87a9171e3584090846b19f60e9c3d887a90b324a049e88d990316064c659813517f111ae3d48ac2874f501c51641938326062c74441218b5a05bc0ee87a9079246d41e487a90f6a4e5c1d3816f0b5a075c090875700221ec497b831125023ca400e81dd01da03a406e8797278a35842d285d50c464b6c0c9818f001211ac6a08cab15da04d47cb8af528b62b9a235c7970f621ed496d801d278a1ecc3d485a50b32175457e846b160623a432e9121086511ae1bf85b903f6515c9648e5f043a14f42f4843308d613842ef88dd11060d0c09a82f115e92bf6178932c8c471d5c00887b50f624bdc2dc87b30f5216a42cc823506d2) (ReplayFast.packedGroup 6 0x2fb4a5c8a24855b15c4744816ba23a15cc2bb8a28823b379400e879709161ec43da92db046a3c6c6d08117023a074c72389d90fd21f9c534846b0f5236842cc816b1d1215c4156851517750ab60d585c3038604b47b6884110720ab457d838508a10ab65da956a838728745148ae7145505ae0d58a05223e2bbc51241178fd205343da87b125ee048c3cb8a6908d61f9c2e18599022e0ddc2ae816b22da1d6c2d841178fd205340918a6908d61f9c0d585c306fe045c2b8857f1f663ab446e936d14522becab68bc6822f1fa40a687b50f624bdc3cb801d1bca1ecc3d485990baa045c52e92a30f6a11ac3f38a6909161fa43d892f714fe16640a687a90f66379400e8797022e13542ea8a5d0eb6048c15680c103850ab62d48599023a1ea43d987b10fd2379400e87970f6a4bdc08b85d5029a297431484b90eb629fc36082cd05591b063da87b125ee391c4ec87e914d211ac3f385c3058e356c4fb86971665135617e83d70d1633821a4ce271a19045e0a686070f0208d48b6811706f904763cb801d1c8e379424589d90fd21ec43d987a90f6a16648bb811d0692181c77a86c3046a0bf496d837d05ca0e542ae816b238632b48b6814c86931a44534846b0fce06ac2e18349024606fc534846b0b861e6c9d144519dee020c7d78aae86931a44534846b0b861e6c2cc8348823b1a4400e8de514d211ac2e187b10f6a1e6c2cc92f7023a3bd41a4c6c127460d2208ec48b0eae04746bc87b50f624bdc3d491770d221e5c00e8de513b21fa4534846b0b861ecc3cd85a50b3217543e1892d108a0d248b786c10a7a15643038db71fc90d2672387e90fce29a423581ab062623fc51241d39c8e122c3d887a90f6a16b40e9834922ee32cc773816f25b21d5c97b83db00221d3c9bc92e48693074c22885ad091600747238de513b21fa4534846b0fce170c1a487b10f521ed42d485990f2e32cc773816f25b2523c3ab92f707b603a400892db26f20b6c11a8f1b09aa0b2416280c101a618ac316910d096214f48568ead09c223742ef8bec89ab034410b874f00f22b1c314861d1d12458ca2884b90afe36d46ce8d9f1b36312c63f4451891616b477383dd25b1074e00e8e471bca1f9c3d887a90f6a1fac77a948d05be074c8bb86271822372469b92f7068232fa0e9c48b291a0b643f582df0fd21f9c0e98c111af61d5c443801125be041c63741d388d629a43f3848b0fd227643d88de5003a3bd4a4682d90fd60f940e984d50fda170c2d485a50b3217546dd851308a2101425c80c1221a3ab446e8dc11af637142ef870d17fd13563f687eb0a2a1354ab985851776389c6dd4bbb8b5216648ea4aef97762ad457783851eed2eee5dd956a9c8f1fa4500846b14d21f9c3f48e471d8e04bc5b04eff8f621ecc77a91609d8f28048738b649c8f2d943f48a0113b2122c534846b0fce2da42bd81ab0b861e6c5c28ecf15ce23747568ecd1f66070477687c3024603043ad869116a219262cc853d0ab615643d887b50b5241e425b82350dea4b6c3248395292537963d887b30be217e46f287e9004a07cc0fc87b10f5216643cb93c50aba3a243c18cac9c0b06ac2e1935d200533866708cf2982336bc8d48d94942707d40fb82e4940b284c78349d9a1be122a006c00d20912756096838521e91fa624590df08d629a43f3848b0fd227543d887a90f6a1e5c0b383971dfe0ddc2c092f70f06528a3f4c46b14d21f9c24589d513b21fa45b28a051c8e160477f4a0593aa1ec43da8167072e3bfc1bb92810ae2160c2c092f7159219b4a238b4916c2065c46f84fd0c9e516403888b314092b9e27b8e05225d27662358a690fce122c60889d595ce275428189d50f621ea43da859913b2391a4eacec70b321ec43d489d511d21e0c8568bec9d8f2b9c5b2850316d1391e0d58b691ac22fca4eac7b10f6a2752573cec70b3206ac2e185a90f361fa41ed83dd15ce2d945b485df14d623745a88b131d5a3b3488687c301821a4425c82cd2502397a573c7b50f622b9c3d4859911d21e0c856874f0356170c2d48bed17e6059c1bb85df14d61d5c46e8bd300223ab4940910d1cbe4b9482a4dbf8af250ca6b0c5731e0d32f6118837a970b064c8a24a7f801e404a29fc167289e0df2245ca6908d61f9c1a48b850f621ea40d585c30f36166453f88e90b02048c0c981bf11ba20f4423892f0f86400c3ad8bab0b964db4a1f853f0af2164c5cc848b1e222e725c2c34908d629a43f38b45175652e45074a7f9b7e2d145d280e70ae62eaa535c5c322621a5c06490988fcf0d243da8b770fce1ed486f8b8a8fcf0d243da8b770f6a2cf42358a690fce1ed45c347e78b861ea43da85ad0b521e6c2cc8a6b141204b4767909b11ba237c473875b25c23ab476688b3107220b47ba81bb0f862a9c06086910d2e05bc5bd81dd1e2212dc06e8b7909c2350c3f3807f0e1a3dea535c7b10f521ed42d68599234a29ac53f4a83954e43845c14a7f8b861e6c3e087c30eb64b8434b8aa70b022dec0d281931e2223742ec8b7894d724b44228aa721c23dd45c1812311d129a63da8a5f170a29a44ef49d7872a275a534ccbd14b2391c23585a918223bfc3f585590b0616045358a8514d243445404a6989c213f427684d714d129ae65e8e471dfe16042c1855918221ff43f5846b14b216a45418a7f14d6)) (q (ReplayFast.packedGroup 6 0x16e45f98bf9165a140c14e82fd0bbe0f8446d88dd1002327c9a293f70df22f820e2cd81072e37f418281a517f22fec3ce8b2d1366537c2dc829d0d6e0ec41648c9f064a033c0e280cd11ba00a4a1a81651781360687a8b2c9947137c00e4c9f9d5a3b340e087c31537030496349598a164ca24abd2bd1fe20ba23c2c0cf277105f6aad892c82af2a045c18785144a055c7c58f6302f9055e3c28f8b02ad0f1e325923d0fbd055e3c28a2517a6078c0ab83c7276a4d147778689275e1ebc66b86f9003a41da0abc78503c628940a683c7174a255c3ed815716c1255e5d2880515362fea1e3cf9302fb2e940adcbfb2a022ada0abcecf11be20e446e8ead0af616e40968383193e06ec0be8ef11f5e06fc1e3802d02ae056c4ac8957035255ba54dd5011536328a639c4ed28bd1e163c28b828d571aac15082c895d32374a2347858f0a289457490f11da605bc6398bfb0f2e4d1474a83db29220b741bd4c739b4a2fe45788af796c21e7476788dd1d5a16e447f909b0b1e36e48e58be095e33b3c46e8ecd1d5a16e45b0879d025a06ec3e180c10d22475c5964ae98f0a28945748af11de62fea578cab7071e0c6c76788dd1d9a3ab42dc8bf91eea3d047514ae9944a1e14574412b825631ca574cae916c12bae40081e107c52ba676785b915d2237475681a511fe2fe2574cab91b02426a3c2ca2517a643545c1816f0fe217243d7915721ba06cc7698f6f13ea4ebc1da83b701ba0c9c3c283dd07b63b3c46d88c51dba369416d837b0f3237b476a87d70c5618746d68a2715d22bdc5788aeb2a351e163d785c91e4246ec3c250d59706435488ac1e11a91435686a8ab6a1eb1afc75a913d05fa0a74873ce290589435676788dd1d5a551c5b050d189520b32867c29d29213e76a638d7a9b5352d45964d978da2461254dc12d1535363e3ad869129760d8a492c2fd26111f160d594b70b86400c7d9910d1f3a1f1248bc79d0b6e15ec492936d1dbe236c46e88e70f1a1e3c76e8ecd1e921f8ca1283cf0c2219c448b4d31809251a2279c4f3239d34a66378d3704b23702538ca710bb9310e02182c6867b15ec7784337866e363c694833d1b2d0cde6218d31066e36a205fc5970b3602fa633d08305c927ee4fd8d311a4a096c62849fb93f6319c1278c6093f709544fd50c587e60fd426b801c9cd309f49214321864239a2855c9b3266a2d8284cd0830e85425e3a186390e8d1eae2e387ab0ee21f4a841c6eb003a492283cc6b522d13c160d281591e0a53ea82ac7ff110d2c4628f94f69613180c3c9802906521d62548c5f50f324a3a523cb11162a291c5848fc915210f9e1cb83e6a09328dc517416da10e05b281bc2292045404e2c090129fc33f84195501781e20072809c5c71ff634b4ab44b17962e0f0c549500f8b8e14f27f3c167033a156c1bb4f859962485a7bbc7a7035a0f0c8aa8b28923b056448e4f47a4d620f2658c18900820522653cf4719620cf419f8ca6996332c41a08d309e5b158c2b083769e4f010c10b4f07878628e2147c395051d332e3338e5d199533de310866699af1bd4665c7951e2d331e6658cc719ad332e6658cf7047a3342665c2410496332a77bc12325813ae628190d51bbd37963cb816f21ca0dea38bc5030e2d0cbe1978de51e5a0d5475c4de59bca0cbe67a8cf3065e0ccc1988d03199a0d7464e4ec78b5a166c8a34eb999ea333419d8c9c9d6b1ebc72dc5c927fd391e28184f915c5379610e94a31c7a00444fb421d809a4bdc2f6821c98f3032463c416582ca50026f0c23306e535ae3d790389a5f1afc2e4940e9a4734bc12a825b1a4534be6b582511a5d36de3088e5a8ce70f0480d878d0f1e15243ce85cf0b86069475c8db729da212c76688b9233e19cc30884911cb536de0d292669b6b16dc89784f7212d36861ce8362855b13ec34b82ac9b3b0e848cd81968f431e8484187c29b37043406e89109ab753946f04827904e20ac71688e12a72072269ec3d11132228476e8f0d2ab133862e184fb01921a5c156913099673ad41e64cad8b7231ee4528de298972e1c6f18b8298870cbc1998d3c95df171c98e439f873e53a2534c1ad077a4efa52ec16f211128162e1901693ef0d4c96249d98dfe48823f6c613006e0ff23f5c6ff206d1f9e6768c43020231ea3abc60f04b2375a361c0a5047e3942360c5c9096d19262e28fe68b63188413c86688a2b188413c866689ab140c686448b8faa1724069446b803a457c37d44518b7251dc0dd42ad8b1e16447c2849e83a72f3c63741c383564df208ec77d1e25045e08b86f90b5a3ca4723848b13b21fa4534846b0fce06ac2e187b10f5216a42cc811d1ac252e451289e714561e5c0e981bf221a048c06082ad1d1250cc0e185590eb6403c29e84a70c91074e41e8ead1c5a237495385d92572285a08ec7e91c8e122c534846b0fce06ac2e187b10f6a28a43cb8da113aa2bea08bce4709161fa43f38a6908d61ec43d487b50b321e5c6d08117055a114408e837f0b321ea43d887e90f6a122c3cb8da1022e0ab40e98e4713b21f9c534846b1d1215fc26a851514523ddc55e4515a6da50cca5c88df0eb6285c4f78a21116614f427e841d0c9e4cea26acabf1eee28aa08ec7b50f62122c3cb8da1022e1ea42cc811d102a16643d487b10fd20ab472387e714d211ac228c1ab1e0e) (ReplayFast.packedGroup 6 0x2bd45f182f5253e03744954a6b97a62a8c6a48b7f170213dc5354dfd872e3a9a6fcd26b2ab936e6273903c9aef0c2c76d8d80954706940d58aa29a93070c5f9497592ea2a025b1c38521fd2bc6064892a92eb28945f68af11aee1fa45e989751d9e237475687af0b822d840968b2d1f1237fa4bad3af06360e3c7778ef91ed636e44ba82a9046a0b6c16e84df003a4cd257bc04725092bc651287e91aee35248788bd317da2bc45b1812d27bd2bc67b781b31bf22fec5788da515ed35265128bf917da352455b8ecf11ba3ab40d288ff16c136e62d485ab076935266bb83c9277a01e46a44d81822e3a4a6bbcb830fd22f4c5f68a81035653126bac1e11a09359e400926e9aab1d6c1b24be1825a350a5cfc5a90b5637fa48bc1671b0107a60f48dae91430a4496347e989122fb43aac08d15010cfe93588db282215142a18f7082970efc48b408d811a2f4c0a5833f173e1d544508be10f2e058c40392d91f7a16b43f481dd072642fa64fd34d075522865d28be111424a0407248a182c61e5c9e285c925023c7c00e932111412f865d285b917f60efc0cf8bf28eab052c5cf8163067e02341d28bd30dfa327c58d87550f2e4f149b4955125021ba42d687b10fd20074949948f24460cb41c9912d14ba0dec015823505aa1abc78d8d771aea355410a86791c72347a3aacbe11636058c3aa95511ace2cba5f0cb1b02c63f0c5f04c9f82962e7c0b18bd30d6e327c3cb93c526d2554417f86e90b5a1fa400e948f24460e4c52e837b019e083c9a74d67835616e41df94f512fa07042ef84ef020a34f45f14c9f811a327c5e9814b173e058c5f0d5510b722fec5f0897d09de177a64fc33f1749313e8a9908703b52f7e067820f22552e9e2dc910a97470b7416b94ac973f023419f8ba5156e2d7e0d585b9077a21241e88b250382041407b8ee8964b20f47568e2d11ba42e24d3c117263d0cfe596808d02962c9486f83971d4e0c443f881ab0b722fcc5fc85030f46177c46d88dd11163ab476683af038206fc80187c30522029441d80c10d224a0417e89a7058e39145798b611cbe313c17a833e9657045c7c84b25811a052c4d68b0f872e537c4d994bc92df0e5c7b3414b811a052c5128a3712de1e5c587816f295240649e2859b003a4e3c5b0939b162f4c840724b0f811a052c5128ecf11b638b45d28a93813e2ada4b7c08d02962894767896f156e05bc5d289b792fa2fea4d7c07f20b525f646d8edd0f4e0efc3f0878b283525be76788db1c5a3f2404f8ba6829702342dc8bd312de052c3f88a251d9e236c46e888b12fa0e3c4d3c9af134d25f64be808c936b05bc6bc49a797f22cb40e2cecd1d5a1e8c0e2414b97f6289476788e7105a28dc7e489a7029626be17e8b2c82972d841c783c9029601e41ef414b871e537c0b783e1100240fc35f8bf3135e08a47508d91040a44441bd831d007e0b143cc814b054242ac97c49af8a0626cc579807d05ea043c75c80c101ba1aac16482cd1be20a7c108820f1ca9269e5b0838f134d07167d987c11dee06ac0e283ae934f07849698a92867f0cfc6b3496fa1be02345e989a7144a0e940d58305146e3b3c46e8ead135e25bc0b788db11161d542dc81bf0382048c0608b2d071e1adc93683770f26436a4d7cb6103c20e3c9698b35165e2c5c7978a92935b2fec7e48ab6934f3d9c1c7897d944a25be51b8b6092db4e4c1b1493d91b623744458ead0f8b3b343e247558f4e1e8c5fe461d87b633ea0f4c3dd1add07161488c9e811b0234540419f85ee4e14885408d811a2e0a0abc6d51b6d02360ab81c5033e2adc0f4808d05174ef4596408d9b4a3b547b780dd0b722f4c0468f630c3a177c470890f11ce20b47a4875505ee3cfc086837f00e222841148fff1d424d0c1928151009a37f414582fb0c962cac38a4755935a2f7a30ecba3173d02366d2801d03661ebc49e83b907324a0493f82291d4220142b087990eaa0c9493b8ded14ba12047c3808d0c0e38a430e828a927b52d407241e997a62adc6d2801d1ede06cc0b3938903d24a249998393063627d477c880329be3f6c9718d3f05c20b6c16a8a5d0f261abc3a1873f07760504285948b0b3216a40ce803f097107a69c486fd17a62adc7b780dd1b4a36a4401878318ca07a44b7896c83d307a449e89b7136a25f46dc89a692df0bfc14e896f073208a463382070cbe19824b7c29d1b4a00747b7896f210e0c941d8496f8d6e0bfc06782c71cbe084c25a8c672876142c9ca496d966a2c3c4b6896f164a36e459749ad935a26bc5af8bf71b722fd276ac50309de2f7a5d1cba3174e51fc2ef4ea385fe03c400e8ea3275e421a357c6a30d5d3a8e35b8bbd819e2ef26fec08d050936e6277943f11b6517c36a86d311ba3b343ce85b928161f0c3af8db6833f07140ab8bd302ce2e940cf8f8d0726537c6dc89b31b01067e5d2819f1ec636e65fd8ee317f1067e5d2819f268a3d4c94086f9114316e45b08be115e62fcc81d84ed212a22820cfc19f100a5414596419f974a059c0e381e51b7203941cc8ea11ffe066c0cf8325011a05426dcc2ff227a41e475a93b3064e46fa6c0c7af063634fc1d882a920ed2f060f28d04838b055c5e981c51cee2ada0e2c39729be059c6c081c506364a2477794050efe0ddc1538793127300a40a08938838b07146c08397034a))) (q (q (ReplayFast.packedGroup 6 0x414c0728b810bde4c82202d3211631038602985bd0a3210140d584070ae6177446d88dd1d5a3b347848fbb1922049c06080c308221bf4462888b0b9612240b383930f2e4a1c3ed83c925024c7c86c8f7d06f616643cd85a90f620c4411a8593075e0fbc0f7867b052e21bc4388873101e22ec40c88d9084612f427780e10996007436b86af0bc618cc25b87c31b120bc458144118792201c0b383930f2e4a041bd89750b0a0b5c6bd44078356104460087a307924a047be8afb06220bc42038abd077a193664f83d0880f4c7c0b383930f2e4a1c4df837b1efa0c742d685a90b4a16649408afb0dd243642ea8f1f14ba3794a47840705aa2f1ca27808103223172208c9bf07922cc4403816707261e5c943931f1dfe3df41bd8975063a08cc5d14405880a1bf40298f8d0a4e312c46e8ecd1d5a236c5c385cb171e264c244816707261e5c943832d079216f428c931f1efa0dec2cc879b0b5216b43d8831d046a1f0c78d86af0822079455381a51eea1e8458c931505fe084466744119326297458c80cf082212e2202c0531f1a149c62588e1121e23747668b8f132626444c68b8702ce0e4c3cb9287065a05cc1e485bd100e2e2c281944905ee2c647be837b25b23c0c18f86430d961e6c78d86bd0e2a1c4c3e086090422192c349875b0eba18bc2028b790c9e1934477838c99fb40fc3d48797250e414c8948b811a2a4fa25fbc5bd0a322af45618aa71562172c2b985dd0f4606ac9b14bf583561e8c2e6955e8d7b1af48f74bf38ee63c625f7c4f90192496a25fc4bf17c90f2e6d783cb1b450e7e0a0839e93f34ef44ff458585ee0bc457f415581ba1b2c5f940538b0a05544f38a2900a62d7c5044053a712014a0aac58502a9169e5c3951115790556029852702d64e240aa458580a602461e4959480a7149c0298091029a16142d34927957a2a742ee83831f05169e51489e721c228022c2c3c903c644da0aacbef0b7a2af455389270bb902463cb8053079225d437c809105a60b5c77785a706fe0dec0aa8585145228ac4f38a211412069427683bd13f116161c3858505f62a5c5f7d51121c62e1a2d3c3c903c6149c0b58bf517de04bc2d3815506fa0d3464e4bf58a4e05ac1bd8ef902aa169c5f7ca2913ce4e4450445a7a2062fd2048c3c900a6078c04883910b4e339a18ace4f0629169e2d382f71455169e2c282f3157e438c5ff458595f6438c54740918792014c0f193b280a7014c1e489b703ce0b6492840538f2e406400e83c9295206bc2d3859b136e4e3c0b793c51a42014c2ea852703ce49445fd82e106fa2ff42c28bef072202440a68e3d00a22fda5f7cb170745024604882888b0b16149ac4053879226dc37c801d0c720f2467e8527029a17546908797295205bc9e285a7035e35241bf83a304e20a0c1be832b0bda199470c827d079252a40d793e1210e014c0608bef1d5a226c46e83d51bc60bdc5ff4d498f2e4de47f083769a430f247c54cfd879226dc1e481e72b1646cc31c8e8f271e3b943d487d697fb1e5c92a4bfb9d02454c00e816c97ef327467e85291a052fce5f98f1692eb1fd44ba87f697eb3cf45c34bef8b7a2fba5f9c56d20692fc60d983ba97df06ec7dd812f14112f8e66a8cef049a30fa5e9c03f1a6a034a5e1c18f1a09058600c816121652e26162931105912e0637c801d1de90d1609a876706892dfe2cd905096c3048c8754a25826a4542493ce070aad24962448bce8cbf08a417f839125523a8432c865f063e181c1508c6682b724940b58bed0b7217744938bfb02b61fa40b794a912fa06cc5c1492782b61d547e187e9271d056e3f48927174a28940ad8bec924f24943aa87e9144a2fb455b8fb5077a3d4c7b18b828eab2fcc493816717da16e43f48ba50eaa13dc2ef88e7105a3d2446e8ead16c22fec4028b7f12fa2e0c7998dea96ff2fec3f48ba51f722ada5b0d28115e640ec5b08f8d170606ac8984a93834a0ef49cc49b7a0a64b644bac7a9100d1bde23f93e50de21bdc9a586071bda4742440c09f1c5a22641de8880924f2fcc51289750fd224940b581e705ee3b4c55b8159124e2cb49de8b6092eb25d451249b183564d5a4bac7e9152605bc4928975136226cc5f68b831d9e28dc5b08b2d14e226da549c92517da3b3c46d8e2d15262e0a538cfd1264125d65fc8bed02d61fa43aa848914e22374766880717e636d434b8b83233e3a545fd47c5911a1f12492cba50fd32a044ba89251cee1fa455b4b2f8f260dda57ac2fd15e91fa63f48bed17a64f8ca7f88dc961f49ec1624af59c0244f414e859b064e345455dd0e716cd2ae68c182c4956b0e5c1f14aa39e1a4f8a492caa312ea24945bf81df1dce068c4d64aa383562fb44d6c7e9298a2f4a492c975135a25bc49249ad97062a8c3ed89ad17d92a8e5fd892517da1ff43f48bd301924f8c46e8ead221a35dc59a4925924a2c3c4ba4a6b9e8e4432492c7e917a62a8c49294c516fd24963f48bd315462494a628ab4924b249455187e91bf22f4a492c97514d61fc455c8925165d2ae653587f10fd22f4c4ba8aa317ee2ae45e180c917e22aec27b8af507b64f8ca3c88e702ce048c4168e111fae01c4976810e95eb25d453587f1165e0e5c9374ab98fe22fc469086ce94d72a8c4ba87e917a603245358bef17ea2ae45fe8b89072e059c3cb9379267e) (ReplayFast.packedGroup 6 0x4ca1c6c3c926664ef407241f19bc6237475688db1dba222c2de81ab0f4e0efc7dd83ad07563c243f087e3014a19e414b81270f1a4892005c0a70aae014c1e48803001607946f188dd11b63b7444585bd0a3201d442890c703e22b0a03ad3bd1a0e0f0454b400b82de0f2402988030aae029c6f188e71e92237c45988dd1d9a3ab446d8edd118a15cc2e7832d0b7a14644be8609132226345c784b70f3a1f043e184890eba1a444948f7f037e070445c8c910f42282409181270a52030c58c8393139a0f5400586fd2aa236dc5be878f0daa1f7a005c473141212243ce898d13223b745c5850313a212f40788e0308fa205c8308b791112002c2218075071927465c580c116fa3c8c5bf9068939b264c4c782f705e22e2c32f8ad09253264c4c7816f0346163ca5481dd0726488c06e80f1210e2df40a091d928062de2304c16f065a0f2418d9333277a3dbc0d98da51bce34fc949801d07264a2477c94df21120b6c16a82e1028235641dd8d631b1a3f9c33c8e15008618240028d2490a32a9c7718b8e90270efc1e08aa68c9b06940d58aa68b4f204c5984557814e16f41e48491170e06ac3d383bf0aae2af40f285a724d63bf44288a29107a0bc41888393037e2bec091908f248d155e0538491170e0efc59887a702de204c32683d10622226444d8edd1d5a1f842ab878b14520e4c1bb4813937626fc17b82f117fe197c57d4491a77a2cc20b2c54d038203dc9e640a782ca014c60180a712522e4402981ab17de2f74359903f139e274c2de8de316be23745628ead1efe070451780c1166e0e4c17f82cd0d562f7c099c2110c0e1e6466740a782ca1bf40298c030b96273c4e889cd13a616f428c8c091bc6236c46e88e71d5a3b344168929172206ac3d18f091f763bb43d085930f8604cc0938763014e12445ee8b5f158a2cdc34e95510cbe23f44818beb160a2024277881305e201d4086492980a611069de8b3682cb014c6018165158a2cdc9de8b5f172105960298c030792378c46e8ead100a273c4e985bd1252058c0b28c09072627d481f8b9103563c247dd812301822fbc59b8bdd1a2a172420fd1491d8e16a40ee80f11e450596494816300a6300c6f188e7105a237c45988dd1d9a3ab446d8c070ae6172c4e789d30b7a146417b8503289233841bf8b37277a2e440d5910d1e121e8c77687a10186048c2c985290eba1d8c20f8bcd1c220594038808f1b35107e4e889cd083e1104325864f25522c12494c05318060f246f188dd1d5a28bc2ab8f8b1721234635a914a910b0504107835e8a63420c1fa90f9003907c63ce81ab077e0eac0f887e288f31d6c7668f0a868b16f409a92790ece15d4785892d125221144688885037614c41a2834701920e0462f415789d61074818950d267211e40ab4d5b85fe2a4c9d7879b210e1f0c697c6911a5d355e27a8081234535267ea8f0891e31b4c36a88f09a5f0a7410782c498f704d463d496d83561e9c1df896d1e1133f61c183d48c9b06ac3d383bf0c9925b6091896c84571ebc2e492bd1cde00a4075822a999f058c64fc37706f60c741199522989734547e74829878204d478044fb89f615d4040864f07f2468c414844897ef3eac1af40cf819a033c80e908897473b748224a93836637fa541c0f129e1187e1688d5c8b0b079c68244cb877e067a070c16f12f9016630f866880a7016407080530dae1612029c4cb1f261614070813500b20f240f284cb00a616f48708abf0a0651249ef845120420e0455880c107ee2a3c54b8fa71a5d038602c80e116ca2a745418b5f16792a0e02c80e1153a2d9408b85bd11df1e5c9a288a58df241b45ac46d7826a16f42938de3114a2a0a2c2c059099603840298b65157a06941898ead11361e5c9408fcd15f640ec5ff40598b0a04d40298163099616f436b85731bc6241c9ef88db11ba239c3ad8769118a3ab4466882d06263c240dd852d0346163c0d380c107ee41444778b7b131a2c647c786bf1a5e2e2c25a843505ee140c282838b021a2df402c84c691df058c8288fc31e3e380459982f7164e25c4281810d23b2131c02c838a8daf161409a84cb00a616f40b18fc317fe1b5c5c38f091d5a226c79f903b06fe4de457d46d7a96a2cc22c2c0e10b7a014c2658b6502c6045c7e18f1f16d2442c46e8ead162652d459e944903563eec784837f226203040918bfd16a2414c17085c90d7e3a5c79144cb81c2101e08b94b08753378c46e8ecd112e16f45f793df26821644a7240e189960384029839302ce16f420381ab0752378c5f788dd134a3ab47dd8b23018233f21d4c1ab0f521e5c0b38bd7019244c441e928120a63f3489485850d961be41bd8bff27322f9428982dd09f636e41d48d56880f132c070879700a63e342938c4b16f6239c41684071f9a2e2a203cdeb01ba1ea41c98167079244a420393b30b3607740f244cb80a63e3407087970726059c2de83c9096e06ac2658de317de2d7c46d88dd17b62fdc4458ead1d9a1e8c8868bfd0f8603041bb8b230d2249b416b82ff12e9132e0298f8d01c212dc0d587970b7a2f5c60091310192070c4218bff10564a043748afb05e22a4c5fb9019291e2f9406e8f94896f16f42938b8718962dec5c78bef11ba4f7c064858f0b22225c7668d5a81c303842e480530792101e3d4903f02ce0e4c3cb92872502)) (q (ReplayFast.packedGroup 6 0x279c504856d877a33ea26ac5b90c9a3b3c46d88dd1c5a3ab40df812d153a027c59e440594522af45c3940716c90f4626a85b90706132c32683c903c6002c3aa840513ce28ac50483bd164a29a4784884907a20dfc09189ff05e627bc9b7850d8ef64be2202c4d50706132c1e481e300161d5476788db1c5a143404f8405100e3412202c993131e171c202450d89aa3b3c4738f4911ba3ab42dc84cb0706002c3aa83c912c225745538f090a1a048c114939b07221e5c1b9855d12ea0c7c77a8aef2742047226ac4cb07062ffc5148abd11022e1a265c3c9099620141c181e309aa279c9aa8a2e89ab0e0c26583c9100a13542b686c12a021c564948b6e8d830f240f18ecf11ba3ab446d8edd0af616e40f88927153a2b1467c82ef2a3e04b41d182370aa63e84408456d93f23b3c4738f4926661434a808c0726a62c12286cabf26a62a3a26ac3c9099620141c181e3157a4d5460144cb9d2a0e0c26583c903c6002c3aa83c9100e35142e393450df200743cb8cd7275e26343bb853516ce37b45da850d19fd132e1c18a29157a26ec4df8cd70f6a002c3aa94b109962d9409693451a8a4dec37c853517ca21345e344cb937626fc3da8bf31ed237a4598438387920e0c40281e71a421b0426584d501c1132e2dc8a2f1456132c50444d58792079c1c188051a421b042dc800b0eaa3b3c46e8ead02de52242b68f0912fa048c603916309a915b61e481e70706348440286c124a2037477385ad1d9e239c416800b0eaa2e2c58b877b0ad91b065c39517180515b66f5854d9632396c5bd43838792079c1c185b90a9a28aca2489b724a20dfc3b4454d8ada0f24005875517ee0e0c2dc81e71d023b3c46e8ead0a9a3db47dd8f09018203240918ee7271e2c4c5a891630b561afc36043838792002c3aa8bf70ada045c0f389bb17fe28a45c38b6517f6468417b83831e7e26c47cc89b724a2227c5eb807f0d964f04170890f081e1c5466a925719d52fde0f383751e3a0b7ca4840e18b720f2476788dd1d5a153451b80e116dd15362a68b3c962f0f2476788e71e9223747668ead0b72002c3aa8b8b171e2e449a9816f28162b443ad83910452075c1bd45d19bd23da22b6c3c900161d542e885c702de1e5c9cd93c52032007458b41d78ab615b42ba81d68a9315243f0476d8e961db25fac29d171120be2dc8b251e1111f61e0882f070604b42c4847c96ff41b49b84ae9a31e20f24e8c75b1d09138e2719030883f16e420f49cd8286315a4e4c3f11cdd26461f88028931b2e0478b493d9eea072c756854515d124a60ac951e91130ef47da48518a3e554a414cea90fc1205e46293388fcb141c3a047c5a7c61efc9ef88dd07ee048c76694b30a751de60d987788b234f8c9ef94c50f7e2374091859107ee3b349cf87c08f7f03247a293e28f1f1d6c78a45ff8bfe1a123bcc3b921111da61708bfc8daf04f40a19086832716e42ef88db11ba2314263851f0b1e11cc0c985ae8817102c29d42ad81920ab49be467f877e16e43d394f51e1117363ce85b9077e24f4a7a95590f8a24d22bac59b03463d4225bc7a7077e12da2abd3c308f91536a54812d1f1112de096838308fb3aec1e785530a863e6a236c51f275619fa20fc4f70bbe237475688971d9a1efc3ad8697083e1f0a211cffb1c15107e7628fa107ee384a204c4090a750f563438db11e210ea6041905a871b16e4757438b97222f746048bf517d507c654e838313cd07361e08dae82a70f0467d40e587224cf2029c5cd2125002e07281cd00161b5c0e685730b7a014c6f188dd119a002c09a852d07ee3ab407281bb01823b0c3b48313034e163c0d18153131a28945c788db118a05bc9ef9051163207745bd80f10d7e12d45be84e10715002e0e68053001603940f88b3c839b014c0728b8700162d940a9c7a7077e04d42de8f09107a222c0d08ead11363b743f083cf0a860ccc07340538016039402985bd18062dbc63d8b9081cb0e3400581cd1bc62374756815301ca2894870831315860d160d18e01152d03966f188db0ae616f41e48a9d07823b8c76b854d279a2db436580dd05de400495d80e482a707341c6800b1ede03746f188dd119a3ab446d88c50ae616f46d28153026a28941898ec3037614b42c781a70ed20fdc1a294b513922fa4277838ba3b2131c211838a868b030459a8b2727be47646cb8b23163e3e7c59941539bc6237476688db0b7a26044c28b59162613bca5a945f16da1b4c36a86d10f3a1f043e183a902a507361c68345157a0f040058b65034a0c4c41e8e2d216a154c0e680dd026a20a49eb87e505de0e04365900115f50d160d985d700162d9409a89bb137e014c29383c91da605bca548b31053a52d44018c010f0649e43b383450ae215d46628c3306222f1c0c581891fd60cdc75083bb1ed63854109846c871b002c0298c0316de0e348708ac4871b014c601800b16de289460494b5166d0a8e2cd85ad23d908de54b950113fd05965fb836082670a94151860700521e6411b40a78ef23292005c32d014e155c0f8800b1bc6237475688db0ae616f4099838d0c9a204c0b28aa682670cb4053855703e2002c6f188dd1d5a236c46280530b7a0f240b789f51252263c4c98f7f037e07045f78a09024603045bd8b190726172435f8133100a107a099c393207e0bfc5ef912b0d56) (q (ReplayFast.packedGroup 6 0x2a0c5f28f6f01c226fc4dd86d70b0206cc9b98a5d18ae2f5c27381f101ba175c0b381b111861a4459882ff053a08dc2cc83bb051606749a1836b15f60e0c1788ce285172f3c621423783b245ec16341f1836201d407081f10b723dbc06e81b302ce16049c48a8313a6273c5f586d709de4dcc2ef8a5d11b6239c62b88c51e9220b45ee93f924ea0bc45e68fd7160907c60d893891805075e24186870806142c09e8e7c834306cc3da83b9127e1b820bfc47509c5038603a800b17da02342dc84f90192059ca6293df27c6069409188dd11ce2adc756882d1ede55c406e807129ce0bc457983991ffe4d0a048c0750792024419b800b0515024603a80910fb603841e48fbf10061822070c4910b7201d40d8800b011a4f8c46e8ecd165a26cc9448da929e2356c5fc409188823e3403ac3c9012203840f1807513ce054c517414b8c6640ba03ac0e100ea052c26a80e100ea10140a5c07501c2002c0ad817f102606842dc857b2a02257c4ad8aa70cfe052ca8c93cd05e2048c561837f046e143454741a18016056c0d886fd02fe038455e89bd137201d45c3809f10a624ec3398c010ef63ddc1888eab06fe0e1c57d924d166105fe03a80e10122300c5628889172101d6070817f00ea06842dc857b2a023b3c49381f1153a23740968ead1de204040dd41a180ea05fc0708b6508fa2af203ac3a5065a038418d83c903c6002c0ad80750f761dec6818cf30e960c543b6407582fe03841e481e30122200c03a417f81c202446018ac50e2a024422040e1812203845148a2f0b72348450490a3077e1e9c33f817f14020cc40d0888f111a3c3449a94f282ff16e450483bf0f4e53d433f812321460dfc005815b02fe171c3bd8f130ae2177446d888b12d905fe504800b0b9a28b2070c0911a4203840bf8ecf11ba3ab41c58d2102de002c0ad83c9096e25f4a4494a9034616e43bd816f037e075c2ba8123208615fc80783f70ad912de1e4817f1d9e239c7a488dd1d5a16e4005815b07161dec0b7809103ae410c7c08b0482ff02446018d21170e1e9c1df838b02de06c41e4817f070e2bec18181e70b4e33a20bfc0911806002c0ad83cf0aae3aec44e81230f16154c2a1883910fa410c0bf8bc701062bea1c5cd2101220e2c070c0e10122300c5c384b716c90e2e26b8ecf11ba3b3475685b91a4205bc048800b02b60f24a54859b034606fc091838b12fa2e3c785875b1e26075c29e857f07ee410ca44856c871716e476788dd1d5a52a40d181bf0246166c766880302de274c4e78b911812400c3ad853d03ce522460a8c4f081e0e2a26bcd21170e024420fcc03077e0f24208c8031b5d0ea62f786010a61024604884110016056c0d8841f0dd24da47a986c1075228245af89e6875316a43268ecf11b6239c716882d0ef22e141d485590aba15fc26b84df2736138406e902d155e435c5474779971e027c56143a98f3616642dc864d1d9e237475681bf02463b3446d8e2d09aa2e143e0855d0afe1d6c9cd853d07ee15b404f8ab3155e0ea4547456d96fa2de41d48ad0883f4e240d8441181222af41e481e303624e242b68b86812302440d84383883610742a58bc683630f24208800b0eaa0e0c0d88bff180e16e420f8abf12360f0449e83cf02460dfc23cc1e51eb1107e0d88bff0b721044603838300161d540b1841f171606ac33f897d298a048c2ee8bd90d0e2f2220fc9c7138a002c3aa8581036653c436b937314ba315c5998bd9296a1f1460241b180161d541c18411079220140d8841f08f216e40f28d070ef20f0454e82f719e251241c08a8f05f62a5a3bcc5b9158a2e9ca2488dd06fe4ea223ccc03039a2af220fc3c9066f079447141b187921044402800b0eaa0e0c2c08163083e0cdc23c85b90ef2140c17b8ba72892239c1bf8f49105a0674a6f93f901ba37c40ee93010b3606c411985371c6e26423bcc5b902c6048c0a1813d174e512446e837f1d5a537c9808f090466264ca91476982c634140c594df26020f2c1198d7b2a460b5c16a84cb87e60fd46514479980655545c3433780161d541c184110792201420f8479066e53c406e81630b02140c17b8ba711ce3d2441693f8866f2a0c00e8163028604f419b87af0ef111e6541801d29e20f2440289bb18062f9436b82f70da213c48b184cb1ba5107e0b185811f7e05143b485b90c12107c0d58ba7298a23744be8bdd1d9a3024abf8f14883f2e445c7841f174e2dec46e84791e2918261d286088ed3300c2488c01170e0bdc0e185c3077e1da219bd4f11d361b5c0c581f903e64c4c19b89828ed33de43c78bd688231da44178bff171610445af8abe88230e0c41789c7138a002c3aa858107922134440931f0822045a417c76900161d541c1858110921ea40b3879724c6414c9e286f91102048c426864d113e16e40df8ead11ba177c2768ab3105e2df244fc58124c6059c3cb93c51102213432687a920a61be45c38abd249e2f92440c7a90b8e2bbc9d68f12909b059c3cb93c50b02498c0a186d712222fec119818b17f921261e489a70792201c0058755070616040a281670f2e498c98f93c50b320474408ceff1e991da6005875526be0e0c2e3858102ce1e5c6a293c5131a1ddc9d58b6689970b646c343d18af22aba1c1c3c907a20e0c0f193b487a3132c1c183d1080a1b061e481e309aa) (ReplayFast.packedGroup 6 0x9d615e8274896f16f48c4449180624562241c60f28a911f63f48a62888316044e6442d809640121c8d3af207104fe1c8813e812f0e6c04b441f872e52f2208c5a30d19101e2bc8dcc880b1ff495643cf83ee534a1e6c6330fd50eee014829f05890ee63a988e8876737649c0438b8f6e4e721c3c64518cd0e0617f92b6868b13046e5431582ce4c32163c70d1b810a363c88fb08397350433241b1a4fe0c0c1cc82290f2623a40a1818927a60a3439092b683331e5c80c41538fba164a048c54900a501d694a8c4e808b04f49b9400b812201145c381cb18061e9c1df800b17da01d40a98fbf0b8e06ac2c089bf137606c41e48167068a2bbc789877124920c543438c57058e2af40f28f5903320dfc1cc8afb01320bc495e8f5501c62f92163c9bf137649240b38b87070e223444d838105de0bc45988afb073208a475082c718cd0e061c083cc870f0eb41d5829106224024843952304660bb21c0cb6507022bec1818d6e862b0d1403a8167001601145f681530b8e160418a82f12a422bea1a2c0450396300c0058bed00ea054c7df8091170e26fc4dd81b10246050c09e834517ae08ac5e3828b157a0e1c5f286eb20564af47f84387a706038c275841d1096213c75688c91e12161c263428b8286059c1458c4e868b01d40b38091008a2e1c0e58c030f4e0efc0d59131107a222c76e83ab06220d141788afb073208a41bc878b0fc10d160488045170e072c60183bf0f4e06ac898883d11160eac18885c100ea002c5f681531f7e2d946a4837f07020cce7508afa862b02440228b870396300c1df800b17da01d40a98fbf16ca171c0d5858117ae03242e08cb306fe0e040ce8afb012652ba0e5c04500162fb40a989bf13761b840d84153808a02445c38153083d064e1df841082a7101c2ea8153008a01d40058bed0b02147c4df89bb0792059c3cb839311c606740f28bfd1e3e333c047944e82a7011460085c301222e1c0058bed00ea048c0a28f0916ca20f475688471116226c497815318060efc78583cf066652da0a9c04500162fb403a8145080d0116048800b008a2e0c0d589ac808b054c03a8581012206c418a8045131e264c5c7819317221f145bd85c52aa22df495988dd1d9a3c2c3ad822f1e260a2c0e541938122011418a8b8f079206c403a81530bae160428f8dc308364c7c78f86e90b3216b45be948f09de03740c94337823a181a022c31500ea054c0b1858107920cdc9318797278a0d1498f8599022e14dc1c98ccf008a06721a2c153066e213403a4337879201d418a858110060cdc1a2438387ee416a1a2c1ab298a36bc1df8c0917ba3c54343875b1b7e2f3219bc075062a0f2440181530122050c0a2813d0ed10c560a980750b0216e404881b10b8e0c5419b853707ee1efc5bd868716f255445be905b00e202049a18ad0866f02440a981b1062a264c4c780750b72048c0a1813d27be2dec1158b7911f6237475681bf0346297218ac07502a606c47e185c70b0216e40d583150a6e0fdc19b83bf298a2f743439551179a2fac82d807101024d0c582433780ea16042e3815303623f0c18a853707ee058c2dc83370f4e53d47dd897d0bba177c2a1810510510cde0d594c500ea054c0b185810b7206c45ee8687179a15e4770837f033a01c4aa8905b17d50c5603a85b90362048c0a18f090cfe4f7c75689cf13a62f7446e822b11f62f32145c163028604f40c5828a858f0a841d9428baa4608cc980422b8d6607c628581d729b5054e0a983c903ca01d447189a703970f249b04153812201d41e481e50b7206c40a9898f13262a9c3708b911236204c49e9375079d054e0d88f5300ea16041e481e502ce054c2dc90a3126219fa0a9c0910c9a0f240f285b900ea06c456283bd02a6048c7ac837f07322c141788f551966037407180c917d640ac5ee4153877a16e478481cb107a15147169437220e510c5f5908517b903862e98799085902460f8807502ce038404881b1079207941458337058e171c94a8153078208ac18a82ff0d6a3804057914a862b2c8c06b8c788457059c2e3929521160c5459389730455054e03a816703e20f240f280e1058e171c94a828b02a606c44b0895d156608ac5588345298908ae37586e3036a08aa19bc28b02a607c41e481e503624e2403a816701c22b144e989cf17d6069437594c517ba171437192bd252a39ba145c15303e20f240f281b1271201d40b380e101220a2c16390470b8e2a5c94a82ff0d6a38048a580af062b1acc17f829d1d6a4ecc1cc8b88858f07c41e481e503624e249b0428b8b7213bc2ef88dd1d5a236c56281a51062070459b8bdd01820bfc35b914a82a707c41e481e503624e246018153157907c614581f11ede03740d9807501c216040d88a83062a0b1c19b8bd10f8a2fa47008b26866f06c47b780dd03e20a2c03a8a8301c216e418a801d03661b5c9b98a5d005605cc00584ef0bbe236c46e88e7118a225c4168337019224ac23a933924ea4d04084849f05e2184c1ff91dd290d0cde03a80e1051616e427781f11ede03742ef88db28be1b2c473882d1e9206c45418315058e007436b81670b022c8c17f92b727f208a41788ae4862b26a42dc84ef0bbe236ca2f86cb14260bfc4b942c7950600747b781b30b021b5c9b98c5714b90a2e0d9828b18023804598428b80ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x170ca7541498292232c9754291a2a61fb20fdc2451a3507c610c8423042d00ae0ef839729be059c0ed8581202e00aa0f4c5811ff634b4a9641b78f32344a0d8c00b174905e622081f08057077c0b18f30801b2cc45b281b1001a00ac3f58c03025a06dc5c383c31eee05e41e38311070a0cca0dbc12d038e30043d782fd1bfe06d40b981e1091d06c6006802b0fd6300c0968173034a170c3ce857711fe247c3f4883d108e38b4497902d1e161f0c06e875b0d222e1c17e829d076245ac17182c9058a0c9411480491cbe30a20bcc159034a245441a85891be9021e0058bb080572cc43f5800d010e1fa40158b65180605e45c3402b8fd600ac1cb8a2880571fac04387e9001a06949d78a29137e2d94601816700562bd460040878fd600340438a29072e28a45b28c0303622e1c1e187a7034a49acaa68d99107a0cc40dd913101822f5c35f81b7060e122c16480f705223f743ec41b7865e2bec0f482f512de2ffa0d8cc0318022e1c1e183b2810f1fac0068a29072e06c48328d450f5e171c3dd93af008a059c2c081fb12fe0bf414e8b9f227a38049198d15036e452c5b38237005241fc0608347171208cca068e53010e17cc3478e21024639cc2b484690d962d540dd84e115d107ee1cb81b120ca171c9d781670b020bf414e913d246607ec969926f0bee0fcc1f8801d251a14dcab4837103121f345c492b71c420b8c268846883630e5c60182fd053a4b4c937916b1002204c0d88123028650bc06081bb108e24bc60085c30f3a3c2c3e1875b0d22434ca96448b83d2339a1dcc581077107ee1cb82fd03f50ee61dc8f1282f306940bc43b3923e49acaa6892306723c2a1a3c51f07650c4e0058bac82f349ac685414b8202320a015c7671eba0c4a006cb65157a0d1c01587eb001a2cc2012d2fd204500360968173001a1e6c0bc8173001a1e6c3ff87e90b7a05340b7812d25a6537c6578c0307ba0e1465589bf17fe2beca5a82290fda2e1c1bd8df11e124bd406e80f1107a32e45f288c51dba1c3c38184c8801b05bc2eb812d02e652d40a5839502f232fc53f800d004a0bf46bd83e5183a31bc3d592f70a3e01f4080807f12ce2b346418add18220ae4023848b0a6a15fc7f591670fa105e61ed83d922a6123a0a5c14b1b460f841c2830715f5052e969906529be52d40b783dd02960e144df8bff15f608a475087ed06f637c408d92f501e232ac65c91630e1e32d20a5d2d307ba537c0b7817302f2052c971837306ee3a840138df125ea0b6c5c482c51cbe55a2247c173193a339c0a4804700824dfc63b444580162d121fdc00b16ed00ae0158b64878f18746d742ad9c2a15620bcc17305fa05e20d4c0c1114105e6657811b029732bc6b281491962011c631810118fd01ce1ec805387ae3412015c3470fd62af40158801180204b40b985c31662300c4dc89bd17fe1e74156957717ae1fa402984351e22100c343875b001a3c2c5028db3125a20dc42288ff0376069c0d480c707f6229c404807318de05e4020809506fe46aa029c12d02e621245e3402b980204b42e18b3118061e74abb87e902960f1c5eb80c90376211c4978f0b0f861d6c3af87650d2a1fa42bf843509ba04b45eb80c90376210c45f883d0fd226f44dc8c0302e62f94273849d1e6a0fdc36a8f0f0a76179c2cc859b14fe229c6ff83ff170e00ac0d580d3181a014a1e3c3d52b222e7c5c3414b8f3a26f44dc86fd025a2f1c03f83c717ae032427a81bb0b1a20f442088470d2a1a6476e88b3107224bc6a181791e16154c7bd83850ebe052c3ef43c7978e01fc3ce95770fd22cc4185812d02e61adc1e3848f10610f1e2e2807f0afa141c3248dfb01820fdc0dd883d10823b7445988391a8615442a983c70889123e59886b709122f1c03f830b025a05cc0058be509d6213c42683db0e4e1cdc2478cbb197232bc65b8cab0a6238cc90d448fa09631746358c63091e097457d48538f3a1e8c5c8484f9882412c64e484d996a412c63445778aee49e2424c07f106332fc8258c6e905f1e4c1938fda868f28a43f5882f157907ee2e3858102ce01146a2829d227a380468a8311036e452c5b38237058a00a406093110eb607eca06812303764d941a3482f83be0e5c9698b3090530a8416548138b02059c4748f130f261d4c1bb47ed872a40da03ac1631dca01d23f5c00b17551f760058a0e8f8b45dc5c447c18b0249cca3647b3a8d631ba3cdd0b10fd11e463cc8cbc8ef314d42bf8feb0ad91db600e93208ed31ddc9d64757853a44f470083271bd22e247e74479873211e238ac2a31c011b8635a8bf50c111b063e69229266919ce29487548c131ad45b3439f82c6410c2ad839f0726537c34686090ce51a3609d831d201119fe62e80f5192519cea0695228c130e4c0b181410276333c2b890872a4615a40c493dc8bdf06cc844444b889615ba142d52b015a441414245d381ae17148ca45d1a16e0b322e6c18b282517066a08666866f1ecc2cc95970b02051419b45a78f524d9a2d1c6d118e5161e1168c668aeb0e046338721040e0a1a2b8c163189d15b63d685d08ab3443c1db43eb89ca0faa2abc4ff1a31152601f925e8a8718dc36c44118b561042298c60b13b1048619681208a1b1c1490f43a987e60ea21a8c7b517e108761a8821c89c700bc3ab44d789321fb226ac35325a9) (ReplayFast.packedGroup 6 0x391422680d7057634dc81388551c8a217c1588d5d24b2371c2b587b2874f0e9c01f8d7b1b8a2a1406b80d301620b14423889f03a50e9e6bd8c6f074e0124248c0d3015a20c21d3cc6f1b8a35ec69b8251204e217446b885b115e035c16280b101a6012c6d984911b76152c6e3897f1b821c34a418e7901f60e9a4d4c2e1192d25fe95788308a9731bc128902710aa217c2a549098c1e36ec64b8dc70e0a130433c8df3121223dc4bf823904ae52744c8cbc31b4525fe3198dcb0caa353c21a826b1a691bce30786351cf223cc47a885f10ae089c0008dd68cf748040018dd681ab446c42a885f1c8a15ac7438d4f192e09cc94140a19a6e35ec01f8691018213844be8dc104a61bcc96580d51aba02844bf8dc70e3a419c28b86c7233210d433d46f392fa370412984e10d22030415c8d5d12fe371c38e91430a2e325c21a8459015219ee6d9911b0de6317c42a85b31d06391446e8297112e19ec24f497f92fa3704307825312fe10d422c91ff1b6623d442b911a92ff25f46e0870704a6143c8c884bd1b6637cc9b5911a92fb1cbc66e4345868a325a494c71d20cd249e307825110ba235c07d89288bcf34dc3078c6f1af6094428b871d1b8e18946d9948323fe23d442b81fe88ef34dc6bd842d1b6618643978517086a138412886910182479c3798c5f10aa16cc741885f1c8a237407d8897192e127c49384771b8e48049db888d1ab9065611c803f185a30c44b98dc104ae09046d18d4f030e49f403181950132114ca984309807e4b0c6ae86150cea25cc6e08309086a11646d9891503fe371c42e88d708b50c264b98dc1007e4b0c6ae85170e56371c31983092506026464b80631cda353a184c03f2586357413583091a9e035473685e692e71ce466e495da616341201dc3fd007632fa44fc239007e30b461893491aba227c6e0824704ba353c6d18063030e026422984612a61227e33a846312da145c287928300c61bf439184bd192e353c6e3920b2ace150a423cdc51af616fc6dd870f007e4d246ae8675108e10d444f8dc10e8e182c4ad8e4704ce353a44fcdbb1b8a472413f8db31c8e124c3a184ef0dd62b82423c5bf1b76257c3a3884704fe13fc56d45bf9af600fc6e291df1b66184c9a48d5d0b7e10d4231895d1b82325c386920b184a39146a7887500c6341417c930b079516fe6e285170a1e12f444f8c9726b61bf413f896d0e46018c2df496d807e48ba4b3c49318bd257e27c8bb892bb37146e0860b1af61c3402480ad01aa0ad46ae867512b6353c1708dc70e7e47fc319851311e612f4a97495b8c6a195446b8868911f460428b488d85b6353a2a5d3b71a9e03ec44644279a6e31bc6168c31047234a411f82550e72353c6d185130a2e524c1b684272a61116e37f91fc889b482c64b44199a6e31bc61884e112b636cc025888f1a5208fc12a952908b611346a78da308320db41b7854a911f012c30a8c6f204e217440c84f90a064b0c447869c92b734dc30a8c6f0876124c2488c5f115e08fc4818d4f293224fe16b8dc6927b13e40654809814a19d465f869d0066390a2becc6f101234dc63784350afa36ec22b8dc11a5203d464b92591b8e1bfc8ad46519aba029407b8c97124e371c3838633240221bc47b8650927735ec64181051b75239621a87eb0c26135c457810511d203dc4818dbb014a325c4728d5c9263189c15e925c925f135c45789030c2623a429880a31b8e496464b46499b8e19246ae492b8906094c42e88d701ee24a68ff8c971b8e249e38e9142923f247c12087b2923f19e460d81fe922b496416b8c971a9e09042b2885503fd23a601b8e4107f9239623182df1b8214c46e343a7874e325a3cdc10118dd1a0e16f8dc68aab187c2aa8dc109c6215472280f5192e49641688dc7240235722aac7350c361a0c6ae80f50a26325c268879a886f34dc637849918be08fc1fccd4f026f03d4089c2d5192d01760f683ed0af210dc1fc855500ba044c09b48e388720ff2465cd3703fe120c11c823b1b82353c30d93949187320c6bd810508d122fe6bd850f113e228607b8c96913f010c02f917f04fe026244ec63904fe3cea44dc8091905223e33a8d5c911b0b6c64b488985b2325a21ec6fd18de040c6dd87390e56371c21e884f897a143a21ec6711b8218cc637843d1b66392469b8d29204e54bc42a443d8c66182c21e95332899187e05280a30c3d213628b8849820636ea423cdbb1b8a1d1c24988468c4b189482e4847aa5236ca422c497092a37148c88db2906f1cc46e04835845a1ac470a483181f6325a404c1011af5187e30f8c968fd7125c24c8dbb0fb311646d947b385aa353a3cdc2d51b8e1b0c6a74699831e06246d18cbf0676239234acdc70c930b7c64b461d9b8a357433a8239050209dc1358dc10596353c5e786351cda325a149c85f1c8a445c1498295192e001c2f28679044e0e9c6e345e7815a325a2dfcdc71a9e19c46e5458d81fe03ec6dd8c6f0126145a0e9c1d31b7515f60818c6e8ab303e46dd4551807e4b7a0e9c10501fe041c0e944e7848e08ec1228dc10f6634da24ec1ff1a6d123e54486d114f1122e16b8d4e88d3145c6dd43f3871e368a1e3c5bf28490ece1e383b3171a2eba1e3caab15820efc55243b387820f0c5ba41d3992e074c641437185ae5322199ce4b24010cc630594dc865f)) (q (ReplayFast.packedGroup 6 0x1c3c02e8d370c2a122419a8d4f04760ffc6e380ff192e0b7c6ae86750d3a23f44808e4510b220ec0018b2087ff08ec30a949911fa240442f885923e2000459043359b8a35ec1108dbb0e1e34dc30a805d09120cd41e5c2e105ba325c6ae86751c5e482a19acdc51af608846dd870f0e8609a416d82c514a109a66e38dbb00ba325c26d84c114ed08866e28d7b1a6e0174244822119060b3419a8d4f04d23704386825323ca19c433a8dc705ba357219ac0351af6185402e848904762c8442a885d1c8a2064a37833484d301542318d37006a35ec30a805d0912018c1398ac7049e368c1b48daf1b2a09a4a42820310aa217472288191d1a0cd607b949b0c9109a60c691b6844337146bd8d370c2a015402e8489095236cc01e81d31b821c341298b2110ba206446b8dce83a734dc01e8dc51af6185406d8d4f04762c8442a885d10be391440c949b1b8e074c6ae883b000e47d20e9c2df23f2325a06dc06304e625b202ac05518de35ec06d80b2830b380c23540db80ba12b40a5405598de35ec0a58d7b18de0154059c1071b7501566e2805518de35ec02e8489095236cc30980b301b63704386825f290623e4a2540db9cd203166bd83cb07c22c6a059c05d095236cc309805518de35ec24482b51aba19d40598dc10e1a399ca2540b380aa01746bd8c6f0142371c2548db3095618e439180550c4231bc018861303e635ec02e8489185a30c407d8d05192e0b842688d4f00ae0914059843507fa22c440f808502e607840e8868508d502ce02a86390e46387a050c4a91b6600c4309804903e61224a4d88fd1202217c7228e3f276e0ff4a258d4f086a370431f82690c4234c49218669019a0ad42838d5d003a482c64b868100d200a418e8c1080ab31bc6bd805d00aa052c6bd8d3704a2122425684af1b7636cc21d8c5e80ab01742448d7b1b8a34dc30a8c6f005e0944590885d1032526c6e388551c8a217c0598c9700aa482c0508d5c816734dc6bd8c6f04a200bc590885510be0b846e88d4e81430b741108d4e80bb02cc0c2805d126203140508dbb150a13e452640c5814236ec06284351a6e02cc0c2805d089a320c01a861f150a0acc49e8d5d1046208442c88d501b636cc8e48dc10c1e47841208d4f05ae371c286811281b7186424a88e8818b02cc0c2805d089a320c5429191108a36cc53384fd087220dc53940a19a6e02840c28a8500ba02cc39a851708b236cc22989731b82144c270844d1906187c177869114a2293406286cb0e262a8c48940c58d8e371c06284df090a165c2d480db0d890316168891f1ab902860c28a8500ba02cc39a851708b236cc1f689731b82183c28984bd086a13842268c83006a07ac30f82b31aba24546e386330cf2247c64b8e8710de21cc42c8e3f11da23649c383ff0db61d8474187a50f1a241c46d83350a3901766bd81d308be37040c280a1008602cc3138d7b23be36cc306805d086a0314494821b1b8e08e413387070c6619546a788f30323217c11140c580ba10d40c280a123be36cc05984371906117c6e0860d1af60adc328405d950a143c0c280a1008602cc31384770436099c6a784371906477c6d9845f1b8235ec6168c2b185e30c407b8d05192e133c8268173032206240c18cbf0ade1e2c01b8a4b149a50d4062805d11b511de28b80b3014210dc64182b71aba029422f8dc10dfa1c746e3920110e623644278df288bf02840c280b324760b0449d80b312fa0612050cd7b03a634dc6bd818501662a140508c8308be10d42318dc10c1e24aa22fcd37150a061405980a1190635ec8c88db31196230c42b86fd0e5e21dc6e082531a0a0be41e483cb08b7063c0f34185830a116c05982bd14a5116e637845b1b76117c0818c8288bf061422680b288b731bc69b8185016611342aa8c82889b0afc06b418598de35ec0a58185016610de16080d6832b07fc6d9418598de35ec0a58d7b18de02cc5428185086a074c69b8d7b08ee370449384e2830b35ec0598a8503a631bc23b85e71b8102ce6e280b3190606146dd849714e906160ca80b3190637140c289731b8210dc69b82770086477c6d98499147a10f421a892e887b027404c80631a9e092c4c84437832a06144b98dc10166320c6e28437086a1fac22c892f1b6510de4b98dc10a2e1bf43958dc7086e08e412b8991013910de319860b1e86217446b8652830b02cc6418c6f030a0e9e07a8c96830b31bc0ca81851b820e9c12687b2874f0e9c21a8dc5030a3704305819524b2371c22d88f311aa18cc37f8671086e144c25e86d8886f065421b8303158d10de17f8194874f06540598c831b8a10f428b4185874e31bc0ca80b3190637146168c3104f21ce416a884d1a9e115c22f8db3093228f403e82491a0a276c6d1818529c10e9e0598c8318de06546e283a7087a21321d3c1950166320c6e284350afa10dc6d943098e4622720cacd7b03a606546378d7b0166320c6e28309059a477c6d988e5117e145a184c19518de02cc6418dc51af6293407b84990fd6325c6d985170a1e47248bf4195913602ce1d38dc5150a035c15882bb1aba34dc20c8bcf007e18740698bd3016606546dd8309089a3704120848b121111366dd8a85239211546d984d9092613bc537430989f228f20cac1950611106606b82bb1a6e0ac46ae8c6f083236ec213902710aa) (ReplayFast.packedGroup 6 0x320c15d952a856f09dcab182af0c5618b45638dc91b66092c7328da318b632fa089c2cf1aba3a1c0894273818a371c02e84890a62240c41289011c7e23f442f944b1b6609cc2388d4e84e7000c02e848904c60b3c71d8d5d0576320c052802d019503166e3805d091214c447e8e4510be000c69b80c51aba3a1c64b82d51a9e09042b541ed806a39ea062c05d091214c448088591a6e138c63788fd10be000c02a8d4f04823d0c8fd8c83192e0ac4a9540339b8a371c001805d09120314848862104f2320c0f68c6f28d6558c6ae80a5240221c441280cb006600dc65f8db306ba474c22e85c5045e02720f6c0032122320c6e3805d091200b413982790c4219c416782af1a9e086c41f8ac71c7607b431b804d049236cc65f8da307da184c1ac834b1b92088e6ca81859cca1d2c87640c59b8a371c001805d091234dc0628c6f0446320c01a818504e7532c6ae4269aafa032a0c2c05d0006371c6e280c5030a31ba111c2811a6e18543388489030a35741118c971d0e21cc40c94990d3a36ec37e92fa8447185402f928312da10d422e8dbb1b66526401e88ab07f9061669b86150ce2122416882cf192e353c31b81851b761c04a4c84c12a5e23f20c2c2810e724bea062cd370c2a371c0018185190603141fc41858c2a371c001805d044635740c2802f805e185424482d504da325c743886f10e6216471f88190406526434f832d1b761eec2548db308020ff43b38435214e3722111c61500aa06166a780c5847e35a202ac2cf000735ec1118dbb030a3704062800300aa01741348d7b0e221224257908d1b6608e4133860d0872353c31a865511e623d442f88a9044e00041fe4185886e031669b8d7b018a370412982231b76000c02e84890795031669b8d7b00ba015400180c5044636ec1348d7b030a353c11d87190c7212242578db318be10d499341858e3218e430d867d03ea09cc73882e1030903161118dbb1af6371c384800300aa017406284371b820adc6ae867904d212bc8468db30472099c21c860d12b6353a15bc2231b8e031421b8745000636ec6bd8709056e294221bc2231b76000c02a8d7b24760b0413440c5844636ec0018d7b00ba122469b80c51b82094c1e5c105190612bc199d2611b65031669b82231b7635ec06280d581fe325a062c2231b7635ec6e3800300aa017424483331a9e08ec0828c83095e03146d98d5d18be10d406a40c585722b1c14180c48667088c8628dc70006015402e8489185a30c416d8d5d0796320c01a8332879709cc31f81f50c3600fc05692831c12115423286670ade1a8c3c9865c8447000c111805500ba12b464184a71b6600dc6bd84890796371c1848dc10c1a10dc6ae80a5019623a44118821086a218c72282970bca11dc6a78247106510de1e58dc7000601742568c83090a35ea1e5c0030446189c02a804300ba12b464184a71b6600dc24483331aba0adc10d827b01890cce05283330195088e001805d095a320c2538db3006e35ec2448d370c32088c41188591c7e46f446542238446371c001805d095a320c2538db3006e35ec24480f70196325c05283ca8447000c02e84ad1a6e320c2538db3006e35ec24482231b82094c241863310aa216c42f882501ee032c64b8007014a3574113888c8447000c02e84ad1a6e320c2538db3006e01546bd848908c6232c42a885b10be209407b80cb192e001c0528d5d05b6353c11d91f0800735ec1118dbb000609a60828c828007088c6dd8dc508be37043058d7b0e1a0174244800304d2353c123863501fe10da1e5c2df1ab909a61e58dc4807754ac64b40039b8a371c3388223218a117c3a38dbb1af6370438680550006010c0f9805d091209a429880ad00be23f401488d50076353c123854309d60f3201dc05f1b8e010c244826701324b7c21a93e5007603cc6d9868d1cbd088e6e2845f1b82182c6bd870d0006015402e84890322320c22982231b8e11dc6a782470c6a08846ae848585be2282111cdc500ba0154001845f0322320c2298d7b1b82122429888fd10be11dc6a78247044511de021806304ce0262229c0551af623943ec41919b8a370424484a9032212ac3058d7b0e1a12242298d4f048e18d41108d5d056a118413d8ac688c30ad40624453808607cc6168c3100c6099c1708643013202540b3850b0a0a114c230958d003a15bc70b8daf12220dbc73783b324de03120c8cdb31b8a37046bd8dc708ee353c1238531032223f223bc0431b8a35ec03182670132025421a803b8c160f34298825d1202368c71f818d0075117e001805500ba09fc22f84770c720c246c984b488ef117c001805504fe017423b8743096a117433644779af6117c6418055000609fc0218463114211ae02f809888bf0154001923b04fe188402181f31b8a35ec02e8489185a30c415a8d5d0cea117c6a7846b061236ec38784770486368c86592ff219a372478a8cbf0c22474c34e8db3120238fc53e44779b8a35ec02a800308d60c246dd870f04fe290c3758a3f09de2902184c463061111ae6bd800300aa48ec15a8c31185a07cc021862104fe117c6a78dc51b8e1c0c2358743148609a4121805f12ba368a235c055245a25b222fc06301b618fc04c809508aa11940b3856f0cce1e4c84c4437992e0b7c19acd5d044319d47e58868800737146bd82211b76))) (q (q (ReplayFast.packedGroup 6 0x532411f824118de370402a90f7219a4f6a13ac2751a9e0aec71d8db3212237046e280d7220a122408992970e7a31bc2858d3484eb09941858ac704d3014ca64426585fe000c0058b1a84b714045db42258cea21a2111c67f18f9087613283e083db176c53c410583da0412101c5c51a8108063108e5c83db041c0808c80830718e4310866a806700cc63480ff187103f607e8c8c812b010c922406781e6019c730406180c2061c04a818307d107ae8df95930745041661b810518d106160c28c3701ee30e20c2c0fb020231d2033c06701e504a6284801d0cb9044672c93b681fb03ec62040f981f231ac12d8d9e81f3097c12e8c62819718fc1b6836f263101766b982571ac900d601a8c4d04be34ca01ac25304a231aa000c03511fa240442f885903fe2c846a6800123e100de30a91e3204d00d630a949a8067041c07d8c948007000c01980370e3e00d44988c6f01f2370402e824d091501760018037006a24c4637805d0196320c0c2805d0912000c0198037006a24c4637871f01f2370416b82011a9d03e631c8514819724c46378489095e42448468db31b82098ca258d4f114e18d490440358066000c01b8d37006a08e416b8d4f048246cc6e04055807e061a01acd37006e00cc001805d0912015463780cb0252357407c8c83006a07b441188591bae07fc3078db31b820a0422e8e7081f30b5c6a78d37094a0afc16c8c9701fa370431a80f928c6089207ec67d0e3e186c31c8281246a453c2af87f109b21bea065c0370066000c02e8489094e12b46d98c8305a635740f6905903fd0156019800300aa36ec07e888880ab34dc01b805d0912129c2568db3190618640948d5d03da41648f340378066000c02e84891b8a01546e0860b0226320c0658111047207ac63782d71a9e092c6d180371b7612d4385862d2ac64bfc4048d5c806f00cc00181eb18de032c0218111047201746e280551b82044c641848905b20b4c64b8d5d014620ec43888251cf600dc3ec843c8223000c0198dc500aa04446e041eb80aa370402e8003006637140898c83074e000c16c8032819701546e08033000634dc06582410915032e02e80030066371402a8dc10226032c64141138c1612241698d5d03de19d40f58d3700920aec10182392482085c71d8dc91b660fb416b8d4f0c6a044a101c1eb1a6e0b4c6ae86750912080c63782d71a9e18d415d82771c7636cc9828dc905ae353c1698d5d2a56325c054822510c221b4454829b1cca0e94608821d197d080e16b8d4f040610fc6dd4203891212a4100d2971b6507ae16b8d4f0482044616b8d4f0c6a0b4c6ae86751cda222202acdc50066000c02e87250c7201546a78059190607ac2d88111000600cc1698d5d014a0174244802d04d107ae02e8003006601546a78059190637142448d37025253346ae412980060b4c019411198de0c2422e84b4819712247a1885b104a07b431140598c721c946e28489212234dc1698d5d0cea032c11c8371047e31bc16c8c9700b602a4475886f022201646d94111807a0442065d0911a6e0b4c6ae86390e4a0b6464b856510aa409c0ff8c6f1b660a0402cc45d00b1015601982d7000500ce001805d0912371c0198055126231bc0658dc10252353c126813719064a5c6d98185894e212209bc63318de122425684af1b7636cca4187050c1a4c1ca254129800600cc02a893118de098c84681371905032e001803300aa24c46378627057a371c02e8489212209e441f8c83043638ec30f802d009a36cc65f83ed019635740f786790252353c31b8057029e218490682491b4609d41a58dc91b2a185c0c2414f83de0fb443688a9101a0a6c7328115074a37244828d94825300cc74580028197015401980032122320c16880cb192d03e63078489095a12bc6dd8db3007a238a068c619007a08fc02b843b28ca47c2065c73101ea03e46378dbb05024bea02acd370066017424480cb1b82183c02a8d5d01a2353c1208129190607b482c91e08253122425684af066636ea068c033025231bc6e386790446000c02e848903d612b416a803f12120342094c05d0912138c42d8825115e07b4a25812880ab34dc0658dc10c1e00cc6e3800300ba0b4464b80551a9e09048fd886110ae07fc8f081299b6612bc64140cb9a6e088c0198dc70006017424480cb1aba19e4094814f1a9e08fc637819503d7320c30f8200832b54ac176414f8066186c00187311b8e017424482d51e6e325c21a8e8710de21c471f882503da320c2578db3007a18641fe41299aba371c563828104da31bc6a786c3241a320c43084af10ae0652065c003006634dc111805d09120b4464b82b3059e0a046a78ac700b65324a4b8c830c3e00d40658823022236cc2538558822338fc42c81eb07da1864200880f0406149c0888129065a053c65f42b380060b4464b8c6f05660ade07a8c828567000c01982d1192e0174256827381fa36ea111c0331b8e000c02e8489057e0acc6418d5d0c3e19e4100d3b103d9044e1258da318b60d2c1118cbe818b016c30a8671091247c443081131b66031425487011b75044e454863703d60fb401e8401117a080429387610e920cb43c38dc8818b12a416883451b7500ce6e38dc50006017424480331b8214c447e89011c8a38fc062827318de044c6a782b71aba3a1c9008c97014a) (ReplayFast.packedGroup 6 0x4540c1403b9af6320c11c80f7192e00ec06ccdc51af6320c001800b1a6e3d0c16f88571b8e21dc38182f8807335ec6a78dc5047200e46e0870d01b2325c02d8dc11a9e08e469b8289050e00fc1d086f3086a413206cc0030016017a01cc0b11af6371401c87030e1e371c6dd82df192e036413e846081b335ec2168db301f631bc8a081d2807335ec11c8139192e044c637828307c1001e08c8d7b0006002c6e280090472357433a80071906476ca678e451a6e040443a8c6f05f209fc1634007823235746bd80030016353c6e280090472001c6e086350c161c3401c805f044231bc4928c96800f046400382c50002002401dc27d07c1001e08c8d7b0006002c6a78dc5001208e40038dc10e1a00e402f803b18dd001e08c8d5d1af600046a78dc50012001c3878dbb085a36cc06c8c97072a0a1206ccd5d047201842b28c6f10aa09fc24e40078cea000c005823905f204e443c887510ee325c42c88631c8a2304a9580ad052e31bc0039027044e34dc2f180490912036208cc00106020022000cd4f1b8a002411c80011b8218d408c8d7b0e1a000c0059210830703dc64b8003001631bc0888682807337146bd870d0006002c01c40d58006002c995406181f635ea000c0030016002408c8d7b0002320c58d82cd04fe1e6a000c1191af6353c6e280090472000437e87030e1e371c6dd8639085a36cc30980d504fe09f46378e2100ae00c421a80fb00c103562168db31af6000c005800916360b1416f8c971a0a03ec0f38c6f01aa1632000cd4f000209fc63780571af6000c00582391cae0be2000cdc51a9e35ec09c8c970006002c11c8d3716360b140898c6f179e122416f8dc700020ffc2168dba8227000c00581130d0504e611c81391a6e09fc0a5c0fb18dd04e6001800b0c2a0be443c887710b2218c46091e703fe47dc6378db30bc612248e441198006002c9958008822b09ec1f040f5830a088a062c1190a6d016e05882b5220901663d49148801300246e28d4f1af601646e0824700b604540218ac7018a320c16480f7192e0b7c2358dc7086a1fac1e640c59af637041238ac71b8a1c3402d81150c1603d415a8dbb1aba031433a843512b504566bd82471b8a1c34001800b1a6e2b1c16686f305f210d443c928310c63fdc64b405b9af631bc12380571b8a1c3419840598012353c02c805a81ab12240e940c5a5060352030cc9709a2144c24483fd23e6229a02dcdc51af6000c02d8c31185a002c3368435018a31bc97d845d08ca36ec6d9870f0926259c56b8ae31a6e410403094e0818b37146bd800300b62b1c00580c50402371c089c703022103166bd8dc51a6e0b14813885510be4edc07d869480b708ec12282431a6e31bc6d1862121964bfc65f8dc90cda11742328db30a7619ca02cc6fd1af601646e087470e7e091c02d80c501ea320c5638485059103d60c885be818b35ec123800300162b1c16282df192e017e72c8ff680b71bf402c8dc10e8e18d46bd824700b631bc0a58d7b1b82091c6e2860b0c6a1d1c37e805f086a142c32a91c511ae08946ae405f809235ec6e082471b8a182c31a80fb192e428444782b509120cd202dcc6f1b8a182c6bd8d3709c62b1c42e82cd01f6235c64b865529c6520a02ccd7b0006002c02c805b18de017c3918dbb01fe325c3918dbb0c72364c6d980c5030651ac02181f3158e000c96f80f5073a0f8207ac7231b76371431c8d931b66124c005896515a612d40668d051cfa1a340f240c5958e371469b82cd12ce10d4941405f9af62b1c37e800300161d0c6e38463294a325c235928300860b3202dc6fd0222371c39180b280b335ec6e280030476091412184e71a6e31bc6d1832d06ae0d2c0218621219632fc6ca8dc9022a184402c90971b76364c3358db308ca124c294853b027205cc0ad4059986230b4231866b219a061c89040399cb211c2004c0090072016402d8c831a9e371456382af1aba19d407a8c6f032a010c6e086351cda325c02f8099086a1fac1e680c481eb0bf4001830f055e030c07a8d5d192e3944062c2d91b8d016e6a780090072320c6e28d37158e0b2c7a1885510be0b44062805b192d031616991f11b8d0166004800300162b1c1858ad88013016401c8c831a9e37140048c6f018a044c0ca8dc10496014c6d141958c424bec100866d2ac636ec6e3845d1aba1c044058db2822700e46a78269018b320c0048c6f1b8a0c3c0628277055e368c6ae824b014a19d414b8dc110de19b471f843508ba135c6d940c5990634dc165824105a2370464b92fb0ab100266188c2d047e09341248d371b82368c28a863d0c7634141eb800903cd016601c8c83018a353c0898c6f032a370412580591b45065617f923a822709346e08739109103166a78d37299208fc63780599a0a0f5c22d4055988231dc0818cfe807309d401c8dc505a6371c6a780b10562386c06b9105009600fc168848900aa34dc6d98c6f192e4a5c11f80c51b8100e613a8dc51aba00e417e8d4f01ae044c69b80592a562b1c11f8c6e822712246a78dc5212238ec6e08db3252e044c0ca8c6e80b3353c69b8ac70482370402c82ec80ab1f449208055158d00e66a7800301820bbc18782bb1a6e00e4a64823f18de09de22d8d048073002c56b8ad50b72140ca7384510aca00e442a8b2080ab34dc6a78c31185a)) (q (ReplayFast.packedGroup 6 0x17464b82e11b8e04040838c831b7612b484680d70e5e34dc15c8dc10c1e017c6ae405d829635ea025c0310dfa35ec63780030016000411c805d0096371c0808107190636ec25694e301ae1cbc6d982b9058237043068d5d00be34da025c05d05c200b2018cd7b005a31bc0188dc104be012c02e82e11b8e1c1c57f405782b215ec814404b800200b402e82e11b8e35ec63780311b82097c0808c83015a04dc0698049051d00c6000861b005a18fc3338061005b00b4182802d0dfa353c6378003001635ec12280310222371a018cc6f005a35ec000871d016500b66a78c6f000200c40168dc1049a012c6e380a1192e0b446ae805719060afc09b80d680af093430f8e5080970b64065402d8062221c6378d4f00ae000430d80d905a2357416c8dc70cf202146dd804b1906187c01686c31a6e0af410d8e3b009a36cc65f8495029e341443083d7241a09246d1404b8002423415f90a101ae34dc025848901a236ca042c00105a2357430d80030016021464186c31a6e0af4880821b065a013465f8d0507ae368c1248177241a21941c440d98062032e63780a9992e02861398001056e0216256844c8063353c6378003001635ec122805d010a371c9db810710ce36ec40e80311b821c1c08840319af6091402b80010202320c2568030810b01746378d7b0166000408092051905017663788311af500c6289851701e210d422b8db3006202140b98d7480b703c4287403d8ab629ea01ccbad00162a2201bcbab00162a12017c16903a900160828c5d18fa040c6b840018002001401782cf1af60b6c64b80f700b6320a017c02f04520002017cd371b8a00bc6bd800500020b746e38703006e2b1c16680c100722be400185b91af62b1c30a82dd1b8e19c4381800b185630bc17c869b053a21e443b8acf10b223040d587a3221a381490c949b107a4b3422840399af60b7401c4037806e371469b8d7b05ba371c3388703049e09441298da318de37041cb863f06d2364c6d9803d00a636ec3a184931d1e446471c405388c6027201bcd3705ba000c0058b1b059a37146bd80030016371c381803715ae00e639f874305b6036c01c40379b8a35ec6e387030006002c58d81f5049e09441298da318de3704031836f05b6036c01f8daf0fea4aec1b684cb0e8624441d9402f800a0b3c00040059b8a0004002802f006e35ec387870d0e0636ec6e08dc706120b8401cc83118dd00de01780051aba3714000893f0dfa19d437f87011b8236ec31f82d5212216c464b8c83086a115c0548db3052e21ac26b402f800a1bf4001800b1b8a000469b802f1af60b14387870d163636ec6e08061158e094497d8c6e805f00040178dc504da370400286ff127d00be01780a1000224fc0178d5d1b8a34dc0298000805f35746e28d37000a000c005800116360b2c01b8ad5127e1bfc3808dc11b76036c637802f083100de001800b16360b2c000893f1aba371469b800500021bfc3808dc11b76036c213802f18dd0016000805d000a00dc131821c806f001411c805d1b8a357433a80030016000469b8615006e35ec02f80391b8d018613883e080bf0be443c887510b2391433d4039807209bc1f0403998de01844d440378472000c135830718de00dc2448efa800b01746ae8003001637140008005022635ec02f82c901960b8464b920b01b239146e0887505f2097412f8da318de00e468240cb822637146ae805d000a35ec065867503de000c0058c2b1b8e03646e0860b0c6603e457c89690d360be443c887510ee23dc47688d50526230432a879f1be606aca4d8579294d03e66bd825d04be368c6378397012a000206cc001000a032c06c405f9c762b1c6d9805f0092490c10b8dc104ba0fca065c1131af6001402e8d5d0006002c6e28001022a0b2407c82e1192e482c722887505f203fc07d8dbb18de1c8c06540f981f20f8208acdc50cea38ec6d98613022a0b8464b920b101621cc64188190d3a122406b41159c7636cc6e2873f2486017a089c05d060a0bf4599405f9016320a002c05d1b8a357433a8003000234dc30a805f1af60b14563824f04a2094c6d18c6f1b8218fc1cb83691b26365460883b11b6600144f982992275017e6ae8d3700ba000449f8dc500020284029c05300bd028617e8ac680bf368c12a82d518de0f8c64b8063183a3a1c65f886f0676489a02ec00104523574001800b1b8a000402e805f1af62c6c16480a105c2325c9058e4510ea0be407d80ff18de36ec18480cb8322227a050c0030016000402e805f16360b240508da301f22b5c6bd8c31185a341422d8c6f04be041c6e080cb1b7503e66188c2d0e7e1d0c065c62101950286001800b1af600040508ad704ba370406cc63f19ed02866e380491af63714000873f0e86036c63780a10921017e132831300050176001800b00022c6c16282d70006002c6ae8d3716360b141658dc70006002c6e28b1b0c2a000416a82ff00ba325c56b8da3241609544378d0518de216434c81e680bb000c0058b1b1b8a19d400082d505fe325c5d48e8710e6341440c845b0d3a122420c405181f235cc6b2826118b900ee02e8d1e8073063c7f14035806a347c62e82591ae500260718c92800f515c028835906ba07aa000c0090472000c6e28d4f0016000408c8d7b000e00e4641803b1b821c3402f8c9701b2) (q (ReplayFast.packedGroup 6 0x1fa40ff865f163107fe2dc8ad100fa07fc5bd84f9019255c20ffcad100fa55447888b7d16f202740ff864b00a107162bd936d11ba2334756898f163204bc25b865f27be06ec1fb8ad116f60304a1884b500a2142c04e405f871e017a06cca0900820c141c781ab0b72531450e89ff2aa22884277943f11b6237444581c480bb0174801408d89f2468a02fc57b0b7206ac3d1919d28663b3c0c88bbf0eb6236c46e812301860d8c4458ecd06221f0c36483ae80bb3bdc092404180821fc402e8c05008202341c7804104824b4c06c805d17fa3a9402f8b8a8483017459940d980ba16e4503824d287e236c46e89fd11163ab476682fd1f66400c09281230eb6097204ac38f06c502360d990c080bb0e3c06c808d00821fc417e8ba711ba2334005879702de537c5fe8377063a0c7c0cc81b704660074a91820f012a082402e8a2d0a5e1d6c13281a985ba0b6ca4740d98082562c1c780d8820f0bd403940d9820e140ca1f88e7105a023402080d905fa433c3cb816f29be2ff41bb831d063e06640db8233003a548c1078ad105ea06a2104c77d028e0d9a0d4cad100fa043c8d180c104922dea0a7cbfd1bca0f7457e9588824b06ac88687a30f8606a41d74107871e041a039c0731f39041e02080d902de113c50440d98a0650fc46e8ecd1d5a236c445808d0b7206ac8868fb320061e8c3e180c10246363a046d0f3174e237c45988dd1d9a3ab446d80410a061fc42dc8b3503861e8c8868fb30f86030406380c30d221a4c4ff808d024a15ec2e585b9029625c459183d50b8a2c7ca07807f07ee416c2218547084241ec08140958c0e3c6c82986890cfa0b1202fc1ab1d9e237476688db111615ec2dc8bbf0f46091406087c3012a1a44ac180028083041c0a7805f04c603641c7804115fe3b3c473882d04c601f41c7816f207e0bf44e3827d1f9e077406e80f117ce13bc08480c101920b345ec82110481053e06c8b32820f0364400824b1665036606c82fd029e017c131838f008205bc81f94b5020e2b444c9807d05ea09f475c8fcf20a1041e020816f036e537c81f85030bae06ac80a8755020e25ac13e856d04863f3c108866d013a2b7c0ee82cd0c5e538c63441079d9e237475685b900fa0bd40df8c5d024621f404e40d9966e017c0a7810706020e6c76788db1dba27d406c82090f161b2c3ef87a71631041e02f814f13ea2c642818ecf11ce20b446e8ead04c616e40d58ac712ee01f417a91a3037e2c8c083808c8207170c08141d787ea075a115d08b045500f6182803c85130bfc468426785fe41e2111c777044502561338094850f3efc8094285895e1892141c605075104ce0fb81328503141437b427f9426255a13ed4df1a2909ee0a2828a84f30e4c6674277a50e327a13ac4cb05cd075e22081d684571104115427385ea13ea0b0c52502c109c629185fe84df1804584426d82de4392135c1451b41010697c924d023607e481f816f1b22410c020855b04d24a140ee89a31895098e3ad877b04490826750831d045205bc0db94df20020b9415582690bd60822083c123020e09061c7816f29be06dc120414fa1e2098c02f88011ada2cd456382f51d9e237476685b916323bb43ad814e84d303c400e908684cb083c1b380470585098e17e8801298109863dc90ba84bb0e3c95f405f80be28aa126ca1b09fe13bc50a90fd143d017e1c7805f24de27fa02fc24d13fe28bc5d388db05fa05bc1c781b729be40fc4a38de904b237c40ee8fcf0d82083c1a9805e84b3037407880611441093640089ff04970bf4a6042498d7a0b32122c1912866048c6aa42438a3e40fc3bc42418f5a41d211fc5a316f9053e281816f000208fc038814e847f068c2cd8ecf11ba3ab42dc90e9000206fc6dd87e9013a11643e7422790023412112c9ab0fd104162c181048447104c8074221955a3f245d9421d81823ea20e9c3c103a5086e0058a5e840353145ce418f831e2cda0ffc4e9114619bc7fa41eb9c6a0b6c345907306f506562b9819483ab537c8c5837a83a7226448d8e2d1dba162c2c49268832b04bc0c8d47126d9063e54b8fc914a5061e5078a83174106162b98b96830707e40fb8351131105a62db8eb2811b05a4046416d9022248400e416983563dfa0a7d0511d71052e1f7851b0205044e28f8581028a044ca2741399bc650d404241378a3216ec45c4119828a041a08ac1df1bc9044e2bf840a807b1ba450987fd0dd23e4486c88110b3200f2088c57f0811041e2e2938c820b0e4c0b38141011e0672081c7a30356164a080c79d0f4e298207fcbdd143a2ac45948b7a81f7002c53a40f9801629b206dc1ad14b5021e0438a8a81b305bc82140d589e23ac2068c1a51541032e5468f0714bd02ce61f8cef04b23322056c54f102d02a68a9816c81431be453c408596f21a1c5c140838d2e0f1a030c4f128f9017e6f0952280bb056c23e404b80fa020450b403194da020c4ef402d80162912000c003000a00b4187804b1b8e0014000803105a2357463782bf057a320c69b86c30f65012e00282d9006331bc0548004805b001400180d4800b000c63780011af6040407d81071906325c6dd8d05095a079407885128007000c01682d50196000e63780011af600c4025800304a2097c69b8dc1211a1cbc0024003809600c437e8d7b005a31bc001800b0002) (ReplayFast.packedGroup 6 0x3dbc06e8da51d9e236c10e8b6e821b03d403f8ecf11ba2334756816f0af601042eb810d072a1e4411483011d421fb4768801f004e06bc6f891530652046c06e80f102ea1fa409789ab096e1d6c1fb817d168206aca7d9107162a030482b8b5282fb3b3c46e88cd096e0fdc4d5875b025e3ab446d857b001605f40d594fb220e01e40609057169e168c5a6417d9676168c59c417586f6156ca6f85c715de385c30382e5054207aa086c0f500822cf40d5838d008203d458982fd024604bc3f48ac916d201f428182f5048235c462e8b5122c6141404e40c78a0655aa03fc1ff00fe031c07a812d1d9e043459a829d07622a4c3db8599275e237c41c8b63050606cc020816f1ede0c941348b03275e0a7418283950f223ffc0be86a5046d043607a8ecf11be20e4063812d00fe07fc46d8b63166a3dbc6d280dd021a2004149410d96022c1c2d18aec818f01fc0208b6c80ff07fc0ba81c501ea3b3c46e8ead025a06ec06085b91f423b343e1869123ae23fc0d385770fd2323c3af87650eb6237c41c83a511ce20b444188db1dba071c0058f6f1b4a03745b193df018e2cdc593810d00fe2c8a0e2c17503fe01045b78f6f01ba36947698283060a03d476788e7105a236c76e8041038e071412484ef28be1b2c5098259162509267b780dd1b4a05bc14181b305162c344bd86cb04b107161d28ecf11b6002c3f4814d038a04bc4d5829d16b226044c287630eba13bca2f86d311e221cc44a8295078a32a20bac1ff01ea3b3c46e8ead049204b40dd80c711fe069c647875f0eca16e47d08ecd0f864f7c46f883916c615ec1d288e7105a220c46d8edd038e002c7b780dd10020a3c0868887160904362a9857b1dbe1f7c1e288931122216443f88c11bae0c64a4d9499068605d4086424983fe03d40208f6f1b4a0374400824916d60a644438aca84933b3c46d821d96d2168c5ac41ff81ea01040ff8cd916d907fe07a8ecf11be20e402081ff025a28dc647857716c64f7c3ad87e915a22dec0b78229072a17141b9837b0ab645ba0ffc1ff008203d42bd8249008203d410e87e9167a048c76788dd1d9a15ec8ce90030eb601045a8829b07aa389214dc5b916a255441ea85c516b22d241c1853c83ff03d476788df10722374756804103fe04b451b8c8f0aee23fc5b193df0eb61fa40d18b1915a22dec0b782fd04521fb41ca87911e220774008904d1c4107fe0208b6f100203d42bd804103fe09260c88b3c83ff010407a821d0fd23b3c46d857b024609240ff8df10fda2b220ffc16f01ba03c4564839504521fb4750837b0652156c74485c503fe01845b44249808203d410e87e916260bf45b4807d047215ec17a8b3d049231841ea809c853301f417a8eb882fb4ebc3f4814d0f0626ac3a78dbd02f90a4e1ca91aa851f3ce4038800085171e743ef898713062d643c586e325722d4471291651691097612e8a371721097676788dd1d9a3ab42bd85b9168208748ce8191221a400c3f48b5302462c54060875b0b8a0f5429e86b727f62d2c1fb89af16b908760ca8b3c81eb03d40d98f7301ea06cc10e8e0113fd0876517821d145909661828f6f01da05bc549829d070216643db83b1046a08a419286a52a462e248be82c4843b03d47b780dd04ba0e940e385b90016250c4a28da5144213bc2fe943f0da21b5436988db11ba231476e8ecd284a3c2c3af876511e222541e2901b0a9e4ce46db417d840e0ab2041c17d010503d650480f50fe20a3a07aca09145e0a2c14780f5035653142dc8a1d2aa2288427785df043a1ffc50e89ff0d664194185912b0006432c3e840f5945606aca6280410b722e9c46d88dd1d5a3c240e08123018228744ff868704b20bf46f880f50fda0272147c28b04ba28b40d594c50b7228741ea8a170af223eca19819111b6237419c89ff11163ab476682fd02490a2e3f48a0904ba098e09a8cac84bb0104500424b946e2dda124cb3d15ce2d420ffcb5b16ae2ce45738b4c82b71114020c24b03fe0104005825d02b6262c4c48a71008209740ad800b140609240ff82a329510926005875b0ef626ac5b9415b84ba05bc0ff804102b61e5c9e294a90332166c3b6415b835609740ff80410016092435a94a905fe0a0c2d682a31ed21d6c0b5815b0a3226ac4a08a110f4e079ca4480a9141a2f7ca538a0a84930974020800b100a52a41248243141d0976020938f10061612126ce490ba1092e0d98041295109262cd8f2a84871d6c3bd89ab0ea907fe00580411635017e6b6828307364ebc0ff405b8506537c32f40418082090c185828300be1ffc7b383d30d6a44cc624877306b60d641a7912b224e40240fb82a1019e420ca1d93350e8618fc32e805b05d5017e020824300be09249de85b91d9e2374756824b03562e3a125c283071e537c0b781b7048a1a94185924b03a2084416680c1037a53ec09187e90efa0d9a0e8c2830d4a181c84182a103a1092602f8a2c83a30b1416482e9041e03040e88269037a048c4634245863e2cba121c041060a017c59a87ff298109066ee91a7011907fe549901f106a418a03fc5c51e222c7c03f8d4320b6048c94d41c5801601e202fd0f100bd036638d93372105017e02083051db6010437e83050506036402f838f07c205bc2bd936d11ce20b446e8ecd1d5a263c42985b902d21f0c3ad8691038a))))) (q (q (q (ReplayFast.packedGroup 6 0x132c1f08801122e0aa48e3933516cd01be077806e834f010488a41a183f207cc0b240798ae601e20cbc0411532289455441958cda199c73a810504220eea0c3c041154d06167e4826316dd060e2e4828082a340fc35f86ab177a0b341648211053e181c70481b6824b01040ca89e680bb0bf402e410da02a27a202ec5b900ba0642020c04102fa2a0c2dc819709de177c46d88c5005605f40d3837501ba06140c381a102a2045c086800b030606cc02085810a3e175c5d88175173a171409285af2a122e620a8c18500823efc0a88f8d02f906160c381851f86069a0c2c1850056002c5d28bb1144a2d120c2c17d00823e340a8c1850056002c4d08150830f00ac0be800b030e069c0be802b1ff9069e015800b030a2eca0cbc00b00562e820c2c17d030a00ac0058187a96a2c6a0c2c17d0fb64ebc0a8406f885e01ba0a8c02b00162ecc015818502fa021c02094f11506007436b80dd0b0200ac0b985b90016061c27785fd0da2065c5a2815102ea1a1c5ce41978b7201040b9802b0016061c27785df11ba225c541801d29e203740b192890bde11045ce80c908ea3e5c58d849f05de34ba0c2c02b02fa021c020818515060074015800b174a15cc877815b1689061601580870b7200ac00581850bba236c462804129e203740b98ba51732061c877817f00c22d145ce8bad25123a8c58d417d805604341fd4125916e04920bac5b90b2105462dc800b02ea177c46d88dd118a3b34a12940b0eb61d7c29d8f1507ee1efc5cd89971332055c5c941258b0608ac28585c508063c440eb84b30ea256442e9410d8056002c4ce810d02a204940d5802b0082002c0be822b040105f60868151035600ac00594c5010e0f545ce410d8056002c4ce817d035600ac005810d135a04d45a2417d80820544005802b133e056e082868d02c609e413495230ad202249ee4151808205442c08125035600ac2dc800b17321b3c46e94c516363ab45ce86b703823c242e280c102464fec29b8ba107ee416c038808126862b620a8c1ab135a002c015815104c62d120a8c02b008216e4005815103f207cc4ca85790d9e23744668393253205940a2899a82a3054401580410b023efc0a2800b1732021c2bc87a3233a05a43c78b9c82a30544015800b03562e945f78b9c82a300ac00581850b7205442ee88dd1d5a056c00580410056267c3468393024a06ac0b185b902ea0e7c0db82450d5e2c6c17f8bbd03a209a4a91821115b209d41198d170e46289a0bac4ff172905460158041001605440add551024905461c98163003a15c49288ee7028207540cb82d505b600fc02194d4825320140004125835600ac02085b900162eb45d388dd1d5a3b340a88129168a098c78494c5174a048c5ce851f0b023c542e286870eb614dc801840d010e1dc4015800b133e267402089b71b861bb43208065268600ac0058b99175a049456c41298056002c0948bac82a300ac0058bad174e23747668ead1636267c4ce81ab074a01040b185d70b7204a45a282631e1253145d28123173a147c2c084410d0e3c545cc875b024a400c56c808707321e44114940d05f61dc48118911003e06bc0788174825300ac005899f133a01040b1868d073e2b640928b99020a548c134823308dd049617a8ba711ce20b446f88b30a0600ac2dc800b0af2193c04080f51aae393422386cb173a2e8420d90fa822b2ae4166410d8b7206fc76489ac81eb176427e864f2381022e0408b7880f32e3c59e8853119d01361ae8e5f009a464a015c041072e045402081df1dce068c0b181db1dca0e5ca6f8e7700f200ac4b787c10fd235841318b8e8057010403c816303be39dc1cb802500561fa402081df1dce16b40d18e770ae604d41318907220e1d6c2a6407980820e5ca6f80790506107a03cc04103be058c0ed8ee522a60e5ca6f8079252a09a203cc04100f20e5c0ef915329be022c0a88015083d022e0ef816303b639dc1cb9153204601a4a9f8ee70b5a3a64a6f819b032e160c971832b1c7a17b4300826f0cca367402182d519ca2b2203cc04102c6077c1cb81db22a6537c13481df02c6076c9258141072e423caa4402583b6454c400945d0049010602081e7001601e40458ed30495022e02087dc80f3056c020c04103663dcc03c404180f203d4020816f1d9e237c41c812d16c628dc6bc8ad080ff1a1c2e28f150a7a156c20787f7209a1f9c26894d0808301e402081171d2603d43f88b13011601fc1888ecf11ba3b3475688db111616e459e812516d9022e1ec814e80ff1e5c0b78ea506fa0f6c136407980fe022c08681b30f5e0edc8ab8ed301ea175c0058078821b01fc045810d0ffe03d40968ecf146e237c41c830d16c62b42045c12900fe03d4086812d1d9e237c41c8b63296a06cc3d783b5064e0c941db8ac7072a05bc3c893af1ede06cc6d28229060209a40768261003a181c045820d1c4236b48198def0e9d04a607a810d146e2e4407a810d008228dc767812911b61fb46f880dd01e208fc5c541299d9e237c41c812d16c628dc5684079825236942438b1100f104a63ff91332a4a1d6c2e38224821b01fc08690550ffe03d476788df116605bc020830502fa1ad43e88c490eb62e240ee89ab03ee0a8407882df0fd21d0c39f87ab0c9604a45ac8b491c4a228a0bec0411625043607a8041021a) (ReplayFast.packedGroup 6 0x160408c81450d0e0e7494c81770306149c09c808511be13fc4598b1906161adc04681450a4e02142bc85c50b0214dc1fb839d253208bc3ba81190b720c5403890830892416c32587e516f9060e0468fc901de15e42028bcc82ef02340a285810d0e0104553804102a30f44077413b8102043602081e1255502060408b8f0102023409d8145073a4a640868041158605067e48c08827702041c7804103c24b4c59a4081811a171428f80810b02046411781452b321d6c3ba8687024e04d42ea839d25321e5c6e1918d062a38c43238fa5086504d6400839d24de2c62093c0ef20062f244968f0d174d0206040809b808207841c792d316310206093808d008207841c78797010233d41ea857b032203bca19812302ee15743ad8c4106f6026c1b24127808204960f08226821b059c1cb95990232091407fc1b7288103ce02087fd1ae903bea1989d1032101de03b8ece811b017404687ff008230d47b2839703c103ae282917902ce0432046c7e90ae616e42ee80eb024a069402e87f1011a03bc0798135120e441c3ad80ff164628744d2829d05fa44f48b58abb064e059c1cb827c81ff4ebc3d785c91cb61f5c4bb89ff0d721a9c0b3839718ca06dc30340f38fd2017404687f101d603bc2b985b90bba04944c38a0102ce0e5c589829d05fa44f48b58abb064e09f2077d0e116de3f2459e40eb811a1fa40208a9d01de04d407540ef80822a741318aa6811b017404687f101dd03ae3f489070eb615cc02e87af00822a5c75a8dff1562068c883408d8fd215cc2dc85dd11ba3ab4079808d1ee9033616682c904223a42046c0ff17161fa42b985b90bba03fc09180eb073a01740b381b7024e0bf408281670a0616e42b988dd119a0684473882d13262b4417a80cd16f609cc04694ef16f1049e58c80ff81e601747e480ff0fe2301a07fc7e90ae616e42ee80f31f92048c07580ff05fa01743f885030b721fa42b9839d11ba23340d088e7105a274c0b381b7020a2c1417a80cd17ba09cc04694ef179903fe366805c81e703cc2dc87e90ae6177402e804101fe241c55385b911ba23342b9852d07ee1d6c7568041035606f488380c120ae2ac207fc04101fe2afa086c583030503fe09180f301d6140c2dc87e90ae60e742ee88dd119a0684473882d00ba01044b082fd02ce06dc0828a8f05ea03345588273011a53bc55740cda07e059c13e8151177a030406680fe820b4be49548fd71bdd03fea29810f01ba01c483e8fe727ba401a075c0eb00820784a2e40eb80ba1fa42b985b90ff6177446d88dd1c5a3ab446680eb025e090c09284b707ee041402085b9154e06ac0de91070182415c07f41058fd215cc2dc85dd01d60494079c041152d03ae1c7804103c2020696989fe803300644f2405d8fd2010402e832d026a43846c1890680d331940b38397036e1af202ec10500ba020408680f30f061fa42b985b90bba069446d88c51c5a01041cb816729be319458981b7053a0ec41928305130e1a948eb82c5009201a437592bb04fe03ac069406996b213bc837933f0d962d4495d80690701041602e808101e604142dc87b511dd0416040810d10020e5c9378b1281e702040dd408b9d9a3ab40df4081821a017403cd3af25120e740b3877f280a3bbc12282a7127101a603480cd01e5017602085b900ba01e459f8a9f1f922dc408b879716fe414a03cc08b010201742dc8079022e1e5c829906d0df22ce203cc05d011601e43f4408b8b72020402e808b022e1e5c45290528117017404081850fd1020602e87e90ae616e42ee88dd1d9a01040cb8d83200501760458b8f011601747e4808121be3022040c08b00ba2cd417e85b90fd215cc2ee88dd119a04341ce81a102ce49bc0db8245024e37f48c6831d04664a042dc85dd11ce20b44e58c051606510428182f5042205044e58b0f24f60a7c16680290182041408780811795049e086839d1ace2cd2045c7e90ae616e42ee805d011604341ce8127060a237486f83e11632059c12281b7034a16e42b988cd03423b342e5899310a61a9409b81d7024604ec85281d12a4d075e2b981a11326197c56886a521b60c740e88367161e22d4513875b05ba0b6c8e687bd04ea12345de8b7a83a31a94108820f2106181c13a82a118ce0b2411988d281171fa4086839d00ba049c58c82fd24de20046fe918d171608cc18e880102ce09140db81270b7215cc2ee88dd119a068428192810b721774473882d13262b4417a94410422022c0a0c1230282429401480c12455022e4c98b0f24f60a7c166802901820414045810e824f15cc2dc85dd11ba3ab40d28c911d9a236c462888b1c5a14642e5945903221e8c0a5919d215e44343ad87630eba048c09387a101860d8c18883af03de0a5c4378871101e23b445d815f084a24ca02ec05d038b0104561405d80820434553839d0fd215cc2dc85dd11ba3b3475688db1116010402e8a9682f71be4510410d821a1fa42b98de3024a280408687e91bc605ec02081e103f905ee2b989ff024b237c41c88dd1d5a236c71681a5025e0564816817b29f5043608680410fd2069c4f18d83135504363f48041024a043455441258082049455341bfa84a2a6c0e041bb80822a72077c7e90ae616e46f188dd119a069c1ce81a10636432477c8eeb1d7e3bbc0b38f2d02ca0b6c16e8645059e)) (q (ReplayFast.packedGroup 6 0xbd45ff40a9950a010e00b803d02322a2c1cb838f002e00f411c837f0b6e297c3d18a5912aa25444ef8a8d0af601f49b69433067a043446d88dd11be0d0476e8ecd1072509479c86910aa61f7c365810700860f6c39f874300a631ba021c0a9199a010c6204119871e00f45958107820e2a22088c5ab0b3612cc16084b0816702cc0888c3b04be3342084c5b90679028e3d78e5b0b8e54b429c8b67050a013e027824c802f0e3c17e8017072e0e541bf94b5023a0a7400b913d06d24a841cb8395053a0b8c3d78e010b3644fc0da913d296a07841f280a302121f345c441098b363f3c8b6857f27e245f497240df8d7e2e2475a40a3a96a07843d7913f053a1fa487a814d1576450c8d980df1432028c0978c9b1932091c65040a382322a1204ac0a3012a351c0fd40fd8b862752051c09518a208ec62c409598c2351c692408b894e4342018c07d0211005e00b803101160254878800c812b2a14045c031002e022c0208a8b053a0bf473b8395071e16dc0208da525421b2c4ef857b26da236c76e904514b2291453c855309de376a045c041151900c600b829d05fa00c454283b106fe022c00680fd06961fa416180c10145022e00b8031150a0e740064031802e00c402e839701fa0a741d882fd06fe4a841b486cb05c603740458ac300ae28b2045c09501162a744f391091d9e154c5d188da81171e742dc81a50116212c49a90a8812b2b1402b8a2e80630e541bf8031071e0e5c08e403195160e3c1cb829d07620dfc1938a390b6e0a748b589df012a3c940918113102a00c2086ca8b147204344ef4017802e3a52051c05d157a3c1451440178f6a2a4c00b406795f6010452240178ffa0f641ed87b5001e17541ca837f071e0e5c3cb9345023a044c28f80a3053a1be41d8836905c6005c2bf806682271fa43c1814d022602345458a590262277a08ecafb151e2b24522914d13dd046654484f714e9044e5428c01215a2d92025c08d004728e400fc4cd14f1003e011800e802f02740258be3188a091c61e400f802e003c00f80c8822302cc1298251188904362db807d0129028e3da80a3199618848d99113029103f617e80fc80d34ebc919829d22d60ec419387c5053a1604a968f1307e2397c02782c3058a01a4057846c81b34ebc39b87210e5a19648628607055a38541528eb6810b0e740a292990b020c6c75f877f062a0d7c08e813f247101c60388085011a00f41ce81450b020c6c75f831526660d7c08e923880e301c4042808d007a0c2c1ce8145253216047b2829d227a4d44191822f0a6e03643e384d505d21adc8c382c2814719b466585e9014503f614e913d26a20d3c1a6834b1e2614f416282c30afe0a1206fcd0919b6091c67640c9a75e1ab2051cccb1d1e044204ac57b02b2206c8ae4085834e00f203bc38f07c63bcc4004071807a0e3c18d83731dde3bcc40090c2807b01dc0d58071007a53145ed4077971e01c6020807100ee06ac01e94c5156101de0c3807180ee01c401e8fc7034a02145958094810b3f1c0d28085022e1e5c3fb94c51f8e02142dc906d0df22f42042cc071b6a2f7203bc077007a02342c0817516f501de03881a5167a01dc5044071810a00f4046809b00e23f1c0d28095a98a2f72038c08d010a026c01e809516f6059c1ce8245036e0c1404681450b020c54038929913264f8c27c80c91d3e2c644738b7d014620b4375877d0212181c06e941c81470e740b381b7028a4a64122830b04d60d9c18e81d081370e748c68167048a051494c85810baa147c322833720a60c543cb8e312b2e03fc94086f90efa04440898098812b04d4042c08500820e3c07e809b012a028c6da8a2a814700f404d8a1d012b1e8c0d285b90b9615ec5df81591d9e0644a19902911b62374091875b0146222c0a58ecd012a1f0c18883af03de20ec43780df025503f60f08f5a810b04341c7804115d5020e1aa8e3d0032067203fc4f7010500f603f8b8f010a00f408b8f91024d0216042807f171d021603f8119172202140d2807700fe00f404685c50b7203f4504875b072e204c788812316f23dd470388fa824f046404281a500ee01fc01e808d0b8a2e2c5048ba7072e4e9c409411980fe00f459e40fd834a16e43ce940b065e05a4491892d0a8a38b4786942d039103ce0ac8be0818756640bc93131e2101fe01e80c300fe02342c081170baa171428f839702ce1e5c6fe918d20a6204c1aa8f1101df1be4a27407f807a030c03f8085022e16e45b68a370f2e414c8368a22818701fc0a0808480ff02147e3803d011a0f5403f80c30b0203bc2bc8b2b1799030e7e380f304ba28ba03fc08d07aa01fc2c080ef024e2f243ad8ba71e2a2d8446e407f810a3f1c01e85b90232045c03f8a370f2e414c836817a80ff00f40428fc70232045c7498041011a17142ea8117037207841ea87a3034a149c2dc879720da414c09c88fb09fe15e446d88dd115a0644077943311163ab4091875b221a14f406080c3081a04ec1ca83d9013a01cc03f80fc8277157430885d529be4b8c9bb831104e2190c1d7860710761d243b7886e82731be45a34119a0922dba042c041154e01045618085011a160402083d502a1021601e808180822a7451b89e6807b02145c78119010a023409d80812b323f24046803d181104660e28085810204ec0469599011a) (q (ReplayFast.packedGroup 6 0xf7c01f8061811a0a74114916b0702204c39085cc806700740188009021226d401e8b65007a170c9408b8717fe2af451481c31eda3d3c5eb88410fd20f5441c80f3178d00c608b8009060e041c5498025a502078200ec009060e00940188021003a253432f401d806600240128031002e007402d80ca803b0c1c0108205002e00fc18d80e52192507c3ad8123120e1fa40a2813f071647a43be8147003a036474e809680a7017c0f0404da27a418c80f8323045a1ccc38d90c50d4900c6542803300c2071c0128009009a01a40188a5f151a014c52c936d11ba3b3446d8edd118a1e8c2db94330f861d943af830707921fb46f88953129e1bf411c80dd01e229e42778157099223c436a8a6d0ce221ec817866305f235ca034c04d00c20a4400440618066032c026c02500120c1c00b803f00420a7489e8229064e15d2019c109004b0024183801700660134034816f10020094a6081df0fda37c406e80f1150a01ec46d8a8d1512018453c4069809a26d4004404d8066032c02581e103fa045c82986cb0df2008c542404ba5020022019c033053a012ca488800809700cc00b92d300120784023d2811001002600480670012011c02680c703c202a400b8167036e0424a6f830b277a0a7489e800d22d60c9c192808d102649cc35285810095011e023800900cd011e00b8d670012013406381e10152011c02e8afa809b0024522403f802e0f82019c01724dd00c651c81df13bd002601880c7002e00240ef802b145226ec4df8c0100fa0bf41f0804d170e06ac07e8b6502de09140db8069180620042e786a5019a0304886883d1dba00fc62e805118161cdc3908103006631a463680f1097d00fe2a8803f022501a617e801702120202026ca930f6a01a2004c031018e005c0f08167009a0bf493781b729be00244008c03137e2af4600800d277a09145c386a514d603040664069a77a0032004c01729be031c0f08167036e0bf40268031231a042411989bf157a30045ff82f500d22e1c0e18bd70012414c2d681170f62488c35e94ab0199002637c82e100122f92034cc0102120bf47c6806916ca1fa43c18fd8809b031c0f081670062005c01e808d0b020114a6f82fd036e4ef414e913d00d245ac193927307721a94025c04d0589011e0848f8d1d2a0f740344031818e047402581e1023203b408080b71516078454282fd002e537c0b781b70506091435280cd0182011c06e80f10256239c41689df024e00c2095d43f024f13bc53c40478b6e005ca6f816f036e0a0c12286a50b9e0bf40ee8df10346074416682c50542181c4ef857b26da236c46e8edd119a3b340898bbd008e08241b387e90eb604dc29587bd091a29d2089cdf102de09dc13a878b210102de05b8a8a81db044c7b740b7950a031c02580170232078414185b713be01f42bd936d11ba237c7668839016e03b40898a5f14b23bb41c28b6318c652fc695411381da03a4141801702de06dca6f882f227a0c9409540b78b6e05bc00b94df1ede07746f88a5f0b36408c119811314b224447768b630eb645f4695407ba87e4db4281857b13b9012e03d80c703be032c542801705fa49bc06381df02324ef40938233053a45ac89e8325064e059c0db94df12aa1a940958b89058a02dc72f92bb2a5a1b2c375804a82570a7417e86a50052475c02482c4824f0a741c082e30e421bac05b8c2318a9047603d8a8c8233005c6b3807b8212031c00b807b03c2053c0408a5913be2a24050c38525e102065fe81a903320074752816f29be1e5c18f827701fe083c3c28265041217ec162407b802e537c0848797018e077c8c6816705fa08cc11a8081150a25545448a391516253c4a98a5f0b9616dc28187a3035a50fc46d88dd11ce2384716882d121e02842d285ad022e1ec419b8f1b24461fa410881950ae604dc03d8a7901aa193c7ef8a6c81ab140c17a8d230e2e043c348952680f7140c17a80e3267e417c06a847b28a6057c0ae807b217902863cb80a08103463411982fd1bfa005ca6f87971f1a02043da9345064e0c9414e86f9131a0074064821305860b14a558dd504162962086cd3b1b4e0954638410986163b6c5954107802e0f7a065ca851516297c51c921515190286829906d0141031e00b92d2812b337c669823d19f102063da800e808700f40064017872a020404a8043148a0e3c00b837f0fe200340b9817d023902061ca80170086025404080c7072e27b2063c0c702fa1fc41cb89f11f922782063c39713d502560218017012a0e54054c03d15f502560218395148902061cb89d680870e3c02140538af62a12021c2fd00a6041c021801706fe025401080a9072e02045b78a2f180601f47e940a9802e02543ff86b50fa22cf44c98b87011a16e401585c70eee2a9c89f87ad212e13841cb8a0902b2376a04ac37f072e02540548081801a3f2404040a996de28bc60380c7180502565048b3d170e04b403e810880a70e5c02180170152032c4a8895502de08e42508a890d6a1f446248b8903ba0b7c15082db0e861cfc87b80531cfe0df43a9832b002227dc04a40cb82de1ffc1ed81db01ba2a144ef8299151102a61cb81070086005c0f083e503c21ffc06580a91511041e3f880428043008400981f303ee4bcc06986b7058902a617a8ce880870bf402180a9071e00341c78b2b00e6) (ReplayFast.packedGroup 6 0x370c0369597072245ac9e34031a0a6463428f85810f2e17540b380ee802f16dc3dd80090062021401e8a49002e28ca018c00914a600c42c08167072e1eec004803d2a8a00ec0f48ffb2546108c10f862103e21714049906a807700ec18080310076024c1cb921680770e5c3dd803d001200c44008ac7007600fc0008047808a02240478189102616648b5839105a60b44265403f80121eec40089fb03121a1c59b8b3300fe2c8a01dc39729be01142c081670a3e00240cd8e0f07ce305c67c8cd3012a050c7f5825705aa0b5c1678d0f0996170433382030052035c05f40318f7620040b383970012294c01e80312a8a16040f48ffb2546108c96785950b3217142e98517190a2c8a018c7bb1002009c18087bb1002009c0048ab5072e059c022954500623e146538b12806345dc3c0862925de0624a2d80d7163a145c6608c851615009e2c08397001219b40f88ac71c4634ec6d3810d047a093c6a98d8b243a4a946618e37059e0cec8b58a46804b050c9a3401da7da020a00bd0c714a9003e3d8939c801b171c98b400980121fc40638017001e071c0ef816f29be00c417e926f004a06dc01f8a85137e2e1c006903f003a09f40238a850fe2003400b94df207e26fc17e816f036e09f406680c120ca2ffc03382f500fa06ac937816b0fd2009c09794fb009233dc01d890d108609dc32783f71056156c2b48bc708ce1384087403f801e005c0b781b7018e077c012800924de0bf40e3803129be41943f8802b15122a344aa85031bbe239c416803f207e007413e8067019a01f47f7403f80562a246ef88db1dba297c3d3816f14b2028403382290fda0dec6f8878b01e2123c3ef401d9d420c746c8820502de08a41bd8793036e537c13e801d0d8200fc06685491f9e033a023c77b0ada3f3c053821104120c74844403b99ee35ca013c6c1007e2bdc1b040238f5a45d200ed03f29be0074354932e801f00243f880c7002e07840b38f6705fa49bca6f81b7001e009c011864d170e2af460189bf17fe003493583c31f7e40fc41e81cf0fd209f40668be50b7a03040de8123020a00ec01f8afb04220bd430386f11afd00fe360836680773a3c67b83668047059c00b81b729be002493782fd1ece1fc404685c71f7e160401185c1006600ec01f8abf1f922e2a01fcfbf0b8e00cc01d864d0b022e9c46d88dd11ce238471688c51d5a20b4487803f1f922a3c5138a8f0b723c24a62805102462ac471b8687254900fe2e38fbf0066059c553899315a2413c06a8b7d0c9e00fc5bc403b980e2c1417a803a807f4f1c07592b925ea0452019c5811cbe45ec962952c804f003c542801700123d9c3f88a5f14722a3419f8a88804716047df85c702ce06dca6f8ea104524c041bd802702360ca408f85670a722bbc29b8fd70f92181c588848100224042007c0c703c2059c00b81b729be0bf40048f670fe21ebc9de8e01053a44f400795450b36068c0da802300662af460189bf17fe1d5c13e8fff045249fc8a58abb046e4adc171878b01824e04a5586cb01ba4ac4a068be5024613c43b5918f20e220f446481bd126e16243ef4033801238040da859b002e059caa287af001e0a749de94df24de0bf47b3808d0b721604019803f22962d9c02393811712258455f82292956140c95b82e300de1b2c06e85fd156500fe0b3803e808f16042cd829d277a452c5b3823701822e2411482e301ba40940918537281a2722019c2fd0012005c9de829d02ce06dca6f8f670fe2274c6038ac500661d5c281854504524c948d74023950a002470081b50b36005c06381e102ce551489e829d277a06dca6f82fd12aa1d5c13e8fff04522aec11b92b705c61b2c9588022807f09f43e683f12a5900ce04680450b0200242e380170066059caa287af001e4ebc1f08047007e13843e687770086032472a85f3054a0ab416282c9171202bc08885332819011e04680450b02171c00b803302ce55143d7800f275e0f8401f87cd0eee010c0648e550be60a9415682c917120304a0681230346242a021d17b03b20b3201fc0450b8e059caa287af001e028c5b38535278e1aa472a403382ce551418d8eef2512029c4428132806328a44f3802b13bd009600491731c0100864af825b178a13d45ea401da9be0814750865b23d500260128009060e5304010801d006200f44e189c10012009432f8043006500c6021802500120c1c00b803f07be014c01840438012221c00e802100120094021803d1386270432f80468087005c944831b1dde1dfca6f8ef9110a4ad2018c009060e005c01883de80670094004830724962004ac581e0806307848678800804b007401280330062010c5434031803a00940184033803a300408b90530012009400e89b5007a1b2c33b8a3a806300f45454025806200940048307002e0f7c0f0803f01da2002012c009060e00fc00e804b100230040048307002e0f7c01f806100432a2c00ec009060e005c019801d07c2562c400801700b5007600e804d007a00240198307004a017c01089bf0cbd017e4008886804b00240198307004a492a026c03300120c1c026803f219e017c400404d806601a40048017235a4ebc026880080d300cc0048307020e3e340f04033803a00cc021803300120c1c01f880101da0024183801707be00cc01f8801003a07840068307002e)))) (q (q (ReplayFast.packedGroup 6 0x1400085810c12549435a87291a3a1cec8628011076e0b2c2d581b3015e1a3c0f295910962181c20b801b01323e8a008c1f7221d00160088017002a004c21485f50bee17cc2fc865d000a1e642f4801d00321cac7f2401d8f321c7c7f24019a1061cf200bc5f5000a004c21480150bee17cc2fc865d0f321ca47f240158a3e16040b380131fd6481c28f858102ce30c47f540138bea3efc0098011002e007400a832b003207947f94015802a00040b385810a3e01143d787990bee032421892330add007600a87990bee00040b385810a3e175c2b78431003a1ebc02280c8803b000400a81670a3e16043cc85d70ade10c40098099002e00447df80050bf217dc2fa92f705fe220409440158022004c91b4011872e0042009c1670029001e2e387cd0d7e1054a964005802200943cc85f90bee17d42f481670b023efc2e3851f002600145b385392a5a1f5c09e92f70b3e55cc7f5864508623b041bc94ab07324bfc1664005802600242fa85c7000a167c3ea80110732001c1668017003a480c00492070bae16047df85c70dc20d540f28fa2803b005c1b482eb0012481c2fc85f50bd2420a00bc1671a7d004611a8799260500162c0851f02ce1e64322837b0b02059c28f91210f3215bc3208013000a1cfc3e48741086200242fc85f70bea00047df85c70732001c5c482cd01620044014808b027a14da002c0010a3e16040b38feb0f3215bc21886452242004c2fc85f71f7e171c00b82cd058a02c40148045027a14dc9e784a3003a0e6404c837d023e16bc3e48004803b059c2c083790cc2007200bc1671f7e171c019801587321e42009c5810a3e059c07087990c6200047df85c70d6a1afc0098033238e0b041cc8231002e0de43e680151fd644849e785cd0a220d2200ac2390012175c6078c21183e029490783a506aa11e2009c6bf0d6a002400081670b02171c28f801305720084a9680151c39008600986bf0002059c2c085c70a3e1f343e58c311bb23fac6ea93ce80271afc1618013002f1afc35a800902ce16042e3851f0a7254b402780159fd6167c90387d2802700042e387cd0f9630c4008c5810a3e059c07084870f3217e42fb8feb0ade16bc9e7843101763d82000c5810b8e050c71b81d922f614e401080112256010c3e680008023009c0b3851f0b02005c3cc856f0c8203840188fbf002600542e381d922f6050c11185390ee200840158441278e38dc00882ff1c4e31a401a82cb0f9a357c69c8d511ba61b0c6434035853a2a42013c581002600542e381d922f6050c11185390ee2009c01040318042050c29c87710446171c9e38441002a004c2c08031004637a464480428063147c7df858102ce004c00a85c703b245ec0a182230a721dc400b802100564f1c220801101c2144435a912b0e764994548402b8c8a009e3038de9105100862e38167004200961cc8397246d005e2e3816700420e5c61392948007012c00b80030fe200240c78b18802f005c0124003802e000c3f8802580122cd2001c003071e43c47778ef905b60b742658025222a1ebc190903f071e0c6c79693af1dd63be477790c91f7e059c3f486450ae616cc6f188dd119a0594a0282a91ad608543034025800643c488a80090006021403c40038012294c00b80090082000c01281e1186a2cd2012c003002e00241cb8f671669000e020800303c24ba40048ac7162601044ff891d152d000e0468041000600941808025072e059c2e3802100120a1c3d7954529be01142c08ac7036e170401583dd24ca1f4c0138031033a49c42998ded20d500c62c08189011214dc1f883908057427c663806305aa0b5c2658390804b0e5c0b385c700120a1c01287910b020e5c90b8dad0126072a012c1670b8e008414387af008a16040db85c1123225dc1198390804316040124003900202341cb83e307c2059caa280030312011ca2d802108d1005e3dd801700ba00fa00bc009005600f400b8031006a00ec1c787bb03c23d6c065403d806200d401d87bb0136032a01dc7bb0012021488a403580621eec03840318f76002401d800914a6005c01a839500960024024803111ba3ab401e81231ffe3a8419387bb22e2014a024d4df02ce55142c087bb00a6516c0268050806b012c0048ac7006a3fec0f88f27042e4f2c10c853d0b0215fc02485c514a62c8c0f08180805700ac5294035802e0c140048ac7006a0e5c0f0839700e6349c6668c1306d20dbc12982511eae340462090cd10a100d6004801714a60f841ef81e102ce55149d785810f7600d402980c300a2516a029c175164500d62c0851f0f761ccc38d872d22ee431448c8c19006a19140c486af0e9e05d45854051824600f475688dd28710136acc817922ee3c4200bc017009700ac01fc00914a500f67ba8a9680633b3c4ff4017802e1eec00481e1006201dc01dc03d14a500c60188395002e07849734031802e07840048ac714a600c40f88f27107e15fc71195368063002456380311b02045c2ea801703c21eec01e803b07b200fc2bf85d3001231dc03982f501ee2a5402b89fc807f19b404e80b280770024563811720a636043cb81e107be4a2c16984bb06e6331c8b591b122dd00c600b87bb0249005e2db8009002e026c3cb811720a600c4519906d0df2293a018d053231a1eec01e803105ba01148c6851f0b02) (ReplayFast.packedGroup 6 0x2340f2806500ba01a428393b480d30024676806b100a3432032c00900c2004c00584e1175613e45ce84ef09fe2e8423f909d0035018600486cb0026002c03086eb174202340528baa80c3002402e80130016023440280ae80bb0024009800b0f6a01dc5568bab268a1b2c37c801f899a2e82009c00914ca007c00940238016008c009c0131471008e004800b12a20bc417b80770052006401c87b70045007e00481b30bae002c4a88a8500ba01dc0148a8b0b4a1ed43db85b7151a200c00f83751506058c06e8a7909de17f4a73848f018201ac00a8d8700d2029c032401f801252a2009c00b00262a343da8a85268a4d9c365801e8027002c5428061002501d603d80750052020403e832700464c42030c7db039a00241bf81c7100a0794059403d8012023400ec01d0f76002c00d8a850b6e00f40b1800b150a02c42d681dd01ba155c05a403d8012002c54284ff03ce02ac67f88070e4e545200ec00b150a0024005801b003a004454581b31e52002401e80391a96236c46284fd03661ed42ea8a79083a01842e4808b0b5e11cc2628155098d022e00485630ac20774806897480c3002453c803d00721ed42ea8a750822126c5888a80807b4f643f98a750d961b9c0f6401d80120e94005801b004a2a2c3d48fc3007213f46a588db11ce23147a489b703321b2c37786f514f2101c3c48a7501ba00f46f8801d20760064114808b1c7a018205ad281003102ce03593b28037002400d40b180123ef47af90528033002400c40af80122f02055c0090b09025604a801d00822d0a054c7b10519029e2c1850e814b1504556404b80d644d2018c04b006214e2051c7710eee00aa050c57b13bd024e285857f0126100c32b9122813b02740d580d0813b036c51a409b8ff22eac1108a64811705bc045409983622a0201fc0fb173900c63bb8771000a00aa017c03f005d00b601686dd00621fba04bca8d0082300a04ac01d14ad008600480208127100c7888df70a6a1dc4240802a812316d4a61408fa66205c203ec00900f9013e0b3804e80ff003c19b4067801201fa023c1a31fd9008e0358229011e319c02380670045016e023806b00b5023e2fa85e90606161a046ca6500822eaa045c79706f901960328387008d02262bd8fe8810b1e8c0d683bd0b6e15cc6f193fd2866236c716888b09a63b2c1d583ad0156057418b8e631075020e17980f480873af48e640038086000a006c00d0005020689e800280ab0154001405980b2000a03fc2a3000501f638a800280f70a2400140798a42000a03bca93000501d61338002808f011c0014073a56e000a01dc03b000501c613a800280df48cc001406d8542000a035c2ff000501a635b800280cf081c00140658d62000a031c2110005018672d800280bf3b74048405b80b6000a02ed4b50005005e9de8002801b005c006405b802e033202ac0172955014e00b80fe80a3005c0ad404f802e0752026c017073d012e00b827a8093005c7154047802e1a92022c017266900fe00b83ce807b005c83b403b802e4c8201ac0170d4100ce00b87ac8063005c7a5402d802e3c6a015c0170c0d00a614e8002804f1ad40014025933a002c4a84023858a000a010cb45003b002c52c4017802e00244cf401780162552004c0090005005616480028027074c7d6400394a6002c58d80031661001e2db8a688003565c0b387a9002e004c0b385352b2e1ea40008d45264500063d490530f2e1754009842b02ce4ae429a85812b2e00147a987f10002171c28f8dc3250222043b48b8104f654b4788875904de019400a8b11017202f4003401580021e5c2ea801308561ea4acb80051ea6059c95c87690a6a414c5c0826f0a3e16046e185c72a5a01943ac888104f64a043f880b50176001e00381e5213d001e1b482e3000e0c3a009c5a7000a3efc28f85811b861e5c2ea816702c210cca27806b00263dbc5fe81db0a7e062c71e85388027147c2c08dc3000a10cc3cb85d51c62059ca2795971ea6171c0e580130f521fc47df92811102414c019837b0d96062c00a91b90c9e006e07c8b98802b2b640058a311482133451f40139ea61fc401c401184362dda003cfbf0b8e0e640198397000a00042c08013003a0034003942f058a449c35f9207068d001e009801b00ea0014009801d001a00740098fbf0b8e0e640198397000a160400387710f9a181c16580150d1e50f42ce8346800f007400d801300223efc2e3839900660e5c29c87d7031a1ad415f9207000e015200ec5c70d75001e002800102ce16042e3851f003a54b43eb92f50896001a00ec5c70a3e1dc43e68607059637641a3943d09520314342401b80263efc2e3839900660e5c0028581031614e457787710c0e008c6f482c50596309c1a3943d002b1ca400a40139f7e171c1cc8033072e004c16287d500360bfcab2401b82ce4f1200bc6030be24c8a009c167278a0e5c1cc86b50026171c7df80330f2e005c0c6818b100a07d462340178b8e0e640fc8fbf00660e5c29c87cd290a25e4005894a80233efc2e38399000216043d78011053a50bc06f83b70b420d1a008c29d0f5e059c2c083b70b42005c9468010803300b456c401786d60ec2008cd45000a4ebc6f487af0b8e1f5c3bb926500220e5c00ad4411009004e4b1800b129100466a287af1f7e171c1cc8033072e)) (q (ReplayFast.packedGroup 5 0x26436580190b66020a001c0090052009c00287f9002e010400180990b6615cc00a80230042006c70684f30eb6236c7e788c500563fb2010c009011a004c0088097077e00a402084dd005a29e406e84e525a239ac05688da802b00240148003013215cc2d98005002e023400980110ff2025c1df87a70082009c03580252aa229e46f184ef11b639ac76e878b0fc61b2c00a801b12b2142c00c82f11af900562e485b30a32172c00a81a30b5606bc03385930eb6130c021855707ee006425c808f00a90056004816f1fda52a406e855724a60062001c0090026004400287f9002e025c3d380290082009c01285c70006006c01086cb0dbe1bac372872714f2028c1f587d700462eec01940038012171c00287f9002e025c0468029004e01ac0098025012615fc0118003005a03a413480d3002a01b4017803103cd00b600485b50082137453c84e5002600441df942b0012004c00887a7008e017a010c009000a1fe400b8029008201ac0128021004613cc46d88c502de00ac0ee82eb05d2019c11a806d014500ae06e80f102fe29e2010c009011a004c0088097077e1e9c014804100d6554453c84e9286a236c473888b118a3b7441687e102de1e2c01080dd21ae40c400c858f04524c6a010c00927c237c42208070802f00243fc8029002600440128017001600ac5468a390132431c7e285b50046024c27f801a802f002404d40058012009c0148013002200943e8875b002e001436f86e5008a028c01080990ae6003401580e714c900ae0058a8d242628e2006c009002600440469555012d00160048025002e009c3e8875b189201ac01487430e7e138432590f7015e010404b802b003615e400280231db2141c0198a790cb250d420e801911be22cc9f34005801200a40128e0d0132003400294a880570024046801300220efc035866300320bc46c24029801200da011c009007d005e01386e91f6e00d402580a90f2a165c87b802b00da00b2009c0090026008c00b8a65011a2eac5568029100a1ed49a293670d9615045d040298012004c00b803900520bd400c40298012004c0118a65002e00e4046802922d601bc74a8aad17560bbc11492d700e6037402b8a0f24fe0e640f285610f32013c2818d0d09a2385a00bc0090026008c04680af0012009402e8f93002e01d202ec0092715004e0048013001601945ce808d03ca2ab40d28bab0b72018402e8bb30b9e4f8c57888db01ba038c5d08079100a4a7460a8d111a0e11cc0a940658012004c005808d03ca2ab40d28bab0b72019402e8bb300d22e842a080e30da2209c0858039018201ac03d880319e101a600480130016) (q (ReplayFast.packedGroup 4 0x1fc0428098801b00240098011011a2ab40008087005229947e38bb3000a00940b3931f0f2e1ec408b8393260606dc029807f013251642b9875b0322048c0318364800b00240148001010e16dc0098011004a0014532808d155a02745078fc703c605642bd8bb31a0a40a4a238a3721d2201c06e88dd168a02640358ead1b56003c0e082350182016a002c0090002021c01480130022002c4ef941911b638b404f8a39271e000e0c98a8c800300a400080090016004c0088041155a16e48638bb30f52414c9b386cb003d00060048003007200a4002800d100a005451c819914f213b400b8de30bc2026400080a0802f239c7a48009000600e45328029000a0034402801514720bdc0128017007601447e840178012299404a8cfd207602d44ef40158012299401c801300220ef400a88db11ce38b47a4874d13be4a046458018802b0024532801300220ef4048802327d6402c53c400d8012000c01c8029002600440068a391f820cfc546400d801200140018025001a01640cc8ff902da43dc8cc8c52801b00340018013001229940088a8d077e00e40cf8028801b002401480250b660264024800c800b00240018039005200144028a8d0012004c008955514c90016004801b09fa299400980110f52007451c83bd0112277c00090532502) (ReplayFast.packedGroup 2 0x24006800b0002004c0088005000600244d3400580120034014800b000e28e40028001010e004c008802500a2013401e8019151a0bc41df8d3c800f0024000808700260044006800b000a00a42db8025218e001c546837f02ce4c7c0db81170242)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33793 : (runProg 6 (evenMask 217) (s33793,get4 s33793 0) p33793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h60 h64 h72 h78 h87 h91 h94 h95 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3311 u112 112) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,(R (R Z4988 u60 60) u124 124),Z907,Z907⟩,⟨Z1756,(R (R (R Z5866 u60 60) u112 112) u124 124),Z1756,Z1756⟩,(R u113 Z2518 113)⟩,⟨⟨(R u8 Z160 8),Z3560,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1034,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1034,Z1034⟩,⟨(R u109 Z1924 109),(R (R Z7003 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u8 Z365 8),Z3813,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u87 Z1232 87),Z5413,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u8 Z2068 8),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2843⟩,⟨⟨(R Z591 u16 16),(R (R Z4457 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,Z5739,Z1424,Z1424⟩,⟨(R u107 Z2272 107),(R Z7663 u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z5039 u60 60) u124 124),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u43 Z1793 43),(R Z6448 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2552 113)⟩,⟨⟨Z194,Z3618,Z194,Z194⟩,⟨(R u87 Z1072 87),Z5258,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1972,(R Z7183 u16 16),Z1972,Z1972⟩,Z2762⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨Z1286,(R (R Z5483 u22 22) u112 112),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7428,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2871⟩,⟨⟨Z617,Z4586,Z617,Z617⟩,⟨Z1456,(R (R Z5771 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u109 Z2321 109),(R (R Z7739 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R Z5083 u78 78) u112 112),Z993,Z993⟩,⟨Z1858,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1858,Z1858⟩,(R u113 Z2613 113)⟩,⟨⟨Z247,Z3675,Z247,Z247⟩,⟨Z1140,Z5309,Z1140,Z1140⟩,⟨Z2006,(R Z7282 u64 64),Z2006,Z2006⟩,Z2781⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,⟨Z1327,Z5607,Z1327,Z1327⟩,⟨(R u43 Z2212 43),(R (R Z7503 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2889⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4702 u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1582,(R (R Z5804 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u45 Z2338 45),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,(R Z5146 u78 78),Z1009,Z1009⟩,⟨Z1881,(R Z6828 u64 64),Z1881,Z1881⟩,Z2670⟩,⟨⟨(R u8 Z307 8),Z3761,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u87 Z1193 87),Z5390,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2049,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2049,Z2049⟩,Z2818⟩,⟨⟨(R u107 Z542 107),(R (R Z4244 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1355 u94 94),(R (R Z5640 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z7634 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2956⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),Z4921,(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z5840 u60 60) u124 124),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,(R (R Z2460 u16 16) u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z923,(R (R Z5009 u60 60) u124 124),Z923,Z923⟩,⟨Z1771,(R (R Z5872 u60 60) u124 124),Z1771,Z1771⟩,Z2522⟩,⟨⟨Z176,Z3585,Z176,Z176⟩,⟨Z1038,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1038,Z1038⟩,⟨Z1943,(R Z7033 u64 64),Z1943,Z1943⟩,(R u113 Z2720 113)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3821,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1240,(R Z5432 u22 22),Z1240,Z1240⟩,⟨Z2081,(R Z7383 u16 16),Z2081,Z2081⟩,Z2850⟩,⟨⟨Z602,Z4514,Z602,Z602⟩,⟨(R Z1434 u27 27),(R Z5745 u112 112),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u45 Z2300 45),Z7678,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3394,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R (R Z5048 u60 60) u112 112) u124 124),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u107 Z1818 107),(R (R Z6573 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u1 Z206 1),Z3633,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1083 87),Z5266,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1982,(R Z7219 u95 95),Z1982,Z1982⟩,Z2769⟩,⟨⟨Z469,Z3876,Z469,Z469⟩,⟨(R u91 Z1296 91),(R (R Z5494 u22 22) u112 112),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2175,(R Z7443 u64 64),Z2175,Z2175⟩,Z2875⟩,⟨⟨(R u45 Z627 45),(R (R Z4662 u60 60) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1481,(R Z5779 u112 112),Z1481,Z1481⟩,⟨(R u109 Z2325 109),(R Z7768 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,(R (R Z5091 u22 22) u78 78),Z997,Z997⟩,⟨Z1863,Z6779,Z1863,Z1863⟩,Z2626⟩,⟨⟨(R u8 Z262 8),Z3684,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1145 u94 94),(R (R Z5349 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2020,(R Z7295 u16 16),Z2020,Z2020⟩,Z2786⟩,⟨⟨(R Z506 u78 78),(R Z4126 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1333 u30 30),(R (R Z5622 u60 60) u124 124),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2217 43),Z7525,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2893⟩,⟨⟨(R Z746 u16 16),(R (R Z4721 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,(R (R Z5811 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u109 Z2363 109),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3185⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,(R Z5158 u78 78),Z1019,Z1019⟩,⟨Z1885,(R (R Z6850 u30 30) u94 94),Z1885,Z1885⟩,Z2677⟩,⟨⟨(R u87 Z340 87),Z3765,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1198 87) u95 95),Z5397,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2054,(R (R Z7335 u16 16) u95 95),Z2054,Z2054⟩,(R u87 Z2822 87)⟩,⟨⟨(R u107 Z551 107),Z4299,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1388 91),(R (R Z5647 u60 60) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2238 107),Z7646,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2966⟩,⟨⟨Z830,Z4935,Z830,Z830⟩,⟨(R Z1677 u94 94),(R (R Z5850 u60 60) u124 124),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u113 Z2506 113),Z3238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z5020,Z927,Z927⟩,⟨Z1776,(R (R Z6198 u30 30) u94 94),Z1776,Z1776⟩,(R u49 Z2527 49)⟩,⟨⟨Z183,Z3608,Z183,Z183⟩,⟨Z1042,(R Z5209 u22 22),Z1042,Z1042⟩,⟨Z1953,(R (R Z7067 u16 16) u64 64),Z1953,Z1953⟩,Z2734⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨Z1254,(R (R Z5438 u22 22) u112 112),Z1254,Z1254⟩,⟨(R Z2098 u72 72),(R (R Z7396 u16 16) u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2859⟩,⟨⟨Z609,(R (R Z4543 u60 60) u124 124),Z609,Z609⟩,⟨(R u91 Z1441 91),(R (R Z5751 u60 60) u124 124),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2311 45),(R (R Z7701 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z971 91),(R Z5057 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u107 Z1830 107),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2575⟩,⟨⟨(R u65 Z226 65),Z3641,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,(R (R Z5289 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1990,(R Z7256 u64 64),Z1990,Z1990⟩,Z2773⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1310,(R (R (R (R Z5500 u22 22) u60 60) u112 112) u124 124),Z1310,Z1310⟩,⟨Z2180,(R Z7452 u64 64),Z2180,Z2180⟩,Z2879⟩,⟨⟨(R u109 Z659 109),(R (R Z4682 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5786 u60 60) u124 124),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨Z2329,(R (R Z7776 u30 30) u94 94),Z2329,Z2329⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R (R Z5098 u22 22) u78 78),Z1001,Z1001⟩,⟨Z1869,(R Z6792 u64 64),Z1869,Z1869⟩,(R Z2649 u60 60)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3713,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u87 Z1177 87),(R (R Z5370 u60 60) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2032,(R Z7302 u16 16),Z2032,Z2032⟩,Z2795⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,(R (R Z5629 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u43 Z2223 43),(R Z7556 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2924 113)⟩,⟨⟨Z752,(R (R Z4727 u60 60) u124 124),Z752,Z752⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5820 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7839 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨Z141,Z3524,Z141,Z141⟩,⟨Z1024,(R Z5166 u78 78),Z1024,Z1024⟩,⟨Z1889,(R Z6877 u64 64),Z1889,Z1889⟩,(R u49 Z2682 49)⟩,⟨⟨(R u87 Z346 87),Z3774,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u8 Z1218 8),Z5404,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2059 8),(R (R Z7342 u16 16) u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u87 Z2829 87)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R (R Z4357 u22 22) u60 60) u124 124),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1401 91),Z5652,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2242,(R (R Z7654 u30 30) u94 94),Z2242,Z2242⟩,Z2978⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4951,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5856 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2510 113),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z5031 u112 112),Z931,Z931⟩,⟨Z1782,Z6304,Z1782,Z1782⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z190 u72 72),Z3614,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1067 u22 22),Z5236,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1962,(R Z7174 u16 16),Z1962,Z1962⟩,Z2751⟩,⟨⟨(R u65 Z437 65),Z3845,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1280 u27 27),(R (R (R Z5461 u22 22) u60 60) u124 124),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7406,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2867⟩,⟨⟨Z613,Z4559,Z613,Z613⟩,⟨(R u91 Z1447 91),(R (R Z5758 u60 60) u124 124),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2316 109),(R (R (R Z7733 u30 30) u94 94) u95 95),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R (R (R Z5070 u60 60) u78 78) u124 124),Z989,Z989⟩,⟨Z1849,(R (R Z6739 u30 30) u94 94),Z1849,Z1849⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z233 65),Z3666,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z5301,Z1131,Z1131⟩,⟨Z1994,(R (R Z7261 u30 30) u94 94),Z1994,Z1994⟩,Z2777⟩,⟨⟨Z483,Z3885,Z483,Z483⟩,⟨Z1317,Z5601,Z1317,Z1317⟩,⟨Z2204,(R Z7478 u64 64),Z2204,Z2204⟩,Z2885⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4697 u60 60) u112 112) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1517 u94 94),Z5792,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2333 45),(R (R Z7784 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1005,Z1005⟩,⟨Z1876,(R Z6805 u64 64),Z1876,Z1876⟩,Z2661⟩,⟨⟨(R Z298 u78 78),Z3756,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1184 87),(R (R Z5379 u60 60) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2044,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2044,Z2044⟩,(R Z2810 u23 23)⟩,⟨⟨(R u43 Z519 43),Z4231,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1348,(R (R Z5635 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u107 Z2228 107),(R Z7577 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2942⟩,⟨⟨(R Z774 u95 95),(R Z4910 u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1669,(R (R Z5832 u60 60) u124 124),Z1669,Z1669⟩,(R Z2456 u64 64),(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3547,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1028,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1028,Z1028⟩,⟨(R u45 Z1904 45),(R (R Z6924 u16 16) u95 95),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u8 Z357 8),Z3799,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5408 u112 112),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u8 Z2064 8),(R (R Z7361 u16 16) u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z586 u16 16),Z4430,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1410 91),(R (R Z5722 u60 60) u124 124),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2247 43),(R (R Z7658 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2990⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4960 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1742,(R (R Z5860 u60 60) u124 124),Z1742,Z1742⟩,(R u113 Z2514 113),Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3313 u112 112) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z908 u22 22),Z5002,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1768,(R (R (R Z5867 u60 60) u112 112) u124 124),Z1768,Z1768⟩,(R u113 Z2519 113)⟩,⟨⟨Z161,Z3564,Z161,Z161⟩,⟨Z1035,(R (R Z5183 u78 78) u112 112),Z1035,Z1035⟩,⟨(R u109 Z1925 109),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u8 Z366 8),Z3816,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u87 Z1234 87),(R (R Z5415 u60 60) u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u8 Z2069 8),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2844⟩,⟨⟨Z596,(R (R Z4458 u60 60) u124 124),Z596,Z596⟩,⟨Z1425,(R (R Z5740 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u107 Z2277 107),(R Z7664 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z5040,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u43 Z1802 43),Z6456,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u1 Z195 1),Z3619,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨Z1976,(R (R Z7187 u16 16) u64 64),Z1976,Z1976⟩,Z2763⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨Z1287,(R (R (R Z5485 u22 22) u60 60) u124 124),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7429,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2872⟩,⟨⟨Z618,(R (R Z4612 u60 60) u124 124),Z618,Z618⟩,⟨(R Z1465 u124 124),Z5775,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2322 109),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z994,(R Z5084 u78 78),Z994,Z994⟩,⟨Z1859,(R Z6773 u16 16),Z1859,Z1859⟩,(R u113 Z2614 113)⟩,⟨⟨(R u8 Z249 8),Z3677,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1142 u94 94),(R (R Z5310 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2012,(R Z7286 u64 64),Z2012,Z2012⟩,Z2782⟩,⟨⟨Z500,(R (R Z4109 u60 60) u124 124),Z500,Z500⟩,⟨(R Z1328 u30 30),(R Z5612 u112 112),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2213 43),Z7506,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2890⟩,⟨⟨(R Z696 u30 30),(R Z4704 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1588,Z5806,Z1588,Z1588⟩,⟨(R u45 Z2339 45),(R (R Z7791 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R Z5151 u78 78),Z1016,Z1016⟩,⟨Z1882,(R (R Z6839 u30 30) u94 94),Z1882,Z1882⟩,Z2673⟩,⟨⟨(R u8 Z309 8),Z3762,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u87 Z1195 87) u95 95),Z5393,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2050,(R Z7332 u16 16),Z2050,Z2050⟩,Z2819⟩,⟨⟨(R u107 Z545 107),Z4274,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1356 u94 94),Z5641,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2234 107),(R Z7642 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2963⟩,⟨⟨(R (R Z826 u78 78) u112 112),Z4924,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R (R Z1674 u94 94) u95 95),Z5841,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R u49 Z2490 49),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,Z5013,Z924,Z924⟩,⟨Z1772,(R (R Z5993 u30 30) u94 94),Z1772,Z1772⟩,(R u49 Z2523 49)⟩,⟨⟨Z177,Z3589,Z177,Z177⟩,⟨Z1039,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1039,Z1039⟩,⟨Z1946,(R Z7056 u16 16),Z1946,Z1946⟩,(R u113 Z2725 113)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3823,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1242,(R Z5435 u22 22),Z1242,Z1242⟩,⟨Z2087,(R Z7385 u16 16),Z2087,Z2087⟩,Z2852⟩,⟨⟨Z603,Z4516,Z603,Z603⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R Z5747 u60 60) u124 124),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u45 Z2301 45),(R Z7681 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2999⟩⟩,⟨⟨⟨Z35,Z3395,Z35,Z35⟩,⟨(R u87 Z968 87),(R (R Z5051 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1819 107),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u1 Z213 1),Z3635,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1088,Z5273,Z1088,Z1088⟩,⟨Z1984,(R (R Z7229 u30 30) u94 94),Z1984,Z1984⟩,Z2770⟩,⟨⟨Z470,Z3877,Z470,Z470⟩,⟨Z1305,(R Z5495 u22 22),Z1305,Z1305⟩,⟨Z2176,(R (R Z7444 u30 30) u94 94),Z2176,Z2176⟩,Z2876⟩,⟨⟨(R u45 Z628 45),(R (R Z4664 u60 60) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1489 u30 30),(R (R (R Z5780 u60 60) u112 112) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2326 109),(R (R (R Z7772 u30 30) u94 94) u95 95),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z998,(R (R Z5093 u22 22) u78 78),Z998,Z998⟩,⟨Z1864,Z6781,Z1864,Z1864⟩,Z2628⟩,⟨⟨(R Z272 u22 22),Z3688,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1146 u94 94),Z5351,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2021,(R Z7297 u16 16),Z2021,Z2021⟩,Z2787⟩,⟨⟨(R Z507 u78 78),(R Z4138 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1335,Z5624,Z1335,Z1335⟩,⟨(R u43 Z2218 43),Z7526,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z747 u16 16),(R (R Z4724 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1630,(R (R Z5814 u60 60) u124 124),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7822 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1021,(R Z5161 u78 78),Z1021,Z1021⟩,⟨Z1886,(R (R Z6851 u30 30) u94 94),Z1886,Z1886⟩,(R Z2678 u124 124)⟩,⟨⟨(R u87 Z342 87),Z3767,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u87 Z1199 87) u95 95),Z5399,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u8 Z2056 8),(R Z7336 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u87 Z2823 87)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4304 u60 60) u124 124),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1390 91),Z5649,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2239 107),Z7647,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4941,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1678,(R (R Z5851 u60 60) u124 124),Z1678,Z1678⟩,(R u113 Z2507 113),Z3239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R Z5024 u112 112),Z928,Z928⟩,⟨Z1777,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1777,Z1777⟩,(R u49 Z2528 49)⟩,⟨⟨Z187,Z3609,Z187,Z187⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5216 u22 22),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1955,(R (R Z7109 u30 30) u94 94),Z1955,Z1955⟩,Z2736⟩,⟨⟨(R u1 Z408 1),Z3831,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1275 u27 27),(R (R (R Z5440 u22 22) u60 60) u124 124),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R (R Z2099 u72 72) u112 112),Z7399,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,(R Z2864 u64 64)⟩,⟨⟨Z610,(R (R Z4544 u60 60) u124 124),Z610,Z610⟩,⟨(R u91 Z1442 91),Z5753,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2312 45),(R (R Z7703 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z5058 u22 22) u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1833,(R Z6710 u64 64),Z1833,Z1833⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z227 65),Z3654,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1125,(R (R Z5295 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1991,(R (R (R Z7257 u30 30) u94 94) u95 95),Z1991,Z1991⟩,Z2774⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,⟨Z1311,(R (R (R Z5503 u22 22) u60 60) u124 124),Z1311,Z1311⟩,⟨Z2201,(R (R Z7456 u30 30) u94 94),Z2201,Z2201⟩,Z2880⟩,⟨⟨(R u109 Z660 109),(R (R Z4684 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R Z5787 u60 60) u124 124),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z87,Z3467,Z87,Z87⟩,⟨Z1002,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z1002,Z1002⟩,⟨Z1870,Z6794,Z1870,Z1870⟩,(R Z2650 u60 60)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3716,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u87 Z1178 87),Z5374,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2038,(R (R Z7306 u16 16) u64 64),Z2038,Z2038⟩,Z2801⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,Z5631,Z1342,Z1342⟩,⟨(R u43 Z2224 43),(R Z7560 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z755,(R (R Z4728 u60 60) u124 124),Z755,Z755⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5825 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7841 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3525,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1025,(R Z5168 u78 78),Z1025,Z1025⟩,⟨Z1890,(R Z6885 u16 16),Z1890,Z1890⟩,(R u49 Z2687 49)⟩,⟨⟨(R Z348 u72 72),Z3793,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1219,(R (R Z5405 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2060,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2060,Z2060⟩,Z2830⟩,⟨⟨Z565,(R (R (R Z4358 u22 22) u60 60) u124 124),Z565,Z565⟩,⟨(R (R u91 Z1407 91) u95 95),Z5711,(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u43 Z2243 43),(R (R Z7655 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2979⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4955 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5857 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2511 113),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,Z5032,Z932,Z932⟩,⟨Z1784,Z6312,Z1784,Z1784⟩,(R u113 Z2549 113)⟩,⟨⟨Z191,Z3615,Z191,Z191⟩,⟨(R Z1068 u23 23),Z5241,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1964,(R Z7176 u16 16),Z1964,Z1964⟩,(R Z2756 u22 22)⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1281 91),(R (R (R Z5470 u22 22) u60 60) u124 124),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7410 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2868⟩,⟨⟨Z614,Z4566,Z614,Z614⟩,⟨Z1450,Z5761,Z1450,Z1450⟩,⟨(R u109 Z2317 109),(R (R Z7734 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z5071 u78 78),Z990,Z990⟩,⟨Z1850,(R Z6764 u16 16),Z1850,Z1850⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z237 65),Z3668,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1133,Z5302,Z1133,Z1133⟩,⟨Z1995,(R (R Z7262 u30 30) u94 94),Z1995,Z1995⟩,Z2778⟩,⟨⟨Z488,Z3886,Z488,Z488⟩,⟨Z1321,Z5604,Z1321,Z1321⟩,⟨Z2205,(R Z7482 u64 64),Z2205,Z2205⟩,Z2886⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4698 u60 60) u112 112) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1518 u95 95),Z5796,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2335 45),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,(R Z5138 u78 78),Z1006,Z1006⟩,⟨Z1877,Z6819,Z1877,Z1877⟩,Z2664⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3758,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u87 Z1186 87),Z5382,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2046,(R Z7314 u16 16),Z2046,Z2046⟩,(R Z2813 u23 23)⟩,⟨⟨(R u43 Z521 43),(R (R Z4241 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1349,Z5636,Z1349,Z1349⟩,⟨(R u107 Z2229 107),(R (R Z7601 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2946⟩,⟨⟨(R Z775 u95 95),(R Z4913 u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1670,(R (R Z5835 u60 60) u124 124),Z1670,Z1670⟩,(R Z2457 u16 16),Z3211⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3551,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1029,(R Z5176 u78 78),Z1029,Z1029⟩,⟨(R u45 Z1905 45),(R Z6926 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u49 Z2700 49)⟩,⟨⟨(R u8 Z359 8),Z3800,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u87 Z1228 87),(R (R (R Z5409 u60 60) u112 112) u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u8 Z2065 8),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2834⟩,⟨⟨(R Z587 u16 16),Z4442,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u91 Z1411 91) u95 95),(R (R Z5729 u60 60) u124 124),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u43 Z2249 43),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2991⟩,⟨⟨Z883,(R (R Z4961 u22 22) u112 112),Z883,Z883⟩,⟨Z1753,(R (R Z5861 u60 60) u124 124),Z1753,Z1753⟩,(R u113 Z2515 113),Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3315 u112 112) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z920,Z5006,Z920,Z920⟩,⟨Z1769,(R (R Z5869 u60 60) u124 124),Z1769,Z1769⟩,(R u113 Z2520 113)⟩,⟨⟨Z165,Z3566,Z165,Z165⟩,⟨Z1036,(R (R (R (R Z5184 u60 60) u78 78) u112 112) u124 124),Z1036,Z1036⟩,⟨(R u109 Z1930 109),(R Z7021 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u8 Z369 8),Z3817,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u87 Z1236 87),(R (R Z5416 u60 60) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2076,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z2076,Z2076⟩,Z2846⟩,⟨⟨Z597,(R (R Z4459 u60 60) u124 124),Z597,Z597⟩,⟨Z1427,Z5741,Z1427,Z1427⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z7666 u64 64) u95 95),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z959 u23 23),(R (R Z5044 u60 60) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1804 43),Z6476,(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,Z5264,Z1077,Z1077⟩,⟨Z1979,(R (R Z7193 u30 30) u94 94),Z1979,Z1979⟩,Z2764⟩,⟨⟨Z460,Z3874,Z460,Z460⟩,⟨(R u91 Z1292 91),(R Z5488 u22 22),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7433 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2873⟩,⟨⟨(R u45 Z622 45),(R (R Z4640 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1466,(R (R Z5776 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u109 Z2323 109),(R Z7758 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R (R (R Z5085 u60 60) u78 78) u124 124),Z995,Z995⟩,⟨Z1861,(R Z6774 u16 16),Z1861,Z1861⟩,(R u113 Z2616 113)⟩,⟨⟨(R u8 Z251 8),Z3680,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1143 u94 94),(R (R Z5311 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2017,(R Z7292 u64 64),Z2017,Z2017⟩,Z2783⟩,⟨⟨Z501,(R (R Z4111 u60 60) u124 124),Z501,Z501⟩,⟨(R Z1330 u30 30),(R (R Z5614 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2214 43),Z7507,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2891⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4710 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5807 u112 112),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2360 109),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1017,Z1017⟩,⟨Z1883,Z6843,Z1883,Z1883⟩,(R Z2675 u124 124)⟩,⟨⟨Z315,Z3763,Z315,Z315⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z5394 u60 60) u124 124),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2051,(R Z7333 u16 16),Z2051,Z2051⟩,(R u87 Z2820 87)⟩,⟨⟨(R u107 Z547 107),Z4276,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1358 u94 94),(R (R (R Z5644 u60 60) u112 112) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2235 107),(R (R Z7643 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2964⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),Z4931,(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R (R Z5844 u60 60) u112 112) u124 124),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,(R u49 Z2495 49),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,Z5014,Z925,Z925⟩,⟨Z1774,(R (R Z6065 u30 30) u94 94),Z1774,Z1774⟩,(R u49 Z2525 49)⟩,⟨⟨Z181,Z3591,Z181,Z181⟩,⟨Z1040,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1040,Z1040⟩,⟨Z1949,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1949,Z1949⟩,(R u113 Z2726 113)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3825,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1245,(R Z5436 u22 22),Z1245,Z1245⟩,⟨(R Z2096 u112 112),(R (R Z7387 u16 16) u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2853⟩,⟨⟨Z605,(R (R Z4541 u60 60) u124 124),Z605,Z605⟩,⟨(R (R Z1437 u27 27) u60 60),Z5749,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u45 Z2309 45),(R Z7686 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z969 87),(R (R Z5054 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1827 107),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z221 65),Z3637,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R (R Z5274 u60 60) u124 124),Z1093,Z1093⟩,⟨Z1985,(R (R Z7239 u30 30) u94 94),Z1985,Z1985⟩,Z2771⟩,⟨⟨Z471,Z3878,Z471,Z471⟩,⟨Z1307,(R (R (R Z5496 u22 22) u60 60) u124 124),Z1307,Z1307⟩,⟨Z2177,Z7447,Z2177,Z2177⟩,Z2877⟩,⟨⟨(R u45 Z634 45),Z4677,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1490 u30 30),(R (R Z5783 u60 60) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2327 109),(R (R (R Z7774 u30 30) u94 94) u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R (R Z5094 u22 22) u78 78),Z999,Z999⟩,⟨Z1866,(R (R Z6784 u30 30) u94 94),Z1866,Z1866⟩,Z2634⟩,⟨⟨Z283,Z3708,Z283,Z283⟩,⟨(R Z1147 u94 94),(R Z5368 u112 112),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2022,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2022,Z2022⟩,Z2789⟩,⟨⟨(R Z508 u78 78),(R (R Z4172 u78 78) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1336,Z5625,Z1336,Z1336⟩,⟨(R u43 Z2221 43),(R (R Z7532 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z748 u16 16),(R (R Z4725 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5815 u60 60) u124 124),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7826 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1022,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1022,Z1022⟩,⟨Z1887,(R (R Z6853 u30 30) u94 94),Z1887,Z1887⟩,(R Z2679 u124 124)⟩,⟨⟨(R u87 Z343 87),Z3769,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1200 87) u95 95),Z5401,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2057,(R Z7337 u16 16),Z2057,Z2057⟩,Z2827⟩,⟨⟨(R u107 Z556 107),(R Z4345 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1394 91),(R (R Z5650 u60 60) u124 124),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2240 107),(R Z7651 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2969 u60 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4947 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2508 113),Z3248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3326,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z5025,Z929,Z929⟩,⟨Z1780,(R (R Z6289 u16 16) u64 64),Z1780,Z1780⟩,(R u49 Z2529 49)⟩,⟨⟨(R Z188 u72 72),Z3612,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5218 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1956,(R (R Z7139 u30 30) u94 94),Z1956,Z1956⟩,Z2742⟩,⟨⟨(R u1 Z414 1),Z3833,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1276 u27 27),(R Z5442 u22 22),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R (R Z2100 u72 72) u112 112),Z7401,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,(R Z2865 u64 64)⟩,⟨⟨Z611,Z4554,Z611,Z611⟩,⟨(R u91 Z1444 91),Z5754,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2313 109),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5063 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1837,(R Z6715 u16 16),Z1837,Z1837⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z231 65),Z3656,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1127,(R Z5298 u112 112),Z1127,Z1127⟩,⟨Z1992,(R (R Z7259 u30 30) u94 94),Z1992,Z1992⟩,Z2775⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,⟨Z1315,(R (R (R Z5506 u22 22) u60 60) u124 124),Z1315,Z1315⟩,⟨Z2202,(R (R Z7459 u30 30) u94 94),Z2202,Z2202⟩,Z2882⟩,⟨⟨(R u109 Z663 109),Z4686,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5789,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R (R Z7782 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,(R (R Z5101 u22 22) u78 78),Z1003,Z1003⟩,⟨Z1873,Z6796,Z1873,Z1873⟩,Z2651⟩,⟨⟨(R Z296 u72 72),Z3733,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u87 Z1180 87),(R Z5377 u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2041,(R Z7308 u16 16),Z2041,Z2041⟩,Z2804⟩,⟨⟨Z512,(R (R (R Z4180 u60 60) u78 78) u124 124),Z512,Z512⟩,⟨Z1343,(R Z5633 u112 112),Z1343,Z1343⟩,⟨(R u43 Z2225 43),(R (R Z7569 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z772,(R Z4904 u78 78),Z772,Z772⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5828 u112 112),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2420 107) 109),(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3545,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1026,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1026,Z1026⟩,⟨(R u45 Z1892 45),(R (R Z6892 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u8 Z354 8),Z3794,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1220 8),Z5406,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2062 8),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u87 Z2831 87)⟩,⟨⟨Z573,(R (R (R Z4359 u22 22) u60 60) u124 124),Z573,Z573⟩,⟨(R (R u91 Z1408 91) u95 95),Z5713,(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u43 Z2244 43),(R (R Z7656 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2982⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4957 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5858,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2512 113),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,(R (R Z5033 u60 60) u124 124),Z933,Z933⟩,⟨(R u43 Z1789 43),Z6332,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z192 u72 72),Z3616,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1070 87),(R (R Z5244 u60 60) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1965,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1965,Z1965⟩,(R Z2757 u22 22)⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1283 91),(R Z5473 u22 22),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7424,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2869⟩,⟨⟨Z615,(R (R Z4578 u60 60) u124 124),Z615,Z615⟩,⟨Z1451,(R (R Z5765 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2319 109),(R (R Z7735 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,(R Z5080 u78 78),Z991,Z991⟩,⟨Z1853,(R Z6765 u16 16),Z1853,Z1853⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z239 65),Z3670,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1134,Z1134⟩,⟨Z1996,(R (R Z7263 u30 30) u94 94),Z1996,Z1996⟩,Z2779⟩,⟨⟨Z489,Z3951,Z489,Z489⟩,⟨Z1322,(R (R Z5605 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2206,(R Z7488 u64 64),Z2206,Z2206⟩,Z2887⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4699 u60 60) u112 112) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1575,Z5798,Z1575,Z1575⟩,⟨(R u45 Z2336 45),(R (R Z7787 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1007,(R Z5142 u78 78),Z1007,Z1007⟩,⟨Z1879,(R (R Z6820 u30 30) u94 94),Z1879,Z1879⟩,Z2666⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨(R u87 Z1187 87),(R Z5385 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2047,(R Z7315 u16 16),Z2047,Z2047⟩,Z2815⟩,⟨⟨(R u43 Z525 43),(R (R Z4242 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1353,Z5637,Z1353,Z1353⟩,⟨(R u107 Z2230 107),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2952⟩,⟨⟨(R Z776 u95 95),(R Z4917 u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1671,(R (R Z5836 u60 60) u124 124),Z1671,Z1671⟩,(R (R Z2458 u16 16) u64 64),Z3226⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3553,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1030,(R (R Z5178 u78 78) u112 112),Z1030,Z1030⟩,⟨Z1913,(R (R Z6973 u30 30) u94 94),Z1913,Z1913⟩,(R u113 Z2708 113)⟩,⟨⟨(R u8 Z360 8),Z3810,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u87 Z1229 87),(R Z5410 u112 112),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2066,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2066,Z2066⟩,Z2840⟩,⟨⟨(R Z588 u16 16),Z4446,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u91 Z1412 91) u95 95),(R (R Z5735 u60 60) u124 124),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u43 Z2251 43),(R Z7661 u95 95),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2992⟩,⟨⟨(R Z905 u22 22),(R Z4962 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1754,Z5862,Z1754,Z1754⟩,(R u113 Z2516 113),Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3316 u112 112) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,Z5008,Z922,Z922⟩,⟨Z1770,(R (R Z5870 u60 60) u124 124),Z1770,Z1770⟩,(R u113 Z2521 113)⟩,⟨⟨Z175,Z3582,Z175,Z175⟩,⟨Z1037,(R (R Z5185 u78 78) u112 112),Z1037,Z1037⟩,⟨Z1939,(R Z7026 u64 64),Z1939,Z1939⟩,(R u113 Z2719 113)⟩,⟨⟨(R u8 Z372 8),Z3818,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1238,Z5417,Z1238,Z1238⟩,⟨Z2078,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2078,Z2078⟩,Z2847⟩,⟨⟨Z599,(R (R Z4460 u60 60) u124 124),Z599,Z599⟩,⟨Z1430,(R (R (R Z5744 u60 60) u112 112) u124 124),Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R Z7677 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3392,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z960 u27 27),(R Z5047 u112 112),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1815 107),Z6552,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u1 Z201 1),Z3632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1082 87),(R (R Z5265 u60 60) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1981,(R Z7201 u64 64),Z1981,Z1981⟩,Z2768⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,⟨(R u91 Z1293 91),(R (R (R Z5491 u22 22) u60 60) u124 124),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2155,(R (R Z7435 u30 30) u94 94),Z2155,Z2155⟩,Z2874⟩,⟨⟨(R u45 Z625 45),Z4650,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1477,Z5778,Z1477,Z1477⟩,⟨(R u109 Z2324 109),(R Z7762 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,(R (R Z5089 u22 22) u78 78),Z996,Z996⟩,⟨Z1862,(R (R Z6778 u16 16) u64 64),Z1862,Z1862⟩,(R u113 Z2617 113)⟩,⟨⟨(R u8 Z258 8),Z3683,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1144,(R (R (R Z5324 u22 22) u60 60) u124 124),Z1144,Z1144⟩,⟨Z2018,(R Z7293 u16 16),Z2018,Z2018⟩,Z2784⟩,⟨⟨Z505,(R (R Z4112 u60 60) u124 124),Z505,Z505⟩,⟨(R Z1332 u30 30),Z5618,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2216 43),(R Z7511 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2892⟩,⟨⟨Z724,(R (R Z4712 u60 60) u124 124),Z724,Z724⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R (R Z5808 u60 60) u112 112) u124 124),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2361 109),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,(R Z5157 u78 78),Z1018,Z1018⟩,⟨Z1884,(R Z6847 u64 64),Z1884,Z1884⟩,(R Z2676 u124 124)⟩,⟨⟨Z318,Z3764,Z318,Z318⟩,⟨(R u87 Z1197 87),Z5395,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2053 8),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2821⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4296 u112 112),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1359 u94 94),(R Z5645 u112 112),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2236 107),Z7645,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2965⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),(R (R Z4934 u60 60) u124 124),(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,⟨(R Z1676 u95 95),(R (R Z5847 u60 60) u124 124),(R Z1676 u95 95),(R Z1676 u95 95)⟩,(R u49 Z2505 49),Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5018 u60 60) u124 124),Z926,Z926⟩,⟨Z1775,(R Z6100 u64 64),Z1775,Z1775⟩,(R u49 Z2526 49)⟩,⟨⟨Z182,Z3595,Z182,Z182⟩,⟨Z1041,(R (R Z5205 u60 60) u124 124),Z1041,Z1041⟩,⟨Z1950,(R Z7062 u16 16),Z1950,Z1950⟩,Z2731⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3829,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1253 u72 72),(R Z5437 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R Z7391 u16 16) u64 64),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,Z2856⟩,⟨⟨Z608,(R (R Z4542 u60 60) u124 124),Z608,Z608⟩,⟨(R u91 Z1440 91),(R (R Z5750 u60 60) u124 124),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2310 45),(R Z7696 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),(R (R Z5055 u60 60) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u107 Z1828 107),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2574⟩,⟨⟨(R u65 Z225 65),Z3639,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,(R (R Z5282 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1988,(R (R Z7248 u30 30) u94 94),Z1988,Z1988⟩,Z2772⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,⟨Z1309,(R Z5498 u22 22),Z1309,Z1309⟩,⟨Z2178,Z7448,Z2178,Z2178⟩,Z2878⟩,⟨⟨(R u109 Z657 109),Z4679,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1491 u30 30),Z5785,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2328 109),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1000,(R (R Z5095 u22 22) u78 78),Z1000,Z1000⟩,⟨Z1867,Z6788,Z1867,Z1867⟩,Z2647⟩,⟨⟨Z292,Z3710,Z292,Z292⟩,⟨(R u87 Z1175 87),Z5369,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2029,(R (R Z7299 u16 16) u95 95),Z2029,Z2029⟩,Z2793⟩,⟨⟨Z509,(R (R (R Z4177 u60 60) u78 78) u124 124),Z509,Z509⟩,⟨Z1337,Z5628,Z1337,Z1337⟩,⟨(R u43 Z2222 43),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2916⟩,⟨⟨(R Z749 u16 16),(R (R Z4726 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5819,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7829 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3205⟩⟩,⟨⟨⟨Z139,Z3521,Z139,Z139⟩,⟨Z1023,(R Z5165 u78 78),Z1023,Z1023⟩,⟨Z1888,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1888,Z1888⟩,(R Z2680 u124 124)⟩,⟨⟨(R u87 Z345 87),Z3771,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1201,(R Z5403 u112 112),Z1201,Z1201⟩,⟨(R u8 Z2058 8),(R Z7338 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u87 Z2828 87)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4347 u22 22),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1395 91),(R (R Z5651 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2241 107),(R (R (R Z7652 u30 30) u94 94) u95 95),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4949 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5855 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2509 113),Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R (R Z5026 u60 60) u124 124),Z930,Z930⟩,⟨Z1781,(R (R Z6292 u16 16) u64 64),Z1781,Z1781⟩,(R u49 Z2530 49)⟩,⟨⟨(R Z189 u72 72),Z3613,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5219 u22 22) u60 60) u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1959,(R (R (R Z7144 u30 30) u64 64) u94 94),Z1959,Z1959⟩,Z2748⟩,⟨⟨(R u65 Z434 65),Z3842,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u27 27),(R Z5458 u22 22),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R Z2101 u72 72) u112 112),Z7405,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,(R Z2866 u64 64)⟩,⟨⟨Z612,Z4557,Z612,Z612⟩,⟨(R u91 Z1445 91),Z5755,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2315 109),(R Z7732 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3433,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z982 91),(R Z5067 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1840,(R (R Z6722 u30 30) u94 94),Z1840,Z1840⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z232 65),Z3665,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,(R (R Z5300 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1993,(R (R Z7260 u30 30) u94 94),Z1993,Z1993⟩,Z2776⟩,⟨⟨Z481,Z3884,Z481,Z481⟩,⟨Z1316,(R (R (R Z5507 u22 22) u60 60) u124 124),Z1316,Z1316⟩,⟨Z2203,(R (R (R Z7460 u30 30) u64 64) u94 94),Z2203,Z2203⟩,Z2883⟩,⟨⟨(R u109 Z664 109),Z4690,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5791 u112 112),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2332 45),(R (R Z7783 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R Z5117 u78 78),Z1004,Z1004⟩,⟨Z1875,Z6801,Z1875,Z1875⟩,Z2660⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3735,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u87 Z1181 87),Z5378,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2043,(R Z7310 u16 16),Z2043,Z2043⟩,(R Z2809 u23 23)⟩,⟨⟨(R u43 Z516 43),Z4229,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1347,Z5634,Z1347,Z1347⟩,⟨(R u107 Z2227 107),Z7572,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z773 u95 95),(R Z4905 u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1668,(R (R (R Z5829 u60 60) u112 112) u124 124),Z1668,Z1668⟩,(R u109 (R u107 Z2421 107) 109),(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3546,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1027,(R Z5174 u78 78),Z1027,Z1027⟩,⟨(R u45 Z1899 45),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u49 Z2693 49)⟩,⟨⟨(R u8 Z356 8),Z3795,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1221 8),Z5407,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2063,(R Z7357 u16 16),Z2063,Z2063⟩,(R u87 Z2832 87)⟩,⟨⟨Z579,(R (R (R Z4360 u22 22) u60 60) u124 124),Z579,Z579⟩,⟨(R (R u91 Z1409 91) u95 95),(R (R Z5714 u60 60) u124 124),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u43 Z2246 43),(R (R Z7657 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2989⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4958 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1731,Z5859,Z1731,Z1731⟩,(R u113 Z2513 113),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z5038,Z934,Z934⟩,⟨(R u43 Z1792 43),(R Z6400 u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z193 u72 72),Z3617,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1071 87),Z5245,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1967,(R (R Z7180 u16 16) u95 95),Z1967,Z1967⟩,(R Z2759 u22 22)⟩,⟨⟨(R u65 Z449 65),Z3866,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1284 91),(R (R (R Z5478 u22 22) u60 60) u124 124),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7425 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2870⟩,⟨⟨Z616,(R (R Z4580 u60 60) u124 124),Z616,Z616⟩,⟨Z1453,Z5768,Z1453,Z1453⟩,⟨(R u109 Z2320 109),(R (R Z7736 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R Z5081 u78 78),Z992,Z992⟩,⟨Z1856,(R Z6767 u16 16),Z1856,Z1856⟩,(R u113 Z2605 113)⟩,⟨⟨Z244,Z3672,Z244,Z244⟩,⟨Z1137,(R (R Z5307 u60 60) u124 124),Z1137,Z1137⟩,⟨Z1999,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1999,Z1999⟩,Z2780⟩,⟨⟨Z495,(R (R Z3962 u60 60) u124 124),Z495,Z495⟩,⟨Z1323,Z5606,Z1323,Z1323⟩,⟨(R u43 Z2210 43),Z7502,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2888⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z4700 u60 60) u112 112) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1576,Z5803,Z1576,Z1576⟩,⟨(R u45 Z2337 45),(R (R Z7788 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1008,Z1008⟩,⟨Z1880,Z6824,Z1880,Z1880⟩,Z2667⟩,⟨⟨(R u8 Z305 8),Z3760,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u87 Z1190 87),(R (R Z5387 u60 60) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2048,(R (R Z7319 u16 16) u64 64),Z2048,Z2048⟩,(R u87 Z2817 87)⟩,⟨⟨(R u43 Z530 43),(R (R Z4243 u60 60) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1354 u94 94),Z5639,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2232 107),(R Z7622 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2953⟩,⟨⟨Z809,(R (R (R Z4918 u60 60) u78 78) u124 124),Z809,Z809⟩,⟨(R (R Z1672 u94 94) u95 95),Z5839,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,(R (R Z2459 u16 16) u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3557,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1031,(R Z5179 u78 78),Z1031,Z1031⟩,⟨(R u109 Z1918 109),(R (R Z6992 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u8 Z363 8),Z3811,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u87 Z1231 87),(R (R Z5412 u60 60) u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u8 Z2067 8),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2841⟩,⟨⟨(R Z590 u16 16),(R Z4452 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1413,(R Z5738 u112 112),Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R Z7662 u95 95),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4963 u22 22) u60 60) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1755,(R (R (R Z5863 u60 60) u112 112) u124 124),Z1755,Z1755⟩,(R u113 Z2517 113),Z3305⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33793 ok33793)
