import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s43061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443547838) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 1144026468625399884) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139650863194294) (lf 950350790235832332) (lf 139650863194294) (lf 139650863194294)) (node (lf 123709958095008) (lf 1044928582776586282) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 10268778631) (lf 3375425) (lf 10268778631) (lf 10268778631)) (node (lf 3020251149) (lf 8855247886883911794712) (lf 3020251149) (lf 3020251149)) (node (lf 128107132035209) (lf 114361960652862) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016103) (lf 93469628776486) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600770206283894702214) (lf 3195253) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 109964048269376) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573321) (lf 8707502790911056789516) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 130854232637496) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 136901614297269) (lf 8265096202707324796972) (lf 136901614297269) (lf 136901614297269)) (node (lf 5973385241) (lf 8781478919489890746382) (lf 5973385241) (lf 5973385241)) (lf 2023543))) (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 112159850332176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 122609506304014) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 12751994942) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3424585) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 9150593950447406153752) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 15570108511) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 936849888971784234) (lf 15906726059) (lf 15906726059))) (node (node (lf 10805715087) (lf 3506557) (lf 10805715087) (lf 10805715087)) (node (lf 1098979476296319140) (lf 139651399532616) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8855446076609906966728) (lf 6567779557548658819084) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107217) (lf 129755526299716) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520954929289) (lf 16913031292) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 9298077846437966217268) (lf 16711622809) (lf 16711622809)) (node (lf 1007643) (lf 765699907515662356) (lf 1007643) (lf 1007643)) (lf 66528440295481))) (node (node (node (lf 13221568645) (lf 3490073) (lf 13221568645) (lf 13221568645)) (node (lf 15503515783) (lf 9150395787665754980368) (lf 15503515783) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 116011228725310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 6567806592340562624548) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3473749) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1417361) (lf 100067101294636) (lf 1417361) (lf 1417361)) (node (lf 121510062301325) (lf 936830095480487944) (lf 121510062301325) (lf 121510062301325)) (node (lf 110016824868412175078228012) (lf 129753781469226) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013707411) (lf 1008913528579162128) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 136353669906516) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 97865930522636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9224480056519836713138)) (node (node (lf 1302559) (lf 918841537910636588) (lf 1302559) (lf 1302559)) (node (lf 1024045) (lf 9298059833138968330294) (lf 1024045) (lf 1024045)) (node (lf 2056347) (lf 6789203541226405904404) (lf 2056347) (lf 2056347)) (lf 8389615723))) (node (node (node (lf 11208351879) (lf 3326247) (lf 11208351879) (lf 11208351879)) (node (lf 1515657) (lf 116558433779736) (lf 1515657) (lf 1515657)) (node (lf 40136939708425) (lf 1071979318001647654) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 936853187104063524) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973579) (lf 3162467) (lf 1140973579) (lf 1140973579)) (node (lf 1089971177462849698) (lf 116560312827956) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 100949364644899552838074382) (lf 8781505937789120135176) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 129754318340146) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 810731505810817156) (lf 13087522846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953558581) (lf 8855211861385427648542) (lf 35737953558581) (lf 35737953558581)) (node (lf 974919) (lf 134149814779916) (lf 974919) (lf 974919)) (lf 139104933028069)) (node (node (lf 8191210140627843104918) (lf 1135014320695902262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 8265096213702441074752) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 801730904363253796) (lf 778319) (lf 778319)) (lf 1139548161054703836)))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 1080987068958376032) (lf 1335331) (lf 1335331)) (node (lf 139650796011678) (lf 1004407179904008204) (lf 139650796011678) (lf 139650796011678)) (node (lf 106994141370981130044981282) (lf 1062947379332612146) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731907717) (lf 3506497) (lf 9731907717) (lf 9731907717)) (node (lf 7315234853) (lf 8264961083723387158552) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249747592) (lf 1071972722542493758) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016101) (lf 936853187238281254) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 7852171285) (lf 123158187999296) (lf 7852171285) (lf 7852171285)) (node (lf 123709085573265) (lf 81373255860236) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788374734) (lf 1044949475510779966) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 7527136372163099492404) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 9002866869972572291086) (lf 8120901705) (lf 8120901705)) (lf 16712130803))) (node (node (node (lf 1409359877) (lf 3408145) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 131951059927056) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 14966439950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 13154648132) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3391821) (lf 13624254603) (lf 13624254603)) (node (lf 7449436199) (lf 100066161770526) (lf 7449436199) (lf 7449436199)) (node (lf 12249052438445024641036) (lf 15839518828) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846250155) (lf 8560145027595900534826) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 131955086458956) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 936838891842076684) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856721) (lf 1099005866386817128) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094446217) (lf 819744752982736926) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 9371873829932193398836) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1044923084413141012) (lf 1810635) (lf 1810635)) (lf 13872496543863466033208))) (node (node (node (lf 11074183301) (lf 3440927) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 9150512881256066826256) (lf 11208532105) (lf 11208532105)) (node (lf 5302198343) (lf 14966980768) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 93469494558756) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3424599) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174653585) (lf 113261241024556) (lf 16174653585) (lf 16174653585)) (node (lf 8707854109071898132676) (lf 765699906710355976) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 8707691962986127622194) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 136354475212896) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269653364932) (lf 101164465455116) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727597867109)) (node (node (lf 10551960982613777399822) (lf 1116987276527599660) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389042221) (lf 9298276005921082507318) (lf 8389042221) (lf 8389042221)) (node (lf 6510321741) (lf 97866467393556) (lf 6510321741) (lf 6510321741)) (lf 16980599027))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (node (lf 12101460469257547055112) (lf 14161362986) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870068535266164902) (lf 936856485638996004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301739535) (lf 3309929) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 131405666967695) (lf 1062963870396416008) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007367613317292) (lf 104465953177656) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087250813060) (lf 13087637548) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524816023607) (lf 9150395795362336374814) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728711) (lf 765699907113009166) (lf 1728711) (lf 1728711)) (lf 136905641205941)) (node (node (lf 88521357598865) (lf 954870336271843392) (lf 88521357598865) (lf 88521357598865)) (node (lf 516127) (lf 9372081009808703979598) (lf 516127) (lf 516127)) (node (lf 1827023) (lf 114360216453156) (lf 1827023) (lf 1827023)) (lf 1139548161054703836)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 83572547584016) (lf 417827) (lf 417827)) (node (lf 106115691389089) (lf 1098994316951322636) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876163) (lf 114361558630456) (lf 1876163) (lf 1876163))) (node (node (lf 13490004101) (lf 3195205) (lf 13490004101) (lf 13490004101)) (node (lf 11611234445) (lf 7822284261949826400280) (lf 11611234445) (lf 11611234445)) (node (lf 7181279307) (lf 14161576004) (lf 7181279307) (lf 7181279307)) (node (lf 16175145161) (lf 129753513033766) (lf 16175145161) (lf 16175145161))) (node (node (lf 149534722342920) (lf 3506553) (lf 149534722342920) (lf 149534722342920)) (node (lf 99517816152213) (lf 139650862661696) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 828750301762093068) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 127556100358206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330428896601853558792) (lf 15033983072) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 8855301945472603127860) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 1044949472289554446) (lf 761931) (lf 761931)) (lf 17114783987))) (node (node (node (lf 2483134469) (lf 3178773) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 6346391609265000529936) (lf 15369281669) (lf 15369281669)) (node (lf 125908377215173) (lf 950360686377500692) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 134154378543220) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3359055) (lf 11476885643) (lf 11476885643)) (node (lf 4228177935) (lf 113260301500446) (lf 4228177935) (lf 4228177935)) (node (lf 114912724082885) (lf 720652915320127496) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722712141) (lf 107763548586026) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14026940553) (lf 878285499884830736) (lf 14026940553) (lf 14026940553)) (node (lf 65424767508519) (lf 116562057658446) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728707) (lf 6567806579146423091212) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 15973613678) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 828746454143238280) (lf 954870333990141982) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1007659) (lf 9372080995515052818484) (lf 1007659) (lf 1007659)) (node (lf 1827019) (lf 6567779561946705330196) (lf 1827019) (lf 1827019)) (lf 136905641238713))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 86871619387416) (lf 1908903) (lf 1908903)) (node (lf 13893181639) (lf 134154579869812) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 8707664933691781955620) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3318163) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174817425) (lf 136350985551916) (lf 16174817425) (lf 16174817425)) (node (lf 8707854107422429315212) (lf 1062937482117349384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 7231979458684443410482) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182981059645083369476) (lf 878301993096364056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 138554572243056) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 107761535320076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329169461)) (node (node (lf 88521357615247) (lf 1008913530995081268) (lf 88521357615247) (lf 88521357615247)) (node (lf 532543) (lf 8855337980866691924032) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 107762072190996) (lf 8389369933) (lf 8389369933)) (lf 1144052860663513322))) (node (node (node (lf 13745036271621) (lf 3424567) (lf 13745036271621) (lf 13745036271621)) (node (lf 128654404575394) (lf 7822194189957278826520) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912455614661) (lf 1098994319501459506) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454227529) (lf 13959987236) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 87420906365067) (lf 3285391) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187621) (lf 112162400469046) (lf 3557187621) (lf 3557187621)) (node (lf 8191291231262545068174) (lf 9003074032256896827400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 1044949475108126776) (lf 7584211023) (lf 7584211023))) (node (node (lf 2080563219) (lf 13087703092) (lf 2080563219) (lf 2080563219)) (node (lf 66524279119897) (lf 9371765731446508404766) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826967) (lf 10738581518) (lf 1826967) (lf 1826967)) (lf 139104664330421)) (node (node (lf 123705863954577) (lf 1144021520621748288) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341879) (lf 116009215262728) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 765703206855852070) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902398014)))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 98965710602256) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1004392886386851854) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 882809991307231294) (lf 1892547) (lf 1892547))) (node (node (lf 13490135177) (lf 3342661) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125901) (lf 7822320290746845429784) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 1728720) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 8560090984400371990570) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956877) (lf 3375485) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 123158724870216) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353737) (lf 1044923083876270092) (lf 132506252353737) (lf 132506252353737)) (node (lf 202317723713644) (lf 1062963874422947908) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 10330573028832560988168) (lf 16644333688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 136901614280857) (lf 9150485879449511854132) (lf 136901614280857) (lf 136901614280857)) (node (lf 1007699) (lf 129751902421006) (lf 1007699) (lf 1007699)) (lf 16577781943))) (node (node (node (lf 4630814725) (lf 3375385) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 7379472327789397770256) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 14161182740) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 15839002732) (lf 7852564549) (lf 7852564549))) (node (node (lf 42332338626571) (lf 3490127) (lf 42332338626571) (lf 42332338626571)) (node (lf 1360147564766511142) (lf 136350046027806) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 130305886871693) (lf 7231763262812585050120) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 13960036394) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1812111379) (lf 878301992559493136) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 138552290541646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 93467883945996) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 134155988795496) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 1144021518340046878) (lf 253979) (lf 253979)) (node (lf 532525) (lf 8265006136212335362102) (lf 532525) (lf 532525)) (node (lf 2056403) (lf 9002749779680795328532) (lf 2056403) (lf 2056403)) (lf 136905708339384))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9597689991) (lf 9597689991)) (node (lf 1908901) (lf 105563317338136) (lf 1908901) (lf 1908901)) (node (lf 13893165191) (lf 950363985986175012) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 8707691955289546227748) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891648401546) (lf 3473761) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 92487031301390908245950482) (lf 105565196386356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322920488879339946054) (lf 90169080578056) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590573) (lf 104465550524466) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190661) (lf 1080971123154092056) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 139654889193596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680007) (lf 13959790604) (lf 680007) (lf 680007)) (lf 136905641320661)) (node (node (lf 105014166282383) (lf 954870335600754742) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211743) (lf 8265060184905422045248) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 129752305074196) (lf 14832804045) (lf 14832804045)) (lf 8389501021))) (node (node (node (lf 9740205143287027277830) (lf 3277113) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1044951124375568440) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 130852890460196) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412501) (lf 131953610063926) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858317001) (lf 134149546344456) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 8707908139066776682552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 12886237248) (lf 10268893319) (lf 10268893319)) (node (lf 11511308765289750364184) (lf 9372080983420424912926) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1108007568218308758) (lf 93468018163726) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 9298276040563618382004)) (node (node (lf 123708011454617) (lf 1080973874818842696) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117047) (lf 1062965519663857672) (lf 140200686117047) (lf 140200686117047)) (node (lf 193520556818520) (lf 828755800662409258) (lf 193520556818520) (lf 193520556818520)) (lf 140204578889919))))) (node (node (node (node (node (lf 90117) (lf 1148555359906676926) (lf 90117) (lf 90117)) (node (lf 1008911880453079184) (lf 1080980469741125716) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1144019871287656606) (lf 1004393985764278284) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714698912) (lf 1062942981286101034) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 110511187370119) (lf 3408193) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234859) (lf 9150395792063801491480) (lf 7315234859) (lf 7315234859)) (node (lf 1044949476249747652) (lf 1044951124778221630) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 6789203551122010554406) (lf 15638257865) (lf 15638257865))) (node (node (lf 927820697673220230) (lf 3309941) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325255864341) (lf 112163071557696) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595529) (lf 720657313635139596) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 936856487383826494) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282224791) (lf 13691543628) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 7084369478396991160372) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 9002839848374808018958) (lf 6510288969) (lf 6510288969)) (lf 8523817079))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 113259361976336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 1071972719321268238) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 114362363936836) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3457353) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 9298275989428408090648) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 1099008065611399276) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 8707691958588081111082) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817679) (lf 3359103) (lf 114909770817679) (lf 114909770817679)) (node (lf 1098979476296319124) (lf 113263388508236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8855378520966094717072) (lf 6789140486433576091660) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194349) (lf 130855037943876) (lf 16175194349) (lf 16175194349))) (node (node (lf 101715631349911) (lf 17046986878) (lf 101715631349911) (lf 101715631349911)) (node (lf 9150449853405433594008) (lf 8855364995867386429492) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 104576584825608356753915930) (lf 801728704534691860) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528306077753))) (node (node (node (lf 10000375941) (lf 3522841) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298439) (lf 9297969740255699828752) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 122608298491966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 7010528450110397169700) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270329483268) (lf 3490133) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1974445) (lf 105564659515436) (lf 1974445) (lf 1974445)) (node (lf 130306155323533) (lf 8707529810309797806088) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 130853293113386) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 1135014318145765392) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 138552693194836) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 7010591487311040937996) (lf 134705007206597) (lf 134705007206597)) (lf 2007157)) (node (node (lf 34636696870935) (lf 1008900885470511148) (lf 34636696870935) (lf 34636696870935)) (node (lf 4362510381) (lf 9298077847537477845046) (lf 4362510381) (lf 4362510381)) (node (lf 9224371956932425629850) (lf 7010564470111323176980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1024123))) (node (node (node (lf 13355835527) (lf 3359023) (lf 13355835527) (lf 13355835527)) (node (lf 1908921) (lf 123155503644696) (lf 1908921) (lf 1908921)) (node (lf 57729259986953) (lf 14161330214) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 8560145024297365651492) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973575) (lf 3309923) (lf 1140973575) (lf 1140973575)) (node (lf 8929043885775664726162) (lf 123157382692916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858300559) (lf 104462731952136) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855504637150434525356) (lf 130853829984306) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954846693886673028) (lf 11543085091) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 9371720695450234617886) (lf 31339772813337) (lf 31339772813337)) (node (lf 581655) (lf 8707529813608332689422) (lf 581655) (lf 581655)) (lf 139104933028053)) (node (node (lf 8191210140627843104910) (lf 1144021519950659638) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516151) (lf 9298113881832055013440) (lf 516151) (lf 516151)) (node (lf 1040479) (lf 828752502127525924) (lf 1040479) (lf 1040479)) (lf 139105000128748)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 1144037463741677664) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 950367282910494732) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1098976176351641650) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3522881) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 9150404799263056248856) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249731208) (lf 14161526846) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241481) (lf 1071971071664439334) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 131954281152576) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595473) (lf 738678309214519308) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144046262788341966) (lf 1071971073275052094) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13745439023113) (lf 14228414548) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 7600923348458071916596) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 104463134605326) (lf 5973286937) (lf 5973286937)) (lf 17114800375))) (node (node (node (lf 2483101701) (lf 3440913) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 136349106503696) (lf 15369347237) (lf 15369347237)) (node (lf 117111747322053) (lf 116009215361044) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 127557308776552) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3440973) (lf 10403045515) (lf 10403045515)) (node (lf 4228210703) (lf 105563719991326) (lf 4228210703) (lf 4228210703)) (node (lf 12249124496039062568972) (lf 15973638254) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15772246187) (lf 8707718980185845383210) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 136353133035596) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 8707601870102859120652) (lf 696403) (lf 696403)) (node (lf 16175177961) (lf 15570960488) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715631349897) (lf 878301993499017246) (lf 101715631349897) (lf 101715631349897)) (node (lf 417819) (lf 9372026952319524274228) (lf 417819) (lf 417819)) (node (lf 2056413) (lf 1062937482922655764) (lf 2056413) (lf 2056413)) (lf 113643491687329514818043960))) (node (node (node (lf 13221666949) (lf 3473695) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 9298086833846011674640) (lf 15637733541) (lf 15637733541)) (node (lf 6912860231) (lf 127557510103144) (lf 6912860231) (lf 6912860231)) (node (lf 15906676901) (lf 6789203550022498926628) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3490135) (lf 95117487743109) (lf 95117487743109)) (node (lf 1581201) (lf 116559775957036) (lf 1581201) (lf 1581201)) (node (lf 8117504253868195217548) (lf 828750301493657608) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 8781478939281100046386) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074131) (lf 878288798956634136) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841239) (lf 138553498501216) (lf 105015642841239) (lf 105015642841239)) (node (lf 990909030104334484) (lf 8707718963693170966540) (lf 990909030104334484) (lf 990909030104334484)) (lf 68727597867093)) (node (node (lf 10551960982613777367054) (lf 1135014320024813612) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1423205656265392172) (lf 7527172407557188288576) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 8389402717) (lf 9002839851673342902292) (lf 8389402717) (lf 8389402717)) (lf 16980599019))) (node (node (node (lf 1122313) (lf 3522863) (lf 1122313) (lf 1122313)) (node (lf 368683) (lf 139648178307096) (lf 368683) (lf 368683)) (node (lf 12101532526851584983048) (lf 14966669354) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 107763145932836) (lf 1908841) (lf 1908841))) (node (node (lf 2080497675) (lf 3342697) (lf 2080497675) (lf 2080497675)) (node (lf 3825639475) (lf 139650057355316) (lf 3825639475) (lf 3825639475)) (node (lf 113813078204559) (lf 13959757832) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 936856486981173304) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 12080021539) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 9297969747952281223198) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 828750301896310798) (lf 2023635) (lf 2023635)) (lf 136905641074869)) (node (node (lf 106113677910169) (lf 1008913531800387648) (lf 106113677910169) (lf 106113677910169)) (node (lf 1040447) (lf 9150593983432754987092) (lf 1040447) (lf 1040447)) (node (lf 2089183) (lf 1062939682751217700) (lf 2089183) (lf 2089183)) (lf 139104597410012)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 6641512492847125954576) (lf 1351843) (lf 1351843)) (node (lf 12953575585) (lf 14161117196) (lf 12953575585) (lf 12953575585)) (node (lf 1876131) (lf 1062950677867495480) (lf 1876131) (lf 1876131))) (node (node (lf 10268844169) (lf 3227973) (lf 10268844169) (lf 10268844169)) (node (lf 15906218155) (lf 8265006119719660945432) (lf 15906218155) (lf 15906218155)) (node (lf 5302214667) (lf 129756533751916) (lf 5302214667) (lf 5302214667)) (node (lf 16712016073) (lf 6789203553321033809962) (lf 16712016073) (lf 16712016073))) (node (node (lf 149534722326536) (lf 3539321) (lf 149534722326536) (lf 149534722326536)) (node (lf 134702322573477) (lf 112163608428616) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353741) (lf 855771899526365196) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662171752) (lf 129755123646526) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10330573011789929414664) (lf 16107462768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136902151184565) (lf 9150449850652492824628) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007709) (lf 1071971070053826574) (lf 1007709) (lf 1007709)) (lf 16577880247))) (node (node (node (lf 4630618117) (lf 3227925) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 9150296708473952649232) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 950367283447365652) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1704096) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3408207) (lf 13624500363) (lf 13624500363)) (node (lf 7449600039) (lf 116558836432926) (lf 7449600039) (lf 7449600039)) (node (lf 130306155323595) (lf 936825697433911304) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478797) (lf 1044949474168602666) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14027071633) (lf 10939924496) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 123159127523406) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 7010528436916257636364) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 16376266868) (lf 7852679219) (lf 7852679219))) (node (node (lf 828750302635278472) (lf 1008913529518686238) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228276267) (lf 7379562420672666271798) (lf 4228276267) (lf 4228276267)) (node (lf 2056415) (lf 6789140490831622602772) (lf 2056415) (lf 2056415)) (lf 136905708437736))) (node (node (node (lf 1006706695) (lf 3195173) (lf 1006706695) (lf 1006706695)) (node (lf 15637733513) (lf 94568200896536) (lf 15637733513) (lf 15637733513)) (node (lf 15503794375) (lf 1728672) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 8781451909986754379812) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774698310208405636) (lf 3375457) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131954281644176) (lf 138550008840236) (lf 131954281644176) (lf 131954281644176)) (node (lf 8707854109071898083468) (lf 1071944681372106760) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 936853188043587634) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516071190675) (lf 878307490654584856) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 139654083887216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 1044949472155336716) (lf 729159) (lf 729159)) (lf 112434676557187077582389300)) (node (node (lf 105014166282395) (lf 1080971125033140276) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 9371846814931498893376) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 1044949472692207636) (lf 15101305045) (lf 15101305045)) (lf 2072701))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053936882281627786) (lf 8264916047727113371672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147973) (lf 14161428530) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 127554355527716) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431691) (lf 3375473) (lf 113809185431691) (lf 113809185431691)) (node (lf 3557187605) (lf 113261912113206) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092566125297806) (lf 129751499767816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 1062963873617641528) (lf 8523735119) (lf 8523735119))) (node (node (lf 3691241495) (lf 12215148598) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023577) (lf 9371810767442782191646) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023623) (lf 8707601871202370748430) (lf 2023623) (lf 2023623)) (lf 134705544077493)) (node (node (lf 123708011454623) (lf 918844288233209928) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216672799) (lf 950360685572194312) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348696) (lf 1062940782262845478) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 100065222246416) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1004393985898496014) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1044939577892864062) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 3293511) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185293) (lf 8265096191712208519192) (lf 11611185293) (lf 11611185293)) (node (lf 15772278987) (lf 1062977069569114216) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 8707664936990316838954) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 3391869) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025301) (lf 131954818023496) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085524113) (lf 1062937482385784844) (lf 123709085524113) (lf 123709085524113)) (node (lf 202317723713640) (lf 1098992671441977412) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10330573028832560971784) (lf 16643981379) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 9298059832039456702516) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 130851414065166) (lf 679963) (lf 679963)) (lf 9372063017957968363702))) (node (node (node (lf 9463472261) (lf 3408153) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 7527046280379342618640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840311429) (lf 116009483894820) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564517) (lf 15973220462) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217707533) (lf 3539279) (lf 42334217707533) (lf 42334217707533)) (node (lf 1360147564766511118) (lf 138549069316126) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 121510062301381) (lf 936826796945555464) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 8707908131370195288106) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3422724115) (lf 878307490117713936) (lf 3422724115) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 139651802185806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 7010564465713276665868) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846348531) (lf 130857722298476) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671579283) (lf 819749701120606252) (lf 10671579283) (lf 10671579283)) (node (lf 1024065) (lf 8855301946572114755638) (lf 1024065) (lf 1024065)) (node (lf 1728667) (lf 90169885884436) (lf 1728667) (lf 1728667)) (lf 136905574121656))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (node (lf 12416491657) (lf 109961363914776) (lf 12416491657) (lf 12416491657)) (node (lf 15503777927) (lf 1071979317867429924) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 8781478931584518651940) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3490145) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617462112403) (lf 109963242962996) (lf 100617462112403) (lf 100617462112403)) (node (lf 12322848423038629232654) (lf 936842190108573704) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 130307497500845) (lf 1062963873214988338) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108257235077) (lf 1135014318682636312) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 7379472335485979164702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974931) (lf 127552744914956) (lf 974931) (lf 974931)) (lf 136905641320629)) (node (node (lf 105014032031887) (lf 1008913531129298998) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956087) (lf 8855355995265201438784) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980353237) (lf 130851816718356) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675347548))) (node (node (node (lf 9740205143287027277828) (lf 3391803) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3020251173) (lf 7527082313574408159256) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035269) (lf 1062965522885083192) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 134151425392676) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955787) (lf 3482023) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639461) (lf 136351656640566) (lf 3825639461) (lf 3825639461)) (node (lf 123709085573325) (lf 6051171644292049518604) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 127555697705016) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282175639) (lf 12885450816) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719541) (lf 7527082324569524437036) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288981) (lf 6789203537927871021070) (lf 6510288981) (lf 6510288981)) (lf 9150688575524852891828)) (node (node (lf 123708011454609) (lf 1144024269602144328) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 14161084424) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890896033) (lf 855777398426681386) (lf 123709890896033) (lf 123709890896033)) (lf 140204578824383))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1148553160883421374) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 1080980471888609364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139650863194270) (lf 950357387305697292) (lf 139650863194270) (lf 139650863194270)) (node (lf 123709957996704) (lf 1098971778305130538) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 13490004103) (lf 3440961) (lf 13490004103) (lf 13490004103)) (node (lf 59926403964941) (lf 9297969744653746339864) (lf 59926403964941) (lf 59926403964941)) (node (lf 936859236700815496) (lf 1062965523287736382) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803301) (lf 936849888703348774) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 927828394321764490) (lf 3252619) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3557072917) (lf 113262583201856) (lf 3557072917) (lf 3557072917)) (node (lf 114912858284177) (lf 6051198665889813790732) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144046262788374758) (lf 8781532989073698357310) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12282159239) (lf 13691805772) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 9150404814656219037748) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967257) (lf 936853185627668494) (lf 8120967257) (lf 8120967257)) (lf 8121147447))) (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 116557896908816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 1071979316391034894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1062957274937262148) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3490121) (lf 10403029131) (lf 10403029131)) (node (lf 4228210727) (lf 94568603549726) (lf 4228210727) (lf 4228210727)) (node (lf 59929625468941) (lf 15838576723) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943819) (lf 101166478721066) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 1098977826827436180) (lf 116561923440716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8855446076609906966672) (lf 7010501415318493364236) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194345) (lf 1062977069367787624) (lf 16175194345) (lf 16175194345))) (node (node (lf 88520954912905) (lf 17047249022) (lf 88520954912905) (lf 88520954912905)) (node (lf 516147) (lf 9150512901047276126260) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 855771900063236116) (lf 1827037) (lf 1827037)) (lf 13872496543863466164312))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 9371756716550672252944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 116011631378500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 936842191987621924) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3359063) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953428113) (lf 109962706092076) (lf 12953428113) (lf 12953428113)) (node (lf 130305886822541) (lf 81372987424776) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 134151828045866) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013756563) (lf 1144021517400522768) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 139652204838996) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 8560117989505461846028) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867123)) (node (node (lf 10551960965571011592206) (lf 1080958479508570156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389140533) (lf 9150539923744552026166) (lf 8389140533) (lf 8389140533)) (node (lf 1810525) (lf 8707664924895688933396) (lf 1810525) (lf 1810525)) (lf 1040507))) (node (node (node (lf 11208417415) (lf 3408175) (lf 11208417415) (lf 11208417415)) (node (lf 1908873) (lf 131951596797976) (lf 1908873) (lf 1908873)) (node (lf 57729259970569) (lf 122609506533418) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8707718976887310499876) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080514063) (lf 3178857) (lf 2080514063) (lf 2080514063)) (node (lf 1089970077883973778) (lf 131953475846196) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 131405666967751) (lf 936856483759947784) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368015970476) (lf 134152364916786) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087250813074) (lf 11544059948) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279136309) (lf 6715425577628246376478) (lf 66524279136309) (lf 66524279136309)) (node (lf 974871) (lf 738678309348737038) (lf 974871) (lf 974871)) (lf 139104933028021)) (node (node (lf 8191210140627843072142) (lf 900827140743299136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228309023) (lf 8265096218100487585864) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 855774099891798052) (lf 778271) (lf 778271)) (lf 139105000128732)))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 4362592313) (lf 1044951121422778380) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 11946688562) (lf 1925349) (lf 1925349))) (node (node (lf 10268778629) (lf 3547567) (lf 10268778629) (lf 10268778629)) (node (lf 7315234829) (lf 9297978751853001097240) (lf 7315234829) (lf 7315234829)) (node (lf 1663051) (lf 14966833214) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 13960003622) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1224988445433233416) (lf 3449251) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973740181) (lf 136352327729216) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 747685508469276684) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983758) (lf 13960200254) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 31337759301641) (lf 14228676692) (lf 31337759301641) (lf 31337759301641)) (node (lf 136901614297241) (lf 7822284277342989189172) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901657) (lf 936856484162600974) (lf 8120901657) (lf 8120901657)) (lf 16712130791))) (node (node (node (lf 4630585349) (lf 3457297) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 138548129792016) (lf 12148056197) (lf 12148056197)) (node (lf 125907840344261) (lf 950349691261059092) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 129756332032108) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3457357) (lf 11476787339) (lf 11476787339)) (node (lf 7449600043) (lf 109961766567966) (lf 7449600043) (lf 7449600043)) (node (lf 12249124504285601153036) (lf 15973736558) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234301610) (lf 104465013653546) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14026940557) (lf 3506559) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 138552156323916) (lf 34638441930791) (lf 34638441930791)) (node (lf 679955) (lf 90169349013516) (lf 679955) (lf 679955)) (node (lf 16175177937) (lf 1099008065410072684) (lf 16175177937) (lf 16175177937))) (node (node (lf 720660063086346376) (lf 878307491057238046) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1007667) (lf 9298276004821570879540) (lf 1007667) (lf 1007667)) (node (lf 1810587) (lf 1071944682177413140) (lf 1810587) (lf 1810587)) (lf 13872496543862660726840))) (node (node (node (lf 13221798021) (lf 3490079) (lf 13221798021) (lf 13221798021)) (node (lf 1515687) (lf 9150539902853831098384) (lf 1515687) (lf 1515687)) (node (lf 5302181895) (lf 129756533358700) (lf 5302181895) (lf 5302181895)) (node (lf 16443547845) (lf 7010564478907416199204) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 3359067) (lf 112709673787525) (lf 112709673787525)) (node (lf 1974465) (lf 123156845821996) (lf 1974465) (lf 1974465)) (node (lf 8707800064226900869260) (lf 855771899257929736) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 9002839868166017318962) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801155093) (lf 774708756306296856) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418983) (lf 139653010145376) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 104463000387596) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 68727597867061)) (node (node (lf 86441664369572064459407374) (lf 878301994975412276) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 7600959383852160712768) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 101165002326036) (lf 6241820749) (lf 6241820749)) (lf 17114816755))) (node (node (node (lf 13745036271623) (lf 3162419) (lf 13745036271623) (lf 13745036271623)) (node (lf 129204227498123) (lf 7600770210677578252312) (lf 129204227498123) (lf 129204227498123)) (node (lf 12101532535098123534344) (lf 950367285460631602) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642343) (lf 1062963872275464228) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2080497671) (lf 3244397) (lf 2080497671) (lf 2080497671)) (node (lf 31339638579237) (lf 105565330604086) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532684431) (lf 8707908112678497615880) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 8560172056890246201400) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080579607) (lf 12080930868) (lf 2080579607) (lf 2080579607)) (node (lf 35737953542169) (lf 7084369466302363254814) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 855771899660582926) (lf 1728663) (lf 1728663)) (lf 139104664461525)) (node (node (lf 123705863954585) (lf 1135012670153392192) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341855) (lf 950336496316022792) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 1098968479770247204) (lf 1826975) (lf 1826975)) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 12953526433) (lf 116009215311886) (lf 12953526433) (lf 12953526433)) (node (lf 1925351) (lf 1098979474886524984) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3260741) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119232770189) (lf 8855301930079440338968) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 129757339058284) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 7010564482205951082538) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 113263120072776) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 882793497290637324) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662171752) (lf 130854635290686) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10330573028832560988180) (lf 16107724912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 9298023803242437673012) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 13959806990) (lf 761883) (lf 761883)) (lf 17114783975))) (node (node (node (lf 2483200005) (lf 3277077) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 9297870661063897497616) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 1062965520469164052) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 1062977066146562152) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449403407) (lf 123155906297886) (lf 7449403407) (lf 7449403407)) (node (lf 114912724082829) (lf 76974940848136) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930661) (lf 1062963872678117418) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7674566190327676371080) (lf 13087408144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 131955220676686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 936842190377009164) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 129757942218856) (lf 16577896691) (lf 16577896691))) (node (node (lf 828750302635262088) (lf 1080971123556745246) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11585104751532353863706) (lf 7527136373262611120182) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1826971) (lf 7231862348601457147924) (lf 1826971) (lf 1826971)) (lf 136905708437688))) (node (node (node (lf 2617319431) (lf 3227941) (lf 2617319431) (lf 2617319431)) (node (lf 1515685) (lf 98966247473176) (lf 1515685) (lf 1515685)) (node (lf 13490512007) (lf 1826976) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 9002812838871671652388) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3408225) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 10738532360) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 8560145031993947045938) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235091) (lf 900827138058944536) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 138555109113976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 1062963870664851468) (lf 974937) (lf 974937)) (lf 112434676543674628493180980)) (node (node (lf 88521357582479) (lf 878307492667850806) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 7600977398250670227520) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 13959856148) (lf 15101305037) (lf 15101305037)) (lf 8389615725))) (node (node (node (lf 9740205138888510980100) (lf 3522871) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053936882281627786) (lf 6715425574329711493144) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 110514274869385) (lf 950367285863284792) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 9003074047650059616292) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365063) (lf 3408241) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852171315) (lf 116560447045686) (lf 7852171315) (lf 7852171315)) (node (lf 8781650092566125265038) (lf 9003083039456151584776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 1071971072872398904) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 13087719478) (lf 10268893331) (lf 10268893331)) (node (lf 11511056563710617616408) (lf 9150512888952648220702) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1630359) (lf 90169483231246) (lf 1630359) (lf 1630359)) (lf 9298276040563618513108)) (node (node (lf 106113677861009) (lf 954873085252239432) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341855) (lf 950363984107126792) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 11141382182) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884494345342271550)))) (node (node (node (node (lf 1597579) (lf 3293449) (lf 1597579) (lf 1597579)) (node (lf 10773132750418740527108) (lf 105562780467216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630403) (lf 1004396184921784334) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1062953976402378814) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3375433) (lf 1138699) (lf 1138699)) (node (lf 15906218149) (lf 9150539907251877609496) (lf 15906218149) (lf 15906218149)) (node (lf 13893197963) (lf 15570108499) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 97867943788586) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992841) (lf 3416479) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 136352864600136) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178546321) (lf 10738565132) (lf 132505178546321) (lf 132505178546321)) (node (lf 202317723697256) (lf 13960249412) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 88520954929301) (lf 16644595832) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711688377) (lf 9371846808334429126708) (lf 16711688377) (lf 16711688377)) (node (lf 1007691) (lf 134149948997646) (lf 1007691) (lf 1007691)) (lf 2039929))) (node (node (node (lf 10000343173) (lf 3424537) (lf 10000343173) (lf 10000343173)) (node (lf 12282290311) (lf 7600833256674315042832) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172896167502018) (lf 116009618112550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 16375873652) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652990688889487364) (lf 3375445) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1360147564766478350) (lf 139648580960286) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 130306155323589) (lf 9002650693891923230728) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 127554758180906) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 900827137522073616) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 123159530176596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 936846588423585804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 134156257230956) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579275) (lf 900814494413422636) (lf 10671579275) (lf 10671579275)) (node (lf 434221) (lf 9150449851752004452406) (lf 434221) (lf 434221)) (node (lf 2056395) (lf 91269397528596) (lf 2056395) (lf 2056395)) (lf 2056315))) (node (node (node (lf 13355786375) (lf 3211559) (lf 13355786375) (lf 13355786375)) (node (lf 15637880997) (lf 112160387203096) (lf 15637880997) (lf 15637880997)) (node (lf 8486430125394151096454) (lf 14161313828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 9002839860469435924516) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401540) (lf 3514795) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133602945179827) (lf 112162266251316) (lf 133602945179827) (lf 133602945179827)) (node (lf 12322920488879339945998) (lf 93467615510536) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127393965) (lf 13960101938) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136316053) (lf 1144021517937393688) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 7527046288075924013086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 129751768203276) (lf 679959) (lf 679959)) (lf 139104664576213)) (node (node (lf 105014031999119) (lf 1080971125167358006) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 9371864829330008408128) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 134150351650836) (lf 16980353229) (lf 16980353229)) (lf 139105067245805))) (node (node (node (lf 84122371432583) (lf 3244349) (lf 84122371432583) (lf 84122371432583)) (node (lf 24741897609229) (lf 7822230218754297856024) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 1098994319904112696) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 7010528451209908797478) (lf 16175145191) (lf 16175145191))) (node (node (lf 113810124955783) (lf 3506545) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639445) (lf 138550679928886) (lf 3825639445) (lf 3825639445)) (node (lf 132505178595533) (lf 6124958620587021942796) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735759) (lf 9003074058645175894072) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 13087801408) (lf 10671546515) (lf 10671546515)) (node (lf 12416639157) (lf 9297969755648862617644) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 8781451897892126474254) (lf 5973385289) (lf 5973385289)) (lf 9298262528114529304756)) (node (node (lf 864779649745617040) (lf 1080976073842098252) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200551833759) (lf 1004380791624548364) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958095056) (lf 882798996190953514) (lf 123709958095056) (lf 123709958095056)) (lf 140204310388927))))) (node (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1106053) (lf 1106053)) (node (lf 1008911880453030032) (lf 1144030866671910996) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1144019871287656606) (lf 950360685840629772) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942183) (lf 11409817642) (lf 942183) (lf 942183))) (node (node (lf 84122371432581) (lf 3473729) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020201997) (lf 7084369463003828371480) (lf 3020201997) (lf 3020201997)) (node (lf 1044945627757707400) (lf 1062972120357503038) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 8707691956389057855526) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394321764486) (lf 3375481) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7852171301) (lf 116561118134336) (lf 7852171301) (lf 7852171301)) (node (lf 132506252353743) (lf 7231790286609372577804) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080995317913796814) (lf 107764890763326) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6715326495144419672198) (lf 13825761358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184567) (lf 7379562419573154644020) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288921) (lf 8781505941087655018510) (lf 6510288921) (lf 6510288921)) (lf 8523800631))) (node (node (node (lf 872488965) (lf 3375377) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 123154966773776) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115941660810297348) (lf 14161133582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 1071964474192019524) (lf 1597603) (lf 1597603))) (node (node (lf 11476770955) (lf 3375437) (lf 11476770955) (lf 11476770955)) (node (lf 2886000655) (lf 98966650126366) (lf 2886000655) (lf 2886000655)) (node (lf 12249124504285601153092) (lf 15839420524) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 936853187506716714) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417976457) (lf 3408255) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098979476296204436) (lf 123158993305676) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8855446076609906933904) (lf 7231862344203410636812) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194321) (lf 1071984268622545000) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715631349909) (lf 878300893987373086) (lf 101715631349909) (lf 101715631349909)) (node (lf 516139) (lf 9298086853637220974644) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 882793497827508244) (lf 1810643) (lf 1810643)) (lf 13872496543863466164280))) (node (node (node (lf 13221601413) (lf 3408159) (lf 13221601413) (lf 13221601413)) (node (lf 1368229) (lf 9371765723749927010320) (lf 1368229) (lf 1368229)) (node (lf 1630279) (lf 14161674400) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8707628904894762926116) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3408215) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174817453) (lf 112161729380396) (lf 16174817453) (lf 16174817453)) (node (lf 130306960629901) (lf 738678308946083848) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 7010591508201761865778) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 131956428636256) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 8707691942095406694412) (lf 134704470204565) (lf 134704470204565)) (lf 66528306159701)) (node (node (lf 10551960982613777399830) (lf 1080971124496269356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140525) (lf 9371900852629469298742) (lf 8389140525) (lf 8389140525)) (node (lf 6510321749) (lf 9002812830075578630164) (lf 6510321749) (lf 6510321749)) (lf 17114833147))) (node (node (node (lf 13356032135) (lf 3457327) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279761125512) (lf 136349643374616) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101532535098123534404) (lf 1071979318270083114) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15503777959) (lf 104464611000356) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 3211625) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089971177395601554) (lf 136351522422836) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858267791) (lf 107761266884616) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298226494919463764140) (lf 8707718987882426777656) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 11543273516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558553) (lf 7600869293167915466782) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 747685508603494414) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641205973)) (node (node (lf 8191210140077751713934) (lf 918841539252813888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 9298276015816687157320) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 882795697656070180) (lf 1843423) (lf 1843423)) (lf 139105000063196)))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 1144052856904466556) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 1062965519932293132) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 855785095008075832) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3178821) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234469) (lf 7527136356769936703512) (lf 11611234469) (lf 11611234469)) (node (lf 5302231115) (lf 1062965523690389572) (lf 5302231115) (lf 5302231115)) (node (lf 16712081641) (lf 127554489745446) (lf 16712081641) (lf 16712081641))) (node (node (lf 149534722342924) (lf 3473785) (lf 149534722342924) (lf 149534722342924)) (node (lf 134702591025331) (lf 138551351017536) (lf 134702591025331) (lf 134702591025331)) (node (lf 132505178579145) (lf 765699906978791436) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 8781695118660283990078) (lf 1974385) (lf 1974385))) (node (node (lf 31337759285257) (lf 15033720928) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 8265006135112823734324) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 107761669537806) (lf 761939) (lf 761939)) (lf 16712130743))) (node (node (node (lf 1409392645) (lf 3522833) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 139647641436176) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342661) (lf 950357387842568212) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 130855843659886) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3490125) (lf 13624270987) (lf 13624270987)) (node (lf 7449436175) (lf 112160789856286) (lf 7449436175) (lf 7449436175)) (node (lf 12249124504285601103884) (lf 16376291444) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941613) (lf 936856486041649194) (lf 1941613) (lf 1941613))) (node (node (lf 10805715081) (lf 3539327) (lf 10805715081) (lf 10805715081)) (node (lf 31339772698647) (lf 139651667968076) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745107) (lf 91268860657676) (lf 1745107) (lf 1745107)) (node (lf 16175145169) (lf 15839395948) (lf 16175145169) (lf 16175145169))) (node (node (lf 828750302635278484) (lf 900827138461597726) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 352283) (lf 9372062981116543303732) (lf 352283) (lf 352283)) (node (lf 1827027) (lf 10738630676) (lf 1827027) (lf 1827027)) (lf 13872496542763149099064))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368201) (lf 9298275985030361579536) (lf 1368201) (lf 1368201)) (node (lf 98531217785703672605851654) (lf 130856044986478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 8560090981101837107236) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3391835) (lf 112711552868493) (lf 112711552868493)) (node (lf 1974417) (lf 131952938975276) (lf 1974417) (lf 1974417)) (node (lf 8707854109071898132620) (lf 1044923083607834632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 101167015591986) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182836929063844724740) (lf 878300893584719896) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642742935) (lf 136355548954736) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 936856484028383244) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528305913909)) (node (node (lf 88521357615255) (lf 878307492533633076) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592311) (lf 7822320312737077985344) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 104463537258516) (lf 8389369941) (lf 8389369941)) (lf 17114816747))) (node (node (node (lf 40133315338247) (lf 3359031) (lf 40133315338247) (lf 40133315338247)) (node (lf 94569476931722) (lf 7379472332187444281368) (lf 94569476931722) (lf 94569476931722)) (node (lf 12101532535098123517960) (lf 1062965522482430002) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642341) (lf 1071971071530221604) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301854223) (lf 3342701) (lf 5301854223) (lf 5301854223)) (node (lf 31339638579221) (lf 109963377180726) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297862) (lf 127552476479496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 107764488110136) (lf 8523751535) (lf 8523751535))) (node (node (lf 3691192343) (lf 12080144436) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023605) (lf 8264961087021922041886) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827015) (lf 882793497424855054) (lf 1827015) (lf 1827015)) (lf 139104664461493)) (node (node (lf 106113677910161) (lf 1135014321366990912) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228309023) (lf 1004379691844468744) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 11007164452) (lf 1843297) (lf 1843297)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 94567664025616) (lf 1400995) (lf 1400995)) (node (lf 106115624272032) (lf 122606285078542) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990887) (lf 12349341752) (lf 1990887) (lf 1990887))) (node (node (lf 13490069641) (lf 3293509) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125925) (lf 9150449835259330035736) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 130856850686062) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 936846590436851754) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992845) (lf 3219847) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716973625493) (lf 116561655005256) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 114359947853836) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792662171752) (lf 1044949475913433156) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 84628054252196339615170568) (lf 16643981347) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16711622837) (lf 9371810779537410097204) (lf 16711622837) (lf 16711622837)) (node (lf 680011) (lf 127552879132686) (lf 680011) (lf 680011)) (lf 17114783927))) (node (node (node (lf 4630683653) (lf 3293461) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 6641602564839673528336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 1098994317488193556) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 15570567272) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3457359) (lf 1155085) (lf 1155085)) (node (lf 7449600015) (lf 131951999451166) (lf 7449600015) (lf 7449600015)) (node (lf 130305886871749) (lf 5460875831733246869512) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 1071971071932874794) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1204243) (lf 878300893047848976) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 136353267253326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 8707628891700623392780) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 130857453863016) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 1135014319085289502) (lf 1269787) (lf 1269787)) (node (lf 532533) (lf 7822284278442500816950) (lf 532533) (lf 532533)) (node (lf 1728715) (lf 8560027921910960783380) (lf 1728715) (lf 1728715)) (lf 1121531563521933496))) (node (node (node (lf 4764803079) (lf 3309861) (lf 4764803079) (lf 4764803079)) (node (lf 1351817) (lf 100065759117336) (lf 1351817) (lf 1351817)) (node (lf 15503843527) (lf 950357388916310052) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 97867541135396) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 8707601867903835865096) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 8707718984583891894322) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283283) (lf 954870333587488792) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 139654620758136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729111) (lf 1071971069919608844) (lf 729111) (lf 729111)) (lf 139104933028083)) (node (node (lf 105014166282391) (lf 900827140072210486) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592311) (lf 7822338327135587500096) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 127553281785876) (lf 16980386013) (lf 16980386013)) (lf 8389566573))) (node (node (node (lf 9740205143286557491204) (lf 3211577) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128654337392778) (lf 7084360455804573614104) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107132035271) (lf 114361557999672) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 129753378816036) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 113809185431687) (lf 3441009) (lf 113809185431687) (lf 113809185431687)) (node (lf 29140480991253) (lf 123157516910646) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 130851011411976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 13960151096) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671562903) (lf 12885426211) (lf 10671562903) (lf 10671562903)) (node (lf 11511308769138242404404) (lf 9298086841542593069086) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2023575) (lf 8781397854696597929998) (lf 2023575) (lf 2023575)) (lf 9298276040563618513076)) (node (node (lf 123705863905425) (lf 1008916280780783688) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691372703) (lf 950367282642059272) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818524) (lf 801734202898137130) (lf 193520556818524) (lf 193520556818524)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 1335443) (lf 1335443)) (node (lf 10773348927599370608674) (lf 109960827043856) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663171) (lf 114358739427342) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1071961175657136190) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3408201) (lf 1006739467) (lf 1006739467)) (node (lf 15906218125) (lf 9298113859841822457880) (lf 15906218125) (lf 15906218125)) (node (lf 1679437) (lf 15570985064) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 7010591503803715354666) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 3441021) (lf 114908697059465) (lf 114908697059465)) (node (lf 828761849185206420) (lf 138551887888456) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132506252353681) (lf 6272631652368769122316) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 127556503011396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094462613) (lf 16912769148) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184537) (lf 9150503893848021368884) (lf 136902151184537) (lf 136902151184537)) (node (lf 614427) (lf 738678309751390228) (lf 614427) (lf 614427)) (lf 66528440393833))) (node (node (node (lf 11074084997) (lf 3473689) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 9150359758868735950864) (lf 15503646887) (lf 15503646887)) (node (lf 7822338331541218279556) (lf 116010826072120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 91270471270436) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270329483274) (lf 3391829) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1581229) (lf 98967589650476) (lf 1581229) (lf 1581229)) (node (lf 114912724033677) (lf 78074452492296) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 9003074050948594499626) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403094675) (lf 918841536031588368) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 131955623329876) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762089264516544363790356) (lf 8707664920497642422284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 134156391448686) (lf 16846315699) (lf 16846315699))) (node (node (lf 86871821664394) (lf 918828892922937388) (lf 86871821664394) (lf 86871821664394)) (node (lf 1024053) (lf 9371810780636921724982) (lf 1024053) (lf 1024053)) (node (lf 1663131) (lf 93468420816916) (lf 1663131) (lf 1663131)) (lf 8523849851))) (node (node (node (lf 10134610055) (lf 3260711) (lf 10134610055) (lf 10134610055)) (node (lf 15637717129) (lf 113259898847256) (lf 15637717129) (lf 15637717129)) (node (lf 1646665) (lf 1062965521677123622) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 101166076067876) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 819754100241744018) (lf 113261777895476) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12322920488879339913230) (lf 936853185225015304) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167116) (lf 127555295051826) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283269) (lf 10940039198) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 7600833264370896437278) (lf 1515577) (lf 1515577)) (node (lf 778263) (lf 130851279847436) (lf 778263) (lf 778263)) (lf 139104664576181)) (node (node (lf 8191075032088930599054) (lf 1116999922186387510) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 8855365002464456196160) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 765702107344224292) (lf 794719) (lf 794719)) (lf 139104664527069))) (node (node (node (lf 9731907719) (lf 3350935) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964965) (lf 8264952076524132401176) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 14161477688) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 936842192121839654) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 711647915559436422) (lf 3539313) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852204085) (lf 139650191573046) (lf 7852204085) (lf 7852204085)) (node (lf 114912858316945) (lf 6272532573176966791180) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485263) (lf 129754720993336) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282159251) (lf 13423108168) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 9150404810258172526636) (lf 101717107974297) (lf 101717107974297)) (node (lf 8120901717) (lf 8707691943194918322190) (lf 8120901717) (lf 8120901717)) (lf 9298276040562678857908)) (node (node (lf 1008894837821472912) (lf 1135019269370642508) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105565935550622) (lf 950340894631034892) (lf 105565935550622) (lf 105565935550622)) (node (lf 1013431976714698912) (lf 114360619106346) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1148555360443678942))))))
set_option maxRecDepth 524288 in
private def p43061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64a85dc073032542c62f18787216142e636187cb0fc142de2f683f7216e01640f250b78bda0fdc83590190376008a2f9c5830be541ee2ed854c91b72204444892511ba211446d907b038d42d6377871a9ffb14bc7fe45f18be205b446f81c7109f223442750b38baa14542ff50b187e21fc2857c5c10fc942b61838e5690e3243443850ab832a42a646b883d921a20f2853c6b91e7942963c687890c51428e4408889124a237442288db038e16542fa501fa03e248a850c5eb07f607842e08800a13f05bc1f2909ea0db177c0dc85f311a624940b683e920d941be8378844a13f161c2ef81b91ed6071a84ec4e90e0d426e3e787cd0c51153e297854ea13303e427850978a5e17642a650958a5e1532849c42b0a91424627f84950995423e0b99048a11b18fc370508b8a5e1522844c8dd11b5421e2ee900b8d361c7c805508582820b7a7b5cf6b0329420e0b69048a103175c3f250358d0a40d283fc367081d41f62f280e5039541ee2ab85f4a0f31d6c3b48628a0ef06e483ac5e507d2071a839c6f50df218a2838c363067140ee2f1903aa0df2494469506d908a071a835c5ed07ee41a60c181e0a07717d44698925108a248c81d5067837a03c40ef503f8b0214ac81f4875911a21d2832c8db11ba2222820c68d0f7122fe82088bea0c71efc54b905520c3234c82fc925124541762ee86d10fcd416e2f1878707b61fc282cc8d3152d415e0cc82fd032541562f1878707e61fc2829c6ef0fe541462f3902aa09f1144244504d923a246a825cf870a8141262f283d30372071a823c46f208b22fc44fc91d113d40e61cf9038a08714ac2bd85411f0e2a5a820c91d124d40fe2a08195207b22fc48e883aa077071c2b287f0a07307ac0bb81aea06f19643ff4f819f02246a81ac78b0bd619e431487cf0dea1ffa819c17b035d40c629787671f1218a2817c7570ec218a2426c8dd109940b63c787b4a057175c30050298aee1ed2813c06b022140963d4902391b623744885021908a407e4928880a03b05ec3cb8356a03717ac3c588008dd3179c3745019837a0782110c0390441405e2ec842b0a9540560538fba90b701d442d89151031199633386650af1404e3538704a0231e5c400500f8c3a18840a282e4a01b2444420c8dd1081402e31f86e28533046406942758d42029c14c827490fb02c42e140dd8cb2099a06cc0d90012037242ac87d10a940263508270a00f15dc0d850058f161eda7ffc2191ffd400e3268776a0031a6c1514fff82820c547df4ffd8ba615327fdc78f1ff31a4c3db4ff7815a09ca7fac219061e1ce4171489791a2225a428cfd510a13fce25c84c70b853fc622984889fdf010c0b04fed8caa19da7f5c291014e09ba34cc6990d813fa614882749fcf11540114fe5814203027f1c2190c2a1874122801305cd18ee10c80110032091430b82e6843f082c31d8307043d3f8638786de9fbf012c2a381669f17012c7c54fdd8d361b827edc5dd0fc93f6630e870490132024002480b90160012482c64b0dc121f6482887c92071aa42e1444588361314222483390662414410486d922a21b2421c199102f205c42147558b7a133a269c75502a2134c48147e38fc616ac3f54fd7883611127dec0670af123be1098fbc9027204c4774fd5922a216a7e9c41d00c613b4330845c9fa31b7c7e7c69d0d3e170a121c6290046090c31480230f323f360c2835a9f97084c3278739046e002c1714fc98d4209ca41bc41b009a1944220481188360134328844289a7204441b44cd89a616a4266482391a2208a449c821120a224a7e3c8ed1f8b241442a4fc38c6e00d41124fc18d5602cc13a4fbf8e720b927dec64f0e720b9400582369f771a9c13946e98ba617fa372c6e50c1a1ba27dcc8271f6f24944224fb58cb21a52083c6490fc104160828011020d3ece39c83130ef53ec677b8a4f881a3c32526ca41149a1d445274fab9f563ce27d7c6731e493eb65208a8300e62e626dbc307061236da7d5cf3d0e223cfa7d4c0b30b853e9e39c86410ee93e962078fa3921624344424fa1921e228e47d88a29f3f179c28d85fe9f3b179c7cdc52f0af13e662f386009f2f179c27d849509e13dd62f48f749f2b029c14880d29f271a9c3834f9185ce187413b473b8af2170c39d86290f9e1e6a7c7cf5f03ce3e360de80229f17106c2a3864d088929b60728a6c9f131a9435185c294db03a45364f8791aa3e1648e88be9f0706f405a4f81923a2352254c48f09513dfe24e84f69173084c10a8266902b205445c4f7d83f22aaa7bdc5e70a023dcc2d485fc9ef30e540ae81b08abf15942af87f09eef17a4228849509f213c27bac45109e93dce22885e70a0213c27b8c5e70a1a17542fe4f6f892a13227b6c73f05c91c2e35382768e131c2c30a87089ed7211449288389ed31e5c2024f67871a06ca7b2c5e503721f140e48f638fe23d8642688dd12593d7e0be81bb03cd3d7637f81029eb7190434a4f598d8e3d5e36b86289eab1b2436c86289ea70b5c19c4f518ae63d3e04c8486977b16341b587a897270f647a64b85812606b254bc5df0af6171c2fa4a8b95162e145de836317252a2e54b8a8b06c22a0a5c2c36d06ce2e127a6c173038d3d2e2ef85870bf13d262e48f478bbe17c62c385f08153029405485c29e8b05041714f43841608827a0c04301a9) (q (ReplayFast.packedGroup 6 0x159a406c8c70acd113e44d844e800b203400251eb8f0647a63e291278372449a11dc655041b083411d45f38bbe17ca8f3c173038f17940e351e584e2187413791e380320b92849c5d9212547860bb81e08feb178c3fa4bbd8f0a2ef25c9c5e5172544de2ed9136a06f17ac81b50b38bce42ca80cc5ed2031477e1c69032a10b0864842502b8bd640aa7fbc2171fed3fee1c58ffaa02b085c80a4fb38c9e3eca7dfc2191f7d23be18988ee9f970c4c7e551dd8cc63e4a7bfc5e91efd3db610c8f6c8e17085c3854237842608da21ec41b0879110e20d84428e8314cc3a041478a6a051a122c215048909be10b826e8bff179c2ff45fd8bce17f22a8c52f0aa1152e297854a887f106c21f444188361102278c5e909e118162f3860488bb107422e4277842e09da138c21704e109ce10b827289e717a427944ef8bd213ba27ac5e909e913de2f484f6900f17ac40347ff8bd61ffa401c5eb10050b9610c82e485cf086417342e384320b8a16fc21905bd0b8610c82e09e8b08647a24f6782f63d9a0f2c5ed03c9077e2f681de83c317b40f041e38bda078a400c5eb100120162f58804a3b71f1c80d510d87f2443213ac21704e93f0610b8fc09ebf17b47af51d982ea06b285fc7b50f7644e43c490bea06b1f3c3e686f9206a41e43dd41e78bda079a8ebc4530af1475635c8f2ea3a707142cf84daa3a311442828488a39f1ae471c51cd891e129a421c58710862a5a8e5c495099d210e42188dea3931a343d951c7a1e61ea28e2c3fd20d1470e0b7833ca26f14bc3b69136a06f1e5481b51c18eda1d7483951bf8f8e40428b1c14d22c546f636190ee8fd71b343b787eaa37717a42288578a3730fc486b50678bda419a8dbc421090946d624680b7099d46ce2f385d50a1a17fa8d8c5e70a3218128aac66b0f7122868aa88a0915f237445751af911a2482860c5e72181227e44f88a8a35b1e2c1cc91ab8f6a1ee43ad9034a353411423351a781e203d401151a5815606fa2fac5df0be9468e0f681aea34312542ea84fb0991467e48487a4a33b17940b681c6a3371d943da5199a03e103a8cbc149212946560a481aea2c3155c8b051938f961f24314519189fe13228c7c5ad0b821fa28c6c90d114146263669188a3171f1c82e46038bae180a8c4c6c30c51461e0bb81e9012a06b28c2c3d7081d460e2eb90e8a30317ac3ff87210fcd248e49285e312461fc28bfc925124645ca8bec8d322f7249449191798f8a45d28bbc78f0eca0e043da517587d6414e2f19052a2e71f14858503ba076155c2aa8f62a297452c3d951718f1e0e343dc516f87321eea301c5e703e2180a8b6c5eb0dfa1ffc401879707fd42662f684510a0a42628b5c7850f5940462f683fd202145a62f686fd01f21ffc2b990c4a2cf22c444e511f8f8a178c88f5165819a008a29fc52b0a7d15262a4909308621b8a8b1c74f207d18062f386010bfa3f2628f81fc908b3f2442251038bca440a8b0c5e5081e22044428925121a211448581c70aca1eb28afc69b21dd45762118f1ea2b7112423651599162209a8abc71d1216455648688f6a10f421c3f151538e3e1b8a8a8c2130641453e3c587b4a29b108c23350df8ec6437a407c00511a2203a2f8c5e50be1434e3b890d29f77085c7dd507b8a5e41ea8a5c71f0fc53d362f283f31e99452629581490a81436e2f290da918715d40d6488d91ba230a417c88d105d20ae41e882a9163249445851418bc61e0c8a05147a27e1c6a7e4c92511e5066e10b8fc88323066c2ab8190a28b175c8a1c5e703da18028a0c6ef0e361fd489fd05f11e544f64378880a27720f444251358a5e44d2849c52f2125405e297901691f323ec47c51398f1a19e43d95137886215222a6c52f0bb61dc42a6513187321d943f191310f6944d63b1907aa267220420750d38a5e176c869512d82ee17b40f481df036606bc078912ca2631b3436190a4a25f17743f3512d82a601f2435c88d10d544ae495886791f6219a48dc52f21a50d561aa891aa2531f14893c3ed1ec7178c7b1510f8b1a443a892d0fb0f51448e3a187e4a243057c0ab8022a23f0fac3f8511d8ce611b288dc5750ae60d5a88cc5db0fd1445e3a187e2a22b12542e151138b7e1342888c7a906120652812c585152e1d3c81250d78bbe172c3df90d6a21f065480687a886ab2474484435386a615dc1aa50c3a1861e927b1cf63038d44363cb90e58bd64392885c3f7070a105a884c37b082d441e295874b0a81441624a8528a207071c810d021081d44062748104a0d316b42d29068a1ff02540d950fd8bce180a87dcf85121101f6043807d004543e63a787a8a1ef0e140d981af007a42da43dc91d10f543d629584230a7921be492886ea09714ac2e38a970e9e412a879d05f120d43c622488c5924a23142b350ef8f221e5431450eda0ca103a82ac5a120a943ae3a187a8a1d3179c28c85fc9117223444550e7925622de47d88b6a1cb1f1c40050e380e60662870c77121bf176c3f250dd85aa05bc19c50db87de3d327a9c78506ca3d4a86cc5df0f0a1f141f390d78fe241842fa46038a3e180a86ac3e31c41434e0ae854ca1a31624867c6730f5943362f183f520a50c0e1818192a19702dc08750c98152008a863c7c90fc9431628584f4a187158423650c18baa144c2fe50bf8d0a42e431450bd8ac6) (ReplayFast.packedGroup 6 0x110c32484cea69b0184122491d889224727b7c4fd1edd4d2e3c587b8a3571e2c8d55349812606d29a3c7c7268b1e2c3ff534380d60d7c0da5341812606ca99fc57503614cf63c3924ea6771a24314526da31a232c9365339892a13da99bc3a103611dfe224877ea66b19447eb53338f0a40927d3c31f1f4e0c9a998c57703654cbe45b88d8a65b05dc0d9532b8ac6136a994cf590fd14c9e1f281b923cd4c963c482e0a647167c0e2532188a2149298fc63f263b1a6c371531b88421d0c84553198baa3e6295cc5db0da2143c80b842b25714c5e1fe81e0a62b1a3c3dd53138b7a1fa2988c8b712561fd2823c4230b9a411c29f530f81ce238a986d1250a814c2e1f6919ca613011c220530788b63e72982c53d235f46bc3ed52a7a54e24aa981c4d921ce1fba980c83d25254bfe2bb81e0a503140c94052fd8d1e0e5c3dd52fb8892039c949918d08d948660a6921925e542f6237846d0a7642f297cc4ad25ef16743ed52f586fa385a979c5cf029a1d442a052f183061e5c1fe8356a51b162c3a18551084211bc9468468a5df158c0cc52ed8b7a1342975c23f0f3219a2974c04101354b9e3cb83fd100d4b968759094a5c71a4c3448440a47706e491d52e1897a1f8a96fc7bf257f1e0c95f491d81ce247296ec09b25b7004c0b052d98ed60e5c3da52d7925205bc2b352d590021ffc1e686eb03961374969c8b710954b460a6903ea59f464c2e152cd8fce1f942e186470d3e1b8a965c4c301ad45263a19148a593161c963c14d20954b163df87eea5870dc40ca92c18aca1ea295fc6ed0fdd4af6264804708854aee2eb85fca573132426684990086034a95bd03d03214ad67ac849709914ace3c982dd0e814ac626c92af8b3a1fba956c5a10fe141567db905f1e9b41547a652ab8c524aa624d86f709dd4a9e45b84dca54b49bc78e52a38f7e4a863c187eea53f03941fa81cb1ec21fc2406c52b0912122c2238421101a3e1429e529da4e640348b5529b8032058294cc03b09954a5e30b8774a08b11bc822853c828f05fc0a35295815a3eea949c849116a2472948d273201a2ef2947c5810a5605b42f28785177a241c48488c51f0a111c8db853ca51b158c3d18198a517158c23452898d5e1c62943c7c5250b1e0c3f852838de61fd28cbc743232d45ae1b5916aa5031144278527f81d2364a93ed13923261f9293dc4a30e3149e62119264a4ef05bc1b18198a4eb1264265527382de0dac0cc52718892136a937c041087d49b63a590c38ce6430a7c8c1851f2149ae3fa892d24d321340e552679f6e234c2fa52658b8e1d2c7c3ca971f0e14f2931c09724c5418683085f4a4c71a4c8e85261a1ce136292fc8ad1181497626f90e70fe5496e29f8f8511aa17d28d4c5cd084646a429f52598de21c4e26c871324af205447e489f88ce227c253525588924472929c17d004549463c1924f8f7e1fc2926c6b90e31492e37584de9b4f108c6d351fd8d2647f42435249816a008a923c66b0f6d051e16d8146a48b19342205243a1f614f2920c49509dd48fe22484dea47b175c2ff477f8de2137a3bcc77f0c1e1de291dc7c507ca3d8a91cc48f09b548de2cf84daa46b18c47a152338b8e1d2c2fa8f870a8148c60be8146a45f198c122522d9f121c1a915c0df09b548a641b8326a44f1abc3f15225875a168a911c7c71005203e40788c8a4431bbc3fa521f8f2e200290ec4631189486e3218440a43340f40c94fcd847a3f32905d20b0f49485e35c8712a42b19cc23752039196480c90484210e861542909c809106148463a58bbca41f01343288236a41b408c16c520b8ac2119a904c6730f5d481e7db920591a60b62901d18d119619cc23385610f5948063e387fea38347043ff51ff891e13628fec5730f6d47ee845909502be11028fcc5730f7147de0258440a3eb125427851f38dde0fc43fa507582da41d28f8c5d50bf947be37684d8a3db190c21e51d3845e08b47eb516d8f1e1eda405c029029601d4405881aa2d3114424150d98ba63e62862c7430fb542de01e80410a95428e0c2906d80ba15e2821c76b211540c621b908aa0131bc438c4fe98e8605242a74fc38ba617f27c8c17f00453e3e35c8f7d894e13647b2c8b1114d24963ac9030923b17848e945498a5e152248bd16922d924560c190b6921b177c85148db8bbe236a485c5ed1f1d24062c3906c91f7171c82148f18b0a4362475c2191f21238e1f68f6491c317a486242218c7a088246ec2172011234610b8fe8919f082c7e145f983da3df20e4c5e503910b662ef85f88423084416c442588321092213c419084d10a620c8428844b082c11244db8bc2136a2a0c52b0a8114f6295853c8bef177c2fb47f18bc61fc20e6c5e5039907162f281c4839717940e547f38bc61fca3f7c5e30fdd1fde2f187f689c3178427044df8bc2137a26cc5e109b113762f084dc8447082c111421d8416087244dc8dd1135229646e88a49017245c40548cd922e2402448c9171121214e48b8852915b23ec456482d91f620b22b3c90d0acd232e486890a918f247446348a9923a22a22d1c9250b45218e492886290ff21fc475489990fe2262227c8d1089d2076468881c90f323c443c483591e220d2304c9150c11202648a88088c13238430448c991c618222d1c8cd0b45231e46785a28acf23242b3489b9196))) (q (ReplayFast.packedGroup 6 0x4f9e1b1903ea7cb16a42fe53158eca0e4c98a53e186c606529efc0a704e54f4e54b93bda0aa234a9dbc4fd09e54b360208fd6a51f107c2e1484390862b0c1668acea4ef193c3ba526b87d2362a91dd3d30be948668118a96a24f237c4178110a0fb0fd483e4a718dfa13ba48ed06f152d210e561884303f607cc50b8aa514a62b2c0b6858114e2175c48e8ad124322b14039867324762b048868ad50f06449c3a187a5120e3edc98551278fca1ef4893523ba4e645d441c5219923a2b442eb81f3154a07ec50b85e71ee217f42808ac901ce48648868ad50f06238a90cc16d15821e1490c8ad507e61bb49355219958e123c0b6870f0f8e4b542b592cd036e071442588b721631bc426e491d8bae16040f98aa502da25a44b281fb142e17f48228ad521622b041c3878f22ee1ee455f866b029a1a4c5628073208e064c563883909f63edc458891d159142c60b68787247541163e3878b23b61ffc208914f14e71ee43f387610eae19649e24a719586210c5298acb0a5607cc55281fb142e2b4c2e78a7115824114568874b24322b548588ac50ce629ca90cc16d0f7e1e0c94f50b18bca1e5c1fc8f7110022b1c3e181b90b561ae42fe87db0a0224649b48ac8a08b2b4c2e783870f1e1ed43dc87430cd629cc3498ac494e716040b68073208a108c56385d50bfa13ec97d8ac894e32b4c2e78a530b022a9450b8ac314e22b443a593b7177a01ac0398909158a4a3c28693bd158d29c656985cf14a61604552816d142e29c4562807324322afc1c98a7315aa1efc3c3929e94e71e2c8a787b90e8619ac99390451092108c8c68ac708da175422485fd09f62b22538cad3154a285c3878f710dca2b1c35c8f2f0a022b2407381051b31210e5668ac32162210c5398a711596171c2fa88d320be443485ed17915a929ce5388a5314e62b2c5628ac115a2171c33985f5204645aa539cacb158a2b0454b816f11a6235c539918d107a01cc1ce819324ee052455f87650f760c9c335825f217a33e2858d0b115994ede3a59290a5e7039408851b98f0e46e28bacfb7264d42c64218a7114a62b2c5698ac5152e235c46590b10e9648cc936818f241142c65698acb14e2294c54b88d51f0a4bcc55f88d320be25a44b28ac3276e2b4485893df15aa1efc8ba53df8f1e453c1fc93dea163294c54b88d51f0a4bcc55f88d320be25a44b28ac3158229cc08481ff27c22b543df90b0a7c715dc0f353e18f16453c1fd93df8f7220043b48681213529ce5608fb7264e29ca94ec0730ce64a729eec38727b72004402914f0f721f3c3e686590c8218a29ecc3ef20f94f5e84d87fea7ab2a5c9e9c3e50372234c7db91e6a42306e47a6c3e90391210e4218acc96ff24a47a64843958648444218b7f14e2294c5658ad50b8e2a5c46988d520be3e149e993d50a82053455f911f0f0645dc56853d58e86447c3c087830f6a2b429e9ca9711a6417c56a917315814f460dc83ed0f8a40ea9e7c045046d4f363c187a8a7971e0c88f51d38d061a2c314484396fe29c45668a53221a210c5658ac10b8e2a5c46a88d71f0a232c2a08bbd029a2b4455f8765229d210e2ef87c7221a1d0c8a78acb15a22b042958a970e9e05bc1b5878511a6235c55f8843118a232c41e806b088e45ac0ca87e50cd605242ee848723a60c9a5bfca7116fe2b32964c6470ef52dfe5658a5307060d7c1ce838f157e2a5c46b883d029a4b240ca816f16fd4f1e32393c58d3618a2908cacb15a6294c9088acc885b1a2c2168482a7833d8498553bda09a4f02908d211277a04242e78ac314e210543878a9711a6235446b905f209a232c9e293c715a24f2456a85eb07f21e5c40288010b721f3c0ff818306b646ec3328706a7931efc3c187db0f4a1c443f753c78f1e4f0a9e2c4150e861d2c8168ad0a647039c99184dca4232b345618415152e234c46b905f11962b049088ad122e62b543c593c38d261ee29e0c6b90f861f6a9dfc0e703894ef65298ac314e62b3454b93bb91a63edc83ac1b920e94ee61fc909b10014c2e0dc930a97031ae45634a73942e07bc5524a7194e629c42c38b8094e716042bd8a72a76f294c5658ad3159a2b4454b839311aa2afc7c292f2a76b226442c53b38e021bfc31453b1a12a422c3f0815b275f1924220539b8ffe200437583cd2736137a9d6c023275706f407d81dea75319cc2c487830bc6123c22486ed09b222d445b937f125616643f753a788ba15e29d2c17324754e8e48c87daa743039c938525f8a7a497c25750fb8a7a43ec3d2539f8f86168a958c8b512524ac29bfc8cb231a159c3d6846d02d60d7c9bf539d872a06ca9cdc8bb109e07229ccc05902054e5e44d8910a6574cac0e25395838a212c37888b709bd4e4e07281c8a723193421e538f893213429c6c911271742242fa53898e6e1dda9c3c6d10d9a11029c2c0a301a54e0e1b287a8a70315cc244537f80d606ca9bec17b03654dee3e387e8a6f3114427753779eb24dd68c987e0a6e702040bc81aca6e3176484b854b0e861084905536f9196463490552f78d724bdc253536da11217da9b5c08102f24cda8dec6cd23794da624785a2a6cf15dc0d65365808e10fa9b1c577035d4d862df84cea6bf011c9aec64d08854d6e07381c8a6b311248ff53578d1e4d561d087b8a6a7171c2bd842324b54d4607b8022a69f) (q (ReplayFast.packedGroup 6 0x123c93087f6912b19cc79b47c1a4621f0240bc7c7237a47023e0d1a7030348c40f281e303023e32044d0ef100901fe044807f00451eae0229440889f205c3d5838f089e2b8a296c0a30205113e40b838f089e12461ce8ae6889f2a0c90c8a7d102e0e3c1c1874b215a2b5a09cc0291152172c2ef86b900ae129c213888f112a182441a87c102a214b409c88c680af165c2478491118a232402b844ea433205ca3c4a839bc2205c1c78ae894ff21fc42c4a7d871e0e746f088170f560e6c1c1835f150629fc53e8a75150a512c3c2874b24321ea26f0c81707360e3c6f08a54a8af1f14a214de1902e1eac1c78de115c550ee2de84c8a7ab02b438551e78aea121a6f0c817073a0e3c6f08ae6923b24748f34de1871e378440b8ae09bc3205c1c7838315ae37843a18817071e4f54a1d40f788b203dc278543ba8ae2baa9eac5c728760fec9ea8aa6a87725c44b687c70b0e439440186eb0fc61abc8de8ae50bea508646c92c791f21c626f0cde1215b48645de4de1902e2f1e1c7838315ad205e856881707361eaca258bc7258e205c5e390ad07360e0c1af933314ad368e30e877a978f0e6c8568383178e2bd4530816f079a51b47a98ab310e20fec49491731689367e6d182f31b3d368e6d183051bc12f1e1c190ad07362bd4530816f178e2d14888d17310ea50825e3d43b07060e3c1cd839d0f56205c8568af514c205bc5e3944b06be4b242e29110978f1e048728bc6a8770e6c3d590ad2896205c1c1835f16861d342e585f511ae232c3d494238f0a2bd2888c5f511ae232c41e9110a15b0e748568b40a83f1e1c86b50ad902e0e741cd9423215948c60dd817d03c142b61ce839b14ce0e0c57d85c70af60d7c0b7943a902f1eac1ce8817169140fe9da842496df06ec918491385c21cfc39c87e4902f1eac1cd8a630f560e741cd838f0706205c59e814d28960d7c4898b6f032a20e44378af728422d325b7c16f15ed244e3a7903f029a0d7c48983cd07f62dbc0b7941f1ea540fe1df8b4a922705341af8af702de40fc2e292c8902f1eac1cd8383167a0d7c57b814d02da1d3ca258195102e244c3c290ac9eaf1a6c7ab54938bba524636e87e69b870f8c6e1548d8376170aa3fc4e90a4951d624784dca8e71b4c3f3546f87de3daaa36d47328de4c9a3d5c4150f5551ae37687f4a8d3175c964d0e50f8e1e443f292c90fcd508e5a0814d14cd494e0c092528f570e0c1c7839b073a1eac533835f16822b9c57d94230ea241445aa542382de2d04573814d291947be247844923dd506e28485fe8f5751a4a3f839b07060d7c5308a570afe1d3c3c287ab2362508c52d8a5d0b9a51d23d5d47f28d20e6c530874f0afe0e0c52b835f0f5605cc528941b25fe29aa3d5c39b28d20e0c52b878528fe29843a7857f073a0e3c1af87ab14d61ea4483886f28411eae5328a610e9e15fc97f8a510f5619cc52d90510c0a1de428d85011422297c07381051b391eae97f8a510f0a1eac483886f28d551a6a3f946d28d21d34a47d051168551a61c7839d1f32175ca34546da8da51fc0a68daea91b3e642e2903ea9171e143c18afea5ff4bfc7cc5397a72e1eb2a44c51b09114bfe2d685ab07f64bfca43c3fb1001521637587fea22f1b4c88b50f18bc243c2a41c74b2249508e2ea9422a8ff51e41ce838f20a21de4a3f54818a361812a3fcae90e9638f2a3ec6731c6d51ee36987e2a8f30e3c5705477884638a2a3ac423224b449429e547382e651aa9f3c14d27cd51c630e86e2a8df2134439525f8b9a108c92f4d9f85e2367aa36c39b071e0592a35c3e51ea551a63bc8e3c9ed705cc7b591e6a8cf09ac75654658f9e201aa31c2d71d2920867e288209d2b0f8c1358e94a8c3185c3bd545f809251763278236a8b71bbc78a54598ce64502a2bc5c711e1512e2c2944aa8ab05b47b5919ca8a71f243f3545180963f5aa27c5930be9513683087f4a89715fc2c68a9aa89317342a0544788ee15e2a15c65d0cb615e29f8ca9d0b0e2faa856c7a9177a15fc54d48558c824fc21e5c85507953b9677282f521593b967728e7a9c1750ac70554458dde1c62a21d40d0be950ae17a942aa883192c1508236881317b42f58408a87f05bc7a9543da1563d22a16c16f0329382ea168e0aa877065485485f4a8731d3c2e6930ca86f108c29f54358e9e290a6c4c0e51b11471e3df91c70fe12f1e3c18785178d50ce9c687a8a8631634465883d0f5a15940ca542f8e7a3d129f3c5cf27cd50b61788deca8570c1c6f054298a0e17faa13c5950b263d8a772c2f11dc921d643a892ea84b45cc494883d0329443e0b7910ea847144c2ff542187ce3d4aa0fc8731082065254fc74f0e9a2a7a879cbbd21e645caa0ec4651c51506e3c291c722e5506622885030911505e04c941587124df2a09d2cd090550463b787e29edf1b447b7540f82e64f62935c0e524d5503649188d2a81719e43dd41698bba1b44264416582d2002c0b254098e961ea2a03c8d320be447aa02c68d09054f9e0b7875127cd40d63c58801206a2012a01c009013550063c180e511c54ffe1c3902ca7fb1d0c91351298f0e44a2822c5d72089448e3e39122a7f745f454b53f9808a034a9fbc66b21694fd60568022a7e71d943dd53f18c7e1f8a9f7c66b0e394fb61fd91daa7d7118446249058d4224129f4d2d309bd) (ReplayFast.packedGroup 6 0x15c1904ea9801200640b14e9f94260afc3e390e11d3e1f9c2ee910d21ca200c4ef87e30bae0b543b782cb1fd21e442058e63042a091c128838f059a0c7c53c841728a2005c4218f512766149ca5d4e9f857e1f1c3f385dd21ca200c50987e30ede0b2c06c8fe9074a350a73ec5852865398e1d48e7c93bf0e944ef8e9f29521f1c401869b057e284c87287950ad6476c2f58723269a398ca5f86e30bba0e3c16584170e0e12542e18f110d2a3ddc0e88ea89cc721543258e62a9531f1c40182bf269a52bc42a94a8a95f43943e388030d3652fc15f8a130f2a15ac8ed85eb08161c8c37185dd0fca1dc4a578695071e0b2c20b8707108612547bb81eb0b863aa605580fe9d3f3a7c87287c710060afc3f38a130fc61dbc7f485dd1a860b2c06c4e639d5209ec7314fe9842e1a9ca5b82729d3f0afc3e38a1305d2200c886934d1d3d277e15f8a130f8e200c88689df0fce17749a682cb01b2350c1748e9f95820cac1d480571d3d350e6a18eab0502352a6a1c283051a34ca4efc9df05aa1f1c40182bf0d361c8c50990e50f2a1e442b585eb08161c1c1c78417298a1b8c7f485dd092a1f942e18771108607ac0df801b003a4eca4efc2cb21ca1e543e388030e461a6c38382d5057e52f450987910ad617ac1c78417298a1b8c7f485dd092a170ca5a94c313be4ecc0f5801d037d277e2f590e50f2a1f1c40187230d361c1c15f82d514260e3ca6286e3092a15ac2ee85c312d6105c9a694bd0f22476c88681ff298606f49d980d313be350c19589dca98b08bc3b78320a987084c73349df8c22007420f800f08361b8c06985dd099613e46a1832b13be19cc4eb4d439d3e0a046a152c7a58e212aa60c1bf0b8552fe00a801721dd52f610d87c710061a6c335823914260b54872838f063e0c8420b82670ede1dc40d2803d1fd2058a683c035007200c46834e7d874a39f2a5dc3a51e1952e61d48eaca96f00748774a139426443415f8abf05ae2b02a57c3a529530ea475452c9905e237a8d2c1eb03c1284e87287950ae615ac3e3880323b617ac13c94af25921f9ca53869b1fd252a439186e30e0e13fc24a85c309e2284c8d254a9a1ca1f1c4018279295e1f9ca5494ad04f20e941d494b7050e4d3469954b784f24d3472154b589f617f2a59c1f920a1343e687827b1a1552be2ee82790f8e200c9a682cb295a52baa58c3e315ad52be1de83a50752286456e80bb1a65457e87287c71006476c96487e7294e457aa56d0e50ad61f1c8ed85eb01b2177474192c8a9570f9455c54a98d36192c4b58236a94f176c3b68107211551be68e8e39050a381a1d9c3b31c0d4ef61768deea71b4e343d6534d8d4e09c2728c08d0102008a69fd34d1ca209fc13e8d3e9ca339441428d20a69b3a6c720828b1a6142b674a89de9d8f00640b34d7b9af63b1a741c0a914fa034a6bdc2a505563a0c4188d7a9fe71a6c7f980d3037e284c0f24fe9803e00848774a1381f21c1a4b7c04302cd25ae006800f21dd20c6331934c902f16142fa4057871e0e6c02b8a548e8b43ac2fa44918f8e176c40b433d89ba0cee2c885f480db200c40287952135017e348941880af3fa4210841b082a284c85685870922113c29b839d071e0e0c1af82cb154e25b44b7896b14322b9c56b90a90f0a05bc7a58adb11a6235446b8b7d086621bc465883d219e2b745de916b24e606542d685c50bb601c40368ae90e8a015c19d833d02760f340a8923103c60784418805f101202740114fe9942642b42c3844f073a0e3c1c1835f15ce2b5c0b78f4b11ae232c41e8bbd1fd2065291dc5c90be9239607e80fb00451ace02386098146035209cc7432125015e45485df0c5a195409c80570cea129c47286b30c1142a62c3807305b242a4939520d8cd6479a8cbc049009a152a891c6190c3e1c1a5e3c6590d2a29ee306870694f309143ca8663100d124650990ad0922172c53d4491871e2ba453c838f142642b42488bc715d6443e0b987850b0a0fcc87594270be943ae8bf88d295034ef42fa4a7994f2284c85685c914f72f1c2488585247529e62278bc70922284c856839b071e0d7c8878a7b23162a043c28585264e2e844248a79119643ac849510f978e124450990ad0b0a113c887884911ae17d42ca90daa21f176c46591231779205e3f388170fc941de4698fb720ed433e465883d232d2e862c2920d219d2df684990170e8605248874b7b96fa1aec35c8b7a96fb2e8435e8b7c8b2f165c26c51758b9617d2248c38f0921284e1ce838f15ce528c0f9838f154e113c509839b071e0e0c52a85d30292425456b8743177a2b5c8ba8906a7b3212c45b88490bca529a509d4a307360e3c1c18ad703e62a9c0dc81fb06be4f64509858d28dd4f660b993d9109220f4a528a54a94f039c22485670b2e136aa52c58d0329528e86c844ea53b163494e51978b1a465c5de549f8ba2527aa50c59d09b1465e8cb8194a93f1efc35c85d3091e4b7c49388a9209a129c98d87daa21f1e14887549d8c8e1ddaa4dc5d325cb422c9729094a9333d543f3549785c21cfc39e8800a92b4254845814125cb012c0b04f6b8f0a163499381b910923dac465814925c951e68c99388a883199412252618a4e405c2925219893a008a8e0c5bf03cd469e39e82e0a15b0e3c5714a8387e2232253ec043008e152a464c6f30892)))) (q (q (ReplayFast.packedGroup 6 0xa3464354eb8bd617b462a94e9882610125bbc0e501d22ddaa73c40f203e1fd2a72c90d081d532e20585eb0bda1014a6554e3842e09cc30f8022a9c3003406d54dfa9ae088aa6ec0a704dd536e0908104a9b306e48ce54d7903a215aa6ac6150dc5534657a83e71689305e0738c1696e70f945b94c43988652de2f585ed296d319e15f94d0983b0b140ff42ab8556307415b8c6685570ab41558c24a9a70e4c8cd53a58f0e4e92a68c2c129923152912c3ab2449533e2e593d0a6830e549a054cd86fa0d5a3a9c7330ea5532e1e88c8c817b208405e54c98bce17b410154c78b8e4f42a62c8d31f6e530e07781c8a97f10141ab54bd88be1104a5dc60d04ed52de1e894af87d20fac5b954ad80aa083292fc1090209300e92f8c02a95317a42f5870898d7042406a4c2998d60abc614549786fe06caa34c70f1da550863658628a4bf17a42f586a724bd4b3e2fb82d90b22154c26d49c987021dac4e4525f8cc61c32924c87f10c1457e38787089eaf00c410e433787d206e47ab4335866e159419a515380563d0a7fbc6a105263fda84ec69b0cc61c8484e50ad80623d0a7f9c899103d3fa60fb90b29eaf039c90381c89ea31bcc3f94ed583f206ba304c73905c5045601d81150c113b4e34d86de9da336bc6f783011c2d3a666ea8e7106023bda74bc5db0ec6422a74ac6fb08ae13ba749c0fb1f0539fe2ee92ce9393057484b89c90a9d39362be925e9c8f18fc32387b29c8304fc05580229bc3160c8ba4d418b060b6269fc5890ce64dba69ec6ed1a421fbc2aa85610bea34ee99784d89a4324ac49688b7211213642a985f493bf1bb48f787872621021e043815b035927762c194428d131a243db49c98f1e05ec3db81b108ff0104321847f088126ee350864b052e1b8a4a6c295008a036a352c9950ce62602104c2cd21ca1e444a682090d4a1f1c3f385db0bba003c30f8021003a277c886840b057e113c06d841704e60b9c69e82090d4a008488690e50f221f1c4a687e7057e187c00e827305ce1e5440187070bba003c06d82cb0bae16b420d841f002e277c2b98577234a03fc27885291ea2096469f8968929b25342ee89ba929b25344ddc2090d4a187c30882cd057e1b8a4a6c2090d4a187c00e86dd04e61b743e3905d0bd60824352841f21ca15ac2e187e50d5e003c010801d0c22277c40186eb0aee476c886840b137608dc7e590e106320c7420b894d04ae06c442190ad1392271474a89dc93933a544ed49bb8dba1f1c82e85eb04121a9420f90e50ad6170c0078021003a1e542bb880313763fcc06981ef037d26ee10486a521ca00844ef8791221a26ec1738d20938b1614a1082d8937b23e446c49bb841225a4352494da0a207cc0df420993be1f1c10c8213042e082415f89bb129a34844de49bf8bb617747eb494d801a006c06b894d098a1f9a104c209058a26ee4de82d1042e08643108213003e003400d861313be43943ca856b0aee1f1c40185eb1a4225343f386e302563fca4a6c00d0036177406d4209929a085c10c86210426082430989df21ca1e543e3880323b60afc6bd8d21137639347688d3b007218f41108857112e27144df84a322a635024e2c49f20ba10944e1c45f0d2926f610c89df1db226ee88683e31375253610b821913be0b3415f894d1daa0e9c74c494d842e084c006801b0432277c4a680d71a4225924a6c217042608644ef90e50ae61f1c8ed910d0bba1f943a18d7b1a4227244dd89c50ce626f47b884871ea2270c035894d0b0a4a426bdc00d0036034a69bc6490c9a1f8a352c2bf0d4a34dc3e390e5294e1e448868e411cfe391c3e394a713be200c8ed910d1bc22afc5688ac106ca35ec7494e7f8d4a43943c8910d05c21f1c87294a70f224434723c76f0fc6192c7694e418f8e39fa69bc6a50c1a43943ca87910ae61f1c40182791c8e3d5c8de86470fca16a474b8d3701b13486690827b050e34c2690ce410502348274bce470c963a5c7aecedb1c920a1c69c4edb850209ec6964d29850209ec6944d359a6a0a1c7224ed39bc25314753c3271d3f05041734e978f8e09e473fd34d1005398e68e82871bdd391e13c860d13be1f1c401910d0fce1f8c2d4876f0c9e391c9a694971a7d391e87287950ae61f1c40194ad05a234de50987069a5734ac14082871c8d34ae69b827b1a550f2e1e582249a833b5c1d38e9a9a7b210c6a08a79851a0a0474d46a5a1ca1e448ed87c7100643bc34d87e70bb61f8c3bd85dd0bae16b483993b314f2277c2b98577221a102c15f82cb1bc2149406c84170d4a3f2c18e82570362210c69e828d1db51a9620b80d90d4e1a6c352840b1cc639fc69f831f1d2e05644214e7f81b21494353869b05ce00647ae8e7f1a863a7c1468287074e391a74fcd551d130a0c69a4e7f9d123a8473f8ea7065a2b02744c3a71d120a9c6c24e97881634fc18f884303d6054c08292489cc7102c00982e71a7e210c0f58081020a01a253cc9df0f8e200c8868a790dea1bfc34d86a70fce3f8c2eb85dd0596149476983a71d2d29e687290ef0f8e4394a538803221a20c43c88a791bc20b2c12780070026398c17394c49cc7105c872857723b6457ca3481670b5a06c40f381fe9427046409684f093bf1f1c4018e9f0d36277c15f90e5221a284ca5f8fe914f2398a509ce9f14260ba416a876f0c96) (q (ReplayFast.packedGroup 6 0x63c66855df86a60d6c0bf82e4ab8f575cae355dd82da4efa9d1c79710094e7e3e1939f2745576ea919250abb30a7c37255ab8e7256aaaebc60f0c3a1b7a9cfc5e5273d2f962bf858917c9575624786f31a421fd2ae9c64b046d574605380d6ab9f03cc9a8559b8f060fd4acd55cd9f9a008aae5c50b09e557267db940eab8f191c3ba4b7f90922dfaae2c36b0f0a232c4388bbd06721d0c16a8322ab87116427b55c18f8e1f9aadfc7832b2556f62f484511f3550e61b894389d7716142e4874f1f0d3a8e7518ebaab770fb494355b987f2105aadbceb905063cbaadac6bf017612b2ad9c16f28794b0e2c285f511ae232c41e92c2a643121c990848aab63037c27b54518c925142ad7c45126814e0e3c29382ab5b108c78e4f8788463e1aad5c64f0eed56a627984f708a214a2ad3c6472b4b3b4ca3286de9b4718346d155a384260c7aad0c78506ca4092acfc66b091156760a4953eab37300c3f8559987da515aacbc5a10391565685b81acab2705b48f4537f8ce64dfaac8c3df23324942ac7c6f12b12495c38c558d8f061bbca73c3df29cd562e378958924ae4932ac4c6f128e9561e003800901fd5616280904eab0703941ee9021039552164428887119623e43d487190f0252128b0c1b907a64584abd5581891e039c0e2957fa5a6136a8abd1570f5944f6207913d067155e67db905f2af155f60a4874305aa0c92abdc1b907a6440a8b1c5cd22c555e61f092850b424672892c3d5233254ea76bc58d06e61eb2457c0bb0d7a12bc38e88af11f93afe8928ebf06ca19cc5dd4ebf8b121734211874f21f50d561aa87da97c72f8c3a6874b17192f8e5ca874f17c53a6e74d8eab07523b5a74dc3a7074a3a6a751cea30f463afaabbc41d0a6215e2abac6bd0e3155ce2e485f2818b03140658022a3b305548ec52438afe490aab8c17900d155be10c821506b155b622a806896e30f4c5b8556b89121214ab4c6431fad559e04c81acaacb3ae41d48edca1f315fc87c55638a561734463556193162634011555f92ea25cc011407ba8ea495c38d407982ba553a000c079000201eaa4bc17b292d1e9e3d385550f5d55763399046aab7417ca9d55598f061bb4aabc7f52aab439ca3a5243a4861eba9cfc1b9273d554e0bd8093071206caaa8c57f0e9614f43d7920d884248328d7c57f235d553e1ca934893570c9c18f873905cd26a64d489ab004544962c485cd08461d3c892554d872a06d2aa5c1e30b5a3e62aa4c6ed2605551e35c8673091e112438955458a0217faa41c5d10846520aa1cc58d029a50e2aa1c5e320be2314aa0c599250954fe2e6943696e30f3c1ea8b70a523163494852798b0649e2825c5852095411e2be9046a35315f48d452098b064822a76c6a129d947ce3c391f2a7e3512c9f852658af649928b5c58d22d549ce2c692729dfb17ac77e52338c9a48caa9ec7bf20b552d62ea94b4a34b05dc8d24e93893a3a4a4a6c0a712994c5e056826e8443060c98b420b841608827f5c2171fd5496e2bd85c724b54bfe0f992fea8bf0c74a2f553b8f8a0f549424ed5870a05ec76a5045a08a4142a9cc6ed29421fca90cc4f509e6116490c55378be654d646c88f90e3954ce0fc90d8aa631e543c8909b20e6200aa97c44909b154b60bd80991ef13df62478f7c9f1f123c2e88f8eaa570c9c18f87390ee954a60398110aa4f07a40bb81b320ce01f2a92c48f24e13bf6298841d1ceb1e2c2bc4d3d8f8a34f2506c7650fc527fe73a82ff060e39624e5c9c1139627fc35e8a0c9ceb3bf417d8e74938f1e1c4ee49c193821ae435f89c6938327f435d89c0aa47249c82687daaa43174c845550f883e187c20e86190a12543aa8fc41b083a146c04b8484aa3b0e7c9a554f98a2253e2a8dc41b0c4618442a5908b02ba1ddaa8cc7d10b8546be3a591aeaa2f0e7c8a755158f7e172ca89c5850f06510aa88c0991a69543e38284eeaa1b1c1427b550b8b821f9aa84c5c91cf934d620d841d090d34a66948d34aa0f0fb4a82c7f12a0715940e345178a2e05a210dc21b051234aa7a7c41b083a1a447a755018bd614c420e94ff8f2e53ca9adc3ed26b553f627e81698836107c0b454fb8b221372a7cc41b083a025424254f78a1629c620f841d14e1501620d841d280953d6298841d0f1e53ce0bd8578a9e305344c64dc1829a3702a77c18306b553b614986e2a9931d941cc914e9cb7532417582f11cb5532672982fb1d95280615f823693f728044fd8423140d234605388d0a96f0dcca5253db844e0c828add15b1143228438e534181e61274278469d9da61b7c34e87fea35f173c8d78540a2d3140c8b4533b8ba6152a919c54708854056340933a9ed71964351862899531e2c9ed4c8d8d761c62630c0ef01ca28f262dc585246530961f2836b1ed5306e0b981c49833179c2f681fe9813213c49792829807164c2d085f097fb234c82f8f5096c7213c49787f2888b011c3248444948f0f9452342ab8bd217ac5b18c8d296e300c166870905552d8e63388dd195230246468b6318ce0a341448bfc98133024601c5e90bda0b2c0824bfd980630645fe8247202a306c1598c2498070adc1588c5b202a300a62dcc5b048e3182646d4eb19192d8e63385eb0bda0fa41f58b629813302462a4c878ae24d02604cc6729962b0ca7594c9025652dc1388c090d42) (ReplayFast.packedGroup 6 0x11a254ad0d9151f2a3cb6d4a91a1f6241c21088c5088e1212547ca8d16064964b748be3151e2a342e58585160e49e404a85f518b6235446b81491f0a232c0d681b506be5542547c79d151a2a3c54a96b115212f8eb748a8d2dde2f8c58185cb0b0a1794583927915da1d2c28e809502e61e14348880c97c75bbcb748a8d16062a343ce96f10ef22f8c71e56f1951a05ec1bf90ff24f15bbe92c8a8d14b15bb68ec8022add71924323908aadd349645468a5900f301e4b73c3bf15b1010e0218162a4b349645468b0eadcb22ec42781c4a72b11240779394adb319243705259adb242cc5468b03151a4964583874b2db20b3c58594812dc9496654696d9059e2c2c374851b0a12496458156e5ad022c0292cc6b91602496458256e38b1a0dac3c29396adb35b64b6d56e18b5659c2b6fc5730d22587ab6ec84720e95b6e5468b08a3eb13fc8fa43b387663832b6cca8d161e16349dd9174a4f32c1c93c8b00adaf0f942f856d58c2a1b82b69c92911961e92883d251117e441ab68c6210dc15b3e37882ba8be3172c2f8471591f21c52b66c5cb12015a26b44853ea81315fca0456c18e965a0297bc5d125ed5a1e9d28afca5eb2a5c5a1502196862c7c2118b2c9727513c9424a8da5ea0eecb468a8d17260e541e9840b03820ffc7074a8da5ea0f4c1dd968720422a329a7d34f09954bd61e981b907765a3497a949700d6024cb608a2ca5eb4bd41b996cb877629a297ad2f52d195b2604681590369440e1ec817322055b1e28a86e8ad8b46cc5964b9386d22bf2546c3d3037246745c98a8cad8713fc9a056c181ca0724b5fcfb902215af61f08e210816070420252c18e864b02b5dc49509fe133ab5cc149286153962c2836907b205cca7256b78842490ab5ac3951c2d4d6e0dc935aad671bc492b42258c7a0892b58c6b90e9638e4ae38e3cad5f29f406a5639894e58e43ed404f886642dc53e9197009d5ab6b2086fd0a0e16a42d584ef2d5715cc3ff55798b0a0f843c1816d2af2300c469969b1ec55aa62c29174ad4f0524883c5cf220d5a967f48a68ad4710ac24556a18baa13ec2ff569f886e5482b4ed635120e24447db908917265a6e2ca85f4a7131de42de85ab271210dc32384c89a7716742248d3aad33172c73e56978e9e1e9a92bc71b24ae137a960c55725815a562728578ad270eec57450038a96400c84a568586d25a1292cc48f089219cc92c569187ba0722b47c6730b12232c3d7856121a15a361dd83b715d15a2e28f8604ad1310842454a7586d20dbc1b98a74ad0f0da41b98a8cad0b0f642075683884659f275fcbbb17222f443c28ebea35f05248d756818b9a108c339920aacff0e54aff567d8afe173429e405f8132017ab3dc79923ad55fe073848f2afd59e629987930af1574614a95d0acef42dc0d856758c9210f2905c589241559ae0bd966aace71f1cb38c3ff100159be22885052ad559b60bd80992cd70e240d8566987124d22b33ced91b9e0bdc73356658ede1d7c314512ba2560aeab31c5890b9a108c29e87a308cd45863399160acc3108c777565f8a0e3f0ab2ed0370d29596e3c185e503720fb43e288e3250a037c4938f73091a231a87dc57f21f559660dc83d320420722b2bc5010bf955feabf81caa41714f44608f85114624249054fa59f4a1ea2b2ac36902e6560a2aec0e7091e17442f281b907a61f0c0e49581108e15744634e238846388ab29c74b2bb54e8624793a0a90b521420756518ce645aab27c4510a021212b26c3732c9705b4ac14fe7883a3f9a97cc8a9209a4be2b24c37106d62e0aa1bc5cd0ce650dc8d48f850ac22424868564781ca209c087562186fa3f32a09d1932c414c6e2808451282656123d7c8cb231a1ebc98d8466ac8b221420756438cd6099a256c0bb0d7a12b2711ce2323da38aab20c5070bf956062f29580ac7f41cc3ff563d8f2e1ffaac0c48f01ce56040e285592c77231c4235639884258de3a19520a01b16340398673033240343d34835847e0d62002c005106a053ab1ac78506d21ea2b19c63f0d2958c62479562ac5f0524a5b562d864e191ca95562b87ea4942b14c7850b1a2204442886f119620f419c8bbd05f206527bac5051ee9589e339871aac4b03bcac4562381de07349699588ac431f9c3f2875d1ea9587e04b8488ac3b123c45885a30ab247fab0dc3051cb958662db84f6ac2f091422b866309ed57a630595e8ac2b1864311879b2aed5466311861f083e5462b09c6130c361a52a86c6110c321a5277cd42b0d293bb630c841d0c3e107ca864d459df235142518eecac2315fc986560f82f60d6ab06c2930dc9582e1ad83530f260b9299ac04d2669582639087feac0f01cc66a56059a6e10f2415c82b0221580e32394ecac030124ae955ff844e0c9a753cea7064157f60a082e4abf71e643c98f54abf3184c31086e2abef517c41b9520abeb05b494f55f39ffa491499d5471a0be47ca059c0b304ed12be3079470895712ac2c884aeabe30bcc76755ef8ce63caa90dc47b243557b60a0830d05c5441e2bf9106a35f1f0c8d755eb89c6170a44bc6490d3e1b7a111c0390c7a109c44b885704160f2411155e98c2a1b7aaf3c7d71e69579622a8085090d578607384daa93b575ca4e4a4787da291aaedc7bf2bb5487e1fc921e9c27578470955e38c1a18743ba55e19b56))) (q (q (ReplayFast.packedGroup 6 0x41c81590fd1f3e1ba45e98bd117962ecc28483f32d3a2f325c7ce230272458458893a916092e2e22b8578970f176c8698b8f171240ac87e8f9f0dd22e5c5c88b870a124ea45c54b8d82724ec45c6931127762ed4ad08bd6a7774c449d885ef020e04e4aa14b8d82722c0c09c8e230bde4eec08393b1171a550e75d8b06971b2e245c69353029259a29d8c1391606483409c85c9276216145888a8115d94ec62c285c90bde041c2fa93111c4604e403c920d11ae1f1c46585db08be161457693830e864ec2988c1390bde4eec56c520daaa6388a083c139020e2c225e7c6ed262247fa083c10702722c0c09c8bcf162147462e495d4979f1e0c2e485852b312e0e09c8b00820f04e458481391c46041c04a8b00820f041c09c8b02820f4eec71181392aa6041c5e793bb02722e0c5dbc1492b3a2c1a5c1c5850b9217d446b88cb1c4604e49a4956706be2e0c3c28ad921f22c1a5c1c8d7119623547c28b83176e1d3cb3e920d0f4d2f3e5c38bb3179e1e141b2874f2a11041e09c8e2327760b3caa980790f8e041c2e48585277604e45858aed15b21e141b285f511a6235c45888cb0f5a19ac8e89542ad6b1e1457641078bb62e1c5d9878506ca54243a1908b212a012c0838440ab3b412c56c53bb82722c249dd8e2300f2434c09c954f02922c0c9a98b06a86f05d40a981aca777388c03c81390bca4eec295857f059e2c2c5818b091602173404a923b292e234c46a88d715da22c47c288cb02e61e144628447286e5672acfc6ed160950de04a857f286d567609c80791c460254a4b8aed0f0a2c0c86987ad06be5b24b379542a86f19ac243954f0842052429f53bba1a62c1a95ac00d003e058248bc7c7122d41de05480da9c47388c8598139161229642c6816d20ee0b627a4c5dd0a22025c849842b0eba122c34192b523a5388e09c8a590b1a05b403c85e516063d245888783277650dc2eb8f9f160219ccace8b050a121ba47118b06ab3b47bc376848f089222d498185990acd50dea1b8a58ab371d0c83d53bb82723d245888b0314b24584a1b4f4982722c0c52c858d00f21f1c7a485d722c23e7c58090d90bfe19cc58385090b9a108cb408b050e86123c22487e10d5e227a7a4c1391606296458493bb1e91550eb128b04aa6354c440054838c923f5aa1bcb091e92234c82f959aa6e7381c1418e38a2c304e403c90fd16153afe9b9854b0872008a544d0372c663d6c3f0487386d20dcc54441398272162403c82cf22c23afca1b887329060dbcace85d71fd2554c2ff959f0a125bc40b9878521a2241cb5a8b2f16461124aa156b58f0a4344483905f23e622c4b128b3aab3b2d343c183e121a2241c82f9220a90701e409c82cf22c23afc43994372b3a175c7f495530bfe567c28496b529060da4b78caff15e24ea457956b595d62b5c56e89df15bd56768b08ebf15c6520c1b4955315ed520eb5a916090e750dc2c485e5168e2d4c2eb8fe90f060f8459495530bfe2be4284817306d22cd4224954310e6241c45e83392c6a520c17a8ae4a907434caa7959d167d50de8158b47290619cc815898f132216242f290d3072a553cb648153167a0524295955315ee05cc3c28369272e50dc2238449164e2ccc27f849526824d469a884f09d7f458475f83692aa60ee41608ac09d7f04e42c48ebf05b148ce0259232addf08f403456e9876e2b92b6dc889211235028b0c2cf02720b048b0554186d20dcc52b5161a2c20dcc1dc8a52a2c344648b08a6491372bd42118af090e71e0c4398871113624a4aa0555baab6234ab5bc54b248a42529c5d38b11115ac62ee80cf0dba5aea994d2b326514d0e1538e0682734d0c09c955300f2175c2ff85091f3e43f48158fe916422c6c5898b152b3e5a760779558ab3f0f641f08afe972716145c9557b8f0215e2912c36906de2b5a027c15b009d2e4e440888920be42245c95103a44a0ce209cd3432af604e4acf81b915ee0da4881559f812a525ca414139aaf64d0c03c959f2d620edc2c296b70b8e17245708ad715ba04e4b4e56b78bea234c7db932715ad5ac686996b106be0da487f816b20923edc4698a9715e95ac60dc910307a606e457a85c711b6103aacfd417268555ee672957b26860da4aa98aeeaaf75ad49a15551937a1c6a87ec5d721f952263b88ffca9070edc5715343a35e0ee41608a52a4f32bac0a68b44a4134ecc40351b79a6e3f5a8d7c373223305b4abd4fa18ee2446275fc8df11162f7a672c3b715b52f7e1ee840e97772a5c4698fb721052a562338fa121a101e65468079161d2a4637687091c75118e0358149036901e623196ef1fd201e42bf874b0b9e2a34b6d82cf16162a4458085f318b6235c0a488cb24da4d0c9044a918afe1d2c2e785e50a220254a0b8aed02e61e14b4c880d06be19ac87f90fb0aea46da03cd6ef29122a3403c4a8f87ea0722231ca8d16062a545478a8d0bca1744b7792792d625544295874b0afe2a44b74968108462eec75f853d02e61e1445e948321f623141af844908c6024cb648bdf087e14246724a918e96174428d809515222eec35c91af1186567c92cc8c3036a12141af96b69523025428d857f0a5617940b98785101a49643358a90add32a3458056b1aaa65bbaaa8ca9529132a345835279ad162a3a92cc0950f521e941af866b21fe15d4a444be38892) (ReplayFast.packedGroup 6 0x5ce63cb8806a55f137c26e8561255d5cde3c58f990c0a16ac39387feaa7f03e4a9f81f10b5216b4278857503bd5c0e3fa90e709c1539e37994e6ae032f5c46997012e055cd60e581c90ac615942cf85a109c2439c3fb573391a65a6ab98c17703da0792b97c0270c56128cb96c46508495caead191f29b67372c1838db2aa4f0e7c3dc512d873244b40dd9526ae531e2c9ab572783ea554a93bd27706455c960f5817b070a06cc0478914ae47545ca8e8801100a1ce43208f6aad2306e4b4856fb87c25beab8fc17b0f1e5c7ab90c75111f55c7e1c6956eadf7417c7db96faad37072c0e485572d352f5e4588fb717ad0cf6425833d116e154c26f57038bee0b642c89702ae3b172c2fb55e1a46e234caf0571b802a006c07f458f81ca163a818c76720615c6690394d8adbf113c1d1553f83e2506a901c57b24052f9628e96de912f16145f244b7896e225a355c57d2a7d02ce35580b29fc70d2431d8fe304ed4dc62c49370a19f0dac8674e838a5e3a0a936c57d24d92df61b58b7c95071e1c541536f8b124dba9dcc79727715b66b6c84ca8cff19fc3d9433b8b060ceab8bc5610fed0cee073833aae2b125c35657138ec6424ab88c693090d5c3e189970d8e721df2b85c8d320fb0fd483e57098ec64ffab83c1051b29541e0dc905f1f6e1f14a83550387ea1bbca81570586be103aae8c10f016e2f42acbc1732ba1509e2fb942705b141f67db959720f9578607396f905b216542c8855303924b4caf057038aae5b92acbc0e52b2d5c062ca85f6adcb039cb7284dc9797039cb7c85f7079a234c4038fb711621bac5e55055a0aa5b0a19dc44906755bfe0a488faadfb1a143db54278aae1554a1356fb8392072c2d0855eadf317dc91b88d2adef114c2414b8581de2e12b7ac14d11f55bce0398ceaa15742ac16c56f18d1e1ee2491c9231101540e469944f9f6e417c3f987f50b42540a486c3e111022224486905f2112513c2af507da0be3edc1fa855f20f95b263c687b8ad87234c2fb56b9a0de17da181c30303315a7629a853305c554e63fa85612a714ede07793b6a4d33d4449680ef24d15a3e99784daacfb115c27856699f121c12ae1c4952b8559261fa86ef18061fcc49695d5a11221347a3859523393d8e2c3816d07e61e1c5408c030b2a3d8aae8c7871ec556be346848aab474db449655a1802e007420e80ff09e1567634287baa46f22c47db80e7039607242b19236ab3305b40e555678b0e45d2543c0e5057529deb248a7706ca2a1aaa7cfb70859550e2ba835aa2c30e548b054f98cbe1e6aa5fc0e5021d4ec628295ae8d0f1a1c9d8521588464852a4bc0452ba150ce8f381b0a777042c67153b787ba072a933c5c924ce10b29d8c67b0c514ea624c80b4a72f4ca43af86290ede4ca2947c531251d4dfe36a84cea6a344544965277a4ee0c7a9a4c6610e0d4cce0bd8389297d4cae368850f09914c8e299877aa6230864ad1530d89fe4ac624a84f2a5131b743f452598e9e4e0a906c4cd099e151c98952038b8e14f28b1c5350a660b9a8b0c0990361445684482d8a1fb12549db50c98bd24452861c4390a953e7e77f82831d49292e0778a4a9e9b405c7ff9092990f161433982d911ae5ae49014bdd8fae3cba5edc57300d12f6644888e697af039c5e54bd580e6430a5e9c23f2bbd2f4624a84f9172e133c5e6c6eb25112f2e991856309bd2ede072952897671d2c3d2442d837210b25cbc49509f24de25c7c74f2d050cee4258fb7116e234c19d84da8b1f0fa42c74b8783920aec433884a970b1ffc40086eb079a0cf40e485950b3e17d499784dc91c31e5c1fc8804901b123c3d7c0e72655163e13582ba867b212c7db88b711a60cf2216c0e51e99041e22b88e081e70dc48b140799c46024c08381391c463fa4584880d027201e45db8079241a2034711813926920d7c5838aed26662b6203cd20d059e20342168079020e177471181390bca47645c2815b12fa25e42c784ff092a03dc01180c701e5163e2c485e515da2c2c56c8b0502e61e14339836508921ebc9cb88d70b1e17ca079c0f302692e168ec85dd2692230c5c290970a960d7c0b58743083625e45c396c31d7d2e1e2c48aed16162c143c28673089250cc2c79396901b04e471181071fd22c2440680791c46041c869842d0b1204e42f2897d15da2c1c4bc81730f0a14ac2e385f311a623142238449160a0e54aa796c909fe12549a0815326a12036711809310192e0e3399536901b525c711442d971e10b40838b830a22388c04a8b871fd204e44064b8f9c46505c5c1442d9c462e0c04a943700f2041c28894f9027225e4aa78159072a321c87f856d0aea05e4244842d00461a0c24c80c71cfe02ac09a480d8bca2b645768b0716121d3c1b281730f0a15fc2e3930d101a05243359258971b0e54b644b879c46041c09c8079170653e44bc8f48820f388c09c80790bca2e345c381070b122e3c5ec8bd70bae40ac87e85ff0a562f745ed85090f062f5422486ed26fe4ac25c7cb97020e01e481585d7171e17fa083c13900f2041c2eb8f9f16012e462b6817921912e1e5c68e23027201e42ed8b87241a2e445d98bd9176a40ac87e86e906ca2f745ed850907e65a3c5ea88b512521124a9c4bb3972201e45cb902b0dd22e3e2848b8e972f2e3409c8b089723483403c81390bb6)) (q (ReplayFast.packedGroup 6 0x1e2c8a787c714e64d1ac1bc32f0662159a92ec6f324b960d63e287f2ab6b123cada52ada55a2a5ac19c6f3254e1fd42c98d20b0630e840d9582f8b0a1e0c2ce859128855c0e3798449091e5c0a435c86b117560b61b48b939726103ac15c3692db75b6c20751c78afe1d2c3c191c6b0531f249594e238402388aa03d407102d609e3e390e0b04b1f1c7ed5823917a22c49ac582183f63e62c0fc5d30ed65484bfb91fab03b07ec86c581b8ed660661c9914eb02f1dac84b58158076026cc09c01101a960462ea84fb0995603e3c58ff8a51b07cc828418da51a05240c881930f460632c06c5db0b854dd62eb85fd0ec63a5c89a815b2fd61ed43dd878d2436190c25e9374b01707dc8285809873206c2882d10509ed601e0fb8604afcb1eec3da866b2fc9023604681b0b00b039454758038ed6246abe7c7632f9d60062d681e6afff181c2fb57fd8b4e15e29c9c3dd272547461ef91d0aff701cc089545586da0534a2a57f9a0fa591ab22c83d2c8917c60dc85f0afef190c3d957f58c1619643be87b2a5070fac94146b3897e1acabf9c4e90e115cb610c821506a53a2e317972c9b233adc1538e8a997732ec6c857f199ee3cdc2328f229d5f1e0c3fa4cbb997611946c64cdb9d5e119466d57ef9d1a0ad46ca57ed8bb210ac26457eba1b2069c7fe57e9872a5f9e04c81b2af4f05d40a997a693e33bf44f857e5a6c64cc40a4806b208d52263b885db29123f0ca9087e30fca057c32484bd0f96110487486e2afc71d9497e53ef941a1eec35793eeafc3005400d8102afbf14cc17256118b9a5842beec26503695f6e0bb81dead6703a4b5956d58f0a05cc1f2858901ce06e49ec81cc815f02bc0815209a1364822449c893018153fe2f594fea0db05e483654358c165b52526ca4d286a28929a4c5791f124d22becc17b02ee0ffa5c8c175172150d63a59434abd7076caf557d78f1e4d5abeac1f72aa55f4eba3934d0ffd5f46095811903bd5f3e2ed97a0af9b0264ba257cb837a077ab69c7832da656eaaf3d5e71e71586e3eb8efe9b6736cc184961a9c970c1c725541185ea31227b6c3f90f2e40747b688008d9b1b34a0857c98dee4de2a8bd5270c82545abe3c78b02ee17b40f68f990b4e16ac2d68579268a3f4c0ef57c58b6e46eaa6dc1ed0c092f660ec94da884f00a431684650a76109c5ec8676af87068c2bc4851805652b44288f42af835f0473686351cd15f0631e86371e314a9e37980e9254e1fba3f5c7c70bae5d243f387eb0ebe46f4b1f57bf9162417c8ff85610fdd5ef61c3878f06ad5eee0bd83569e8b1e247a257918726175c50687652f225e82badd75b03c9094e0bd878f070e4ffc0fc8ed52a4e094c7b357b9a37a1c8c90050538f7e414aa38d47111a55ede3698a0caf6b1e0c91057b38e865d22bd8c36923095ebe27d92b0af5b0dccac657ab89b21c62bd4cf6723be0e340bd878b229e45c4129cfff04a60d62bd3c399035d4ab6ba788d2921b1614830953a91b7220448688db20be155495657a58dde513abd1c583222b1c7488a88fcaf431f943dd87b50cb6464abcfc179010606cabcec16f06d60652bcdd01f22e55e66a13950711a55e5e13582d71d394f8e9f188068d9f1b3c3145795a16e5adabc9c5d3216e57cabc8c7692f1f18fc3dd578d81920344011578b8f162012bc4c47b08795e1e13c86e29cab09e413748cf8512233a6e3c4f70a4536c65468a2a9a5734ac182830705e2371a695cd2b05e60c2472a4d2b9b620bd46dc4d1f9a560a341418d1eaf0b00d401c8dd084230cac10857838d660454242578183065ce4bbfc5c103cd50b61b3942caefb07c4a40577b81de05cc0e557798a3617f2bbbc1f71f31438e2c590e2aeeb3f9c011808309095dce8738f50aee30fec104576f8376077aa9fc1f91f314ade95b86aaa4eb1424a9f404f812a176421590170a22013c24281551fce031c93a43b387663882767c27f0d310bb6176830105ee3b3a176cdcd05da3722bb6d3210a515daebb58dbb05e6395abb5c30505e23722bb4c453090d5d9e24d84f6aecb004c00c8102aec720c4331810522461c2438390110c1a426abb0c13f037d5d7e2e385c916495a661df8ae093a30efc4e8538d92ea0f944b052c98b0a4e327f9c74d2d3121b605d97430c0f4b2408742119faa21b4a56860704210006317846500023fcc212575d83d605dc1fd81e112da25c4bae50238b0a19cc2f990230f4942860f581770f164282baec0571c815d6e1cf8e41836606bc02c803d1c815d6629a852f02cd442e0f5910a93bb1f141f589dcab2b056caca57578e720b8260dc1b918355d5605682769d9b155c2b1846c831b162c2b1818d08d939760fc88429893312472a82fb1d99312617582f11cb9311e6238c490b85556eaad9750aea7159449157518b0a0b62ba7c8b120be4ababa6c58d06e61ea2884c3f722115d2e1fc93dd8f2e4f72acec78d0f1218a4817959c9b6b1bf49a34d2789de13cc22c80fe9a0f152c3be4d059a0e36d468280371a4d36d601780331b694e9e33293a6ae931f1c8404a75881629d454557478d5209c2ba2c17703d606caae8cf7701be5742ba1c5c90bed136647988fd116242242fb82d90b22154c26c537b8bb64deaba0c13f02c15cfe29785330ef948861ef9220ae631004b98573d81325612b9dc40b00f1) (ReplayFast.packedGroup 6 0x17f486083df0a0e626c5188a39147628f46309702b1370f7c3c18aa5158a2b1c56480e52e0562666fb8a52b12f175cbbb8a52afab625cbea8a52b12f294c3c194b31586285c5679891244261dc49681ed109a61ee2168aa4b0e72b4c6fb987314a62b44a59989305a561ce5699845b08a41428f5d5bf154937de5698df720a247acc22c1332575552e5689893159d47aeaa5818930f641426fbcad3031237dca44884320a137de5698ac3031237dc4218da12e1205b48f58ad09bef43640c48df730e5552e0c4954b158607cc1fb90d9221237dc0b283eb1b9d552eaa58acf20a207c450b87c523060f7c56292bb0a0e2b240749844b1271e3c347988d87161ee2aa5d88d2a96624c561554b83e60fdcaa558938e1e41442059892b12b1394384589187be5162c46c6ef0e1e1fb4c469891312707c4169589185a649d4092988f8e1238bac46c5d703e617fcbf98e3ab117002411b588983e6436243ac87520e148760b7878522d64874939507182de0b5c8385887b1062a5ac42c15d0a9d620eaa788d2b1030e149be5059a89e4162c3fc15d302d61f63b58ffcaa73417c45886ed2a7161ee20581fcb0f30264c18573587c21bb495780e72e6961de5628f9930ee1c3c8d985d70dca2b4c8e78ac6b0ef46c456758758f06539ac39c1651b5d61c62838604b0df1bb435c8f3ab0db07c4b4558598f7e2a0a9ecd3d90ace166c9df577b8a3e4aeaba0c59b0acd38061b68e00ac77414489a93a383fa102c42152cda1d2146434690410ba61eec2b992cca177162c85d530187fa4e8a7dcc0e7089205b498090e29c13382493781b4839b05b40728fb90399306e0dc963b18355cce2ea953eae5f1424c0355b1a32e517297dc58b00e64bea415c5d72c822b248c18ac5142e294c1b995b1237e2b040b7882aab63102c0fe902aa59b120c244864d25994e9e7de93a6a91b008400781612be5515629a948c9edf17747b745418b9e1502a0dcfff06b14e6e073833b246e5cca33cc78d0cf21ee298fc0e905794c2624d95b0a5bb096419044af8f923f6c25752b7807a4b727dccfb92a5142fe2ed8763217d4a3e29b8df6a4fb588c2b1939a9d1700b474552498126080a8acc0170042061cabb4fd380e61124074811122b2137a2a0c57d0a813f261f7977a9c6b14442674e259fa6079a3f0c5d70fc21ecc38f85d70fc24c7c3d94e09809610fa702c4bd275d380e0fb968a9c03053495b4df98a5e3a5c3b1913508661f8cba08fcf0a9137de4668abe9be73a5c3b185db1a6e49f20cfc19f0af137c600e8021037e4a3a6efc50326f136860f98aa49a3707eca0d4197a07a065a68ac58128a9334686c8fc91f85332628c8fc2905701cc87180e910552e662d59344919b0534565481f889e104486c47538d361c8c37146339a4e0412213d3630f7100961358024841f21fc33b4025841e377c01282551bf100963198dfd1732117c1078ddf0d5e09e412b8247199237c40168055084e0094a2f831305d22332213c20f1bbe096470082471be219543198dfd04ae33245cc835f0d5e38148fe82ff084e1f5c3d187e3175918ce1078ddf0c66095c6644633903e37e41078ddf009a09e4328823705d22e6422f86331c0a517c1898da11bee00a40c7813b048e37c402a8752903f083c12a8dde8c67083c6ef8633048e37c2319c633041e377c5cc845f00aa33446d08029031e01dc40f887f04b238043d18fec842304ec1084cd18c66083c6ef8279009a194411b8b9908be0c446fb832b04b238043d18655249208ea5ccc20f1bbe1abc5cc8dfd106e37fc25f946e9733083c6ef82591c02091c6f8865519a2332402a82551bf209e4016846517320ba42138e0528be0c4c466cda11bee063c09d875380ee084440c442785d2119431587a30fae109c33b8da111ce0c4446687531bed2e66357820f1bbe334412a82591c0233242328df9004a381417f87a30f762e62686c0550475334610782571bbd32c604d88098022034a20cc12d05a50a6622f84bf261109fe0518298841f09fc703402584f2517c327945d279e0094026803f1962334412c824704aa34347018dab1c4a616471a8e131be6083c05084190caa015403b88191faa2024a56813b06523f2c7044d0d850a36846fe8e011bf237c4232972f031e015444cc899103e01da658cd031a3634546588259048e095431a8d191a1a3444232865500aa063c40dc0771036207c448887f084a1af433a4deb9bbe0a0c6f5586b851209ec7014cd199a20a14664586980824ebac33c5730f65619614082871bbd618e30e877ca493492433b586194ba02ec508585f8502381ac2eca2b01762caac2dc2550f75616671a84651c49615e1408e008e6709e406c44d388be026a01bc53b006e0be609d873305f2134ac2ac0933061614e03983730ce6103c442918d107a3b3676690e2ac5305bcb145851971a008a9d6c177171a0e54bf481b3035e148c04081532759613e0f690d8b09b05747fe50cf82de433aa2ac3d303725152a27c3e1289d4abe427892f109622dc07386ed255d4336c028f612199612e28093e526f1157e49388470f8a157c82458498f1e0e2c9e153b5a76a082ac23c2510f756116224925cb0870184081584186e64492c11d8230d5560fe11085c125cd60f69298578b0770e143cb835ab07341f441392f294e7))))) (q (q (q (ReplayFast.packedGroup 6 0x26840b985e70372175c6f891290f8e26924dac5150bf9247648e89909297247443a8989136a252c4a489910bda53d4c558177001e008400e801703da41444d289951342557c860989f1f3254f44c289810b5a24ac247844903be22dc91549b78f8a1f0c50749b587aa0f3cbea878b315658ec4a8494b90ea2524387891d1312187c30c98ab0e06252c4c849b183d244ca4a5c1ed20a262ac4a583bb141d252e0f685ed29ea62ac20586ed0802387a48ec98913b2252c1dd841b123a26dc74b89b1152e234c82f940d136a281c4dc94c9076e269a503c3d5140d5036205940d13721f141ea87f10f024d5aa06c531083a1e2ca7f9672923b252c1dd8b85123a3bf40b590491f6e234ca064b8587a65e6248ec1b907a617bc20d8a0f1d2e532c48e494b93b221d44c4894b170a172c2fb81b907a653125c2c87513b2252c1e989890836256c74b979912ae25742bd878b0f8e2e124ecc87513b262ac4a449d9877617b443a89d9141e256ca7a89e122e624b4844940d8bee2ff62e398a693b321d44c4841b1d2e27644ae89570f8a0f545fe8a9693b317b40bb95770f0253d420d8e97315a278c4ec87c507aa503454b58ad88363a5c0078021003a005cab08a9711a6417c8b989a4b15705dc77e483f801e008400e80172abe558449a8985130205bc1b3858121c601cc211883f11462f8ac4fc519280921d6c4f8875131162a628e9404a83b507471b527f8a4e49fa503c7c50dda1fca48eca0b140e24744f1589d81ce100c6c5487590ea0edc0078021003a005c4d289712b264e943c0955f07020eec1db89712336268243ac00f0042007400b83bb12c226844d283d52c8a557c1b3887516b60ee44b8989d13295f5650589e303065f52c53c41b001e008400e80172ac23a5c4d058a583722472c51c3fd23b562868448a971321627e1dd89a1268e448c1db83b912e26276bdb8968b1370eec4d058998836003c010933b2a42625e3b58160afab1e3cbea58858f1e55da0b4c51302d161ce2eb9822b0d743ac54b58578ed66212a65d4cb29e9546e2e9951ab0534bfcc11c7c71be1501e3c19406afab179cabb570f87ee060cbde4debb0d637aab81c3fb082d59163c7963b8bda060cabb56098b7216cc2bc55f78c0e17d2a85c5ad2a1542e62ed90b92116106c31455138bb6422a97dc16d25f53e3e22484231f1d528677f82eb1dc14fbe327970ea7c3057480b537582de4f828b3c3930eca4fba68cd8571a312ece2be86731765065e2be81970d55136e2248423091e2f8c8b384daa55b0e44947c15d035d47ae3e295129be737cc20d8e96a30345d42aa924ea2771d0c73e513382ee6152772c5dd21911f8656a87e11c0b0b2c56147e18fc204e45698acd1c0a060c8bc892d21123d2c5298ee5215f0edc55f4ee5a1a60dfc56590ff0b8e17cc5624e05958245cc49690891c0a3d2c5294e05881605dc4b2896908021bbc0f287c101be03e40438ac9255a2b2a6fcc3672309318637697be94df0f9c43a4a3f8b5a42ba43ac78710ea45ca51ec3b7158528de0ef85bf21311f861678ace82732b4c3f08139146307c4828482b925622dc9ac413995a61f8409c882b251a2b0a415c82b142d277e0b79132905745144ef8ad114a60da40b78a31159e460c4158ac515aa0f6c89d4a318e1e102c16949dfa0a207cc4ef918305a5277e82881ed14a605bc82881f31586285c5629133079a0f6c8ed8ad4827304e456047e182722b4c5188aa50fc22b04a5981fb18c228f451b946d147e38144ef4a3da966175c0fd8a3d18c229bc6fc4e05a966102c42190c1230607ec630963b0ec64214afb8ee49bf3294c5678abf06c6460c2838ac51f722b22537d4b303f6318438789df157e51b456849df83f652cc63085d7147a102c42185e72c763a5c3b1804b1bf238143f147e1954a28c409c8ad315861f8408481fd1582277c2eb85fd07b225a44b28a6f15a24dd4565918115921404a5a8ac5158e57242e684230afa25944b48881117a103c355853d06be0d840a48743157e0c9c3f1864b2f4146061ec9735246e2b5444094c9081e0d8455f4a6f87b229bcb428ac51102140491b8ac893bf175c2fe8ac307b2042456785071592039c0828d8b0e5a570420347e194621f8452981f7142d1f86569813914622a94561818903fa460456094a1159614ac1ec85d72ef22b148f58ad1257614542848ac71592277c56a87c7268e1e2c37587e130461d9494751eb8bae5de4562870f02da17943ce91eb0ce62b54b718a8908922b242848f2aa94306240fe81331f854606567818915a6175c300513b881e44ec871513380e6162c1b38fa3ac8a06625adc3db2a7244ca537c78506d243447d1968494634144569413995a628c456a94a10272175c3e38797230217f209ccacf221a1f1c8088aa5158629bc09c82d294df44342eb87c7202229bc339879d08be2a245ad81fd02663caa544c7c7151129be561987716b607f4bbc8a6e96b707dc1694a6f96b646bc53754a1a7462b5456887c72c7a1e5c88685d720a24aecba487e70ec2582434d931d09f6145438381fd206e45c29d1d1bf15a9380622486ed29424a826fbc0730ce643444878911114621047664c61a9124e8a51ec5ff1f864e8a51dc0731c0128e63af982894632b4c2eb8df730e61e0cbea9183312e6264a5991451586) (q (ReplayFast.packedGroup 6 0xd9c871433792fa04044c48337130226dc4ce90c1130a20fc4ab89a4907f43042f3989b0bae1f1c19d8df1202225244d9883e9373106c7e18f1d084626324dbc9b93136179c4db49b98a3e26744d2953b125a21341dd89a10c062584c03930b129126de3019872936b07c485949b3883654843b8948c92af1f141ea8956866f0cdc4c049ad87a6530a19bc2cf13220cdc4c485832476234c458952501d224d228bc0e71b290cde4c4810112fa264428b85830892003c010801d002e040c49a899d07a20cdc07482d92ab660ac4b088d3134a557c458924b10e9145e1dd89850a2e26824d4c50f0daa5fb24d3c1f12d8d255e3c188c892a74ceca2f952092a306e49ca487587fa5e022d2d04d233d0cee2f585d70f8e45146f843038de2364a0cac4cb09921b740694187840e079208fc3fd2022060cbbf4101931221d408085a506760c0c08f895313de172c7a388df105e03a4088841b083a01ac039971113c9047e08f85a5032a061c084861f0c46008400e827712a20b9c16685272ac925464a888e0830f06543c585eb020255dc4ab8021002e238440283fb030d255e0ca878b12ae448a4adc39d2785255e1ce9040867706540808875067525461669122867725f43c585eb221a4fb48ac419592a2065419d83930606040420d89a712b63a5c5068765262a255c35787bb12b22a5c3359534934f25440ca833b0606161c16c88d911f20e4c4d08a0d0eca4c5435787bb0cd61c744ca495d857e25a24aac6dd1419254618189a50b964f444b083030b9626940078021003a005c49c96452abd24ee2bd8f86901b1dac8494303823e26420cac875023e26940ca894b13a2008431182e527a224e41df89cf134e5c3c4e64195823e26444d289a1020225244c485a5023e252c20d8e97126225c47a388d320be53c4b7a81950aca4a0a0cac7431e8e235c41e8587083642ec1818195130201ac1af91fc8e1b06e4aee45a586760b2c49a433b90ea25f2080c80d126a169419d81eb21420e7c010862302020ca4173880d1312187c00e8619002e09dc12281030e1a03a449d8d690552359a49dcd7d1b020cac6bb433b823e252c080833b12a2040419d893b023e20344a58989126a4c9c427892f22e65be45054951936624e44dc433b823e20342d28101131254744a8868d12c24c9c4c88935067626024a8c619101a1e2c08f894b1312187c3838805079a25844c896f91269086e10d8d1e929f312472582ff189124ee1f283e71371169643a8989023e0404406893b0b4a26b40bb89f113d6252c49cd5a322e516964f583e52bc10406406811f10ea262400e80170b4a24ec4ea94f52c8a26b40808203182d1696406811f0c3e14c420e801d0c32005c2d2893929fe53d43c7964526ae040413b870d12a2149c4a7495181321a4c69a494f992e30841578c6492730f341cf8989001e187c010801d0c32005c4ed8939059a2be4af089a9214207ac0bb87032fce040c378927e8b4b203408f8989001e008400e80170b4a276c49c894f2e523d3c4a889e313ae26a41f6939a929f262408f880d0b4a276c49c839f001e187c010801d0c32005c57c894f135242840f5817713c61c0cbf386ed0a4e38ba2d2c39f0836003c20f861f0c46008400e861102f653d43c783570b4a0b94a698c6701a64d5c37084d10a4a272c64a4951803a005c0f58177020607924a7d5e12e020fb4375978b13c5252e4c889458b962ff2406c875059625f20b4c1b912c1047e43a897d02d254fc2ea8985059626240b4839f03f21814a9f85ad023e2514a5985e729ea25844d081b9091e17843e195631166211c0dc9327101a24e24a2d5331263003c010801d002e558208fc01d002e05dc99681df023e040a0b4c16910ea25f4498816912c2262443a897d20a225140078021003a005c97f9645136e557c4d2894b313e2a0c4c0494b934a268424f89890c3e186430887030dbe61bc4ca494582d221d44be89850baa3e64498c1f312c105a643a898902d2252c4be90510bae106c74b87d30382179c0fd8df10f7a1f1c49898a7091e06e42f085cd2ac62474423930b128924c624781b90bc2255c498895d2ac6211c9ad494b929625244a7848f0bce25440b681b90382179c3c5915911c21bacb72893492a3007401081c1037e06e429889b72a32171448e8934929f62640e081fb30425a2ca4085ab12a225544db894f12b525563e1894f12ae25644aa895d0dda3e3a4a7c94f134925462f3878b243e45624a7c48f0372178498588471096558c45b8a0523de27d24a5c9ef0bc206e424789532dba1f0cab1989913d124760b6958082d3070443a8989001e007400b8169123a04240738101130a252c4a98f710136253a4a5d0c10baa179c2988021003a06fca8c878b22b2448c470491d930a175448e89b5127524762ea8f9903f624d20b4c87520a24aec0b4891d0a2a24d248ec9e703f624fa0b4c989130a05a448e89950bae179c4a5494f93ca01cc65f494b837205b49df80e7038237c43de87c7134a213c497884b116e1bb41f6971709bd24767b8816901ce175c0e085e712b225542248df10f8e257437693e926b521d643a83bb13b224744ad895122ee0edc4a7491d93b20eec48e85e7129625841e9840b1312007400b94f513c2175cc058df1020224e43e3989c93b30eec48e894b12c2) (ReplayFast.packedGroup 6 0x439e22f93ae9ed33da41ff50c38baa175c76950b98f1e1e2c20350a78282058a832c39707160b82525c0e51495418621e93912fed414e9d99346a07f172c2c29061254540c63a5968299d311946744fbd8146046c27498429f1f1c9ca3f48db87c2236a7b6c3851ed9000601680009f0f0854bb14bcb80722f2a7a7c58d2f3918e62e895b4806f18e401b4f4782f660ea78bc7972fa53b3e3c59516927718dc76749058b9224ea214c63d08510a5e14b89049ddb1e2c3d946b382361aca467c305119d3b9e24d97c898cf107c6334a8d8fa62a32764ceed02013afea8781009d7717648184a7194e20402725d4f702013806a7e81009be317749cb4d918bb23afa6c0c5dd26512f562c48bd49afb05bcae24243ae5a090a6bbc5db241935a62bf92149acf1784b0e4d3586ca58a2690c5872879347e2c395b2997f03a4ac54c9781d2563a64ac57f24b1321e2ee932a98cf56840804c658bae51ca214c039085131263f78c21a1ce48fa60bc71b137a2a5a032c409048a01947de4bfd904e20b47db88d92d35224e0508892979718f481f820a96b718dc7a14a8f8bb2430a507c5232632149a199cec906663b9a505c60d30c5281698b8a04941318dc8a94a0583c606f413749fd8306582a4fdc3df20a527e61cf974493ef0fd493449f5844e3e9a4f9cf2b1e5e1c4479849e39e7e278c79149f1916a24a470049ef86be46524f5c78502de23124f4d08b063a152a4f3c3df2a29279637983df0fe9278e29d8dda939b52cc4e649e183f65a2a4edc36716b527662c38df920ca48ea4ebd74f2d8527462e485550ac217d499791fe936f160c4eb49b38b92123c69097bf0fde234c2aa85f49313143ca02489581de2a3a0c5c41b001e00842ec908b312e17642a541698de60fc46c34101820226740c58989112a05a44ca89b312bb26841e0895c936726cc46997509367003c010801d002e3edc82f8539134a5dc48868961264e557a498c5eb136d14e63e292be82d3264444a8995112a062c0808989001e008400e80170a7224c44a4858d2ac227344d087c313a24bfc86c816912c226cc0fd8985126a174448e49d19342106ca9087430ba6179c2988021003a2694a8c878325be06fc49481f3119617fca4f87a5130a14343524931a966546c49845398a6e188c08086110a721f4c3ba874b13a222543e9861f0c2226cc4c286df214d14e64e888950316040429c898893ab175c2f398288a73003c29b802102c614e42f389491342175c4d9898513aa547c946893502d225846f887bd1239275620d950d13021a948ae49b39292003c00b8f712a1a26043528f2b0a2a26cc49a4539883617344c28f712a1a1a946eb85391e3d27460c594b3134214dc31181010c22062ca5987750e9607e471e49b7aee2608a0cac5db0836003c01081950a9526be1fd91a4912b0b340c5433b8f06510cc1785c7306628920c5c9d1031625f419d89af112a003c31180210c4e007430c8611002e557c3c28369136e26347a7894907762df44d089852172274e2e4913a936f17bc29b8f4f001e008400e801712925584aaf83bb31421e144d089112e9a1d0c1dc947b12d126be4db8895129226bc3cb963b235e25824dbc531083a53fc4d788959322460cc4d433b93a225f400785310042107400e801706762564aaf8895129253fc4d7d55b13492256007802112fa274419d801d002e2564aaf858505b2556c46989a51f6e420c4b083bb13421f1c44a49598b0a0da41e790ed05b10cee0c5833b2a3e264244bc1e902ee43fa19dc9d1031625f44c4889712b215fc0078021003a005c4c88995077626842eb833b12920dcc8d7912512c226943e3974920221f9c3a1955f0d5e0f3ca42433b867626941ea95390dda23cc38d866b2a21256644b897d083626344c89521076e0eec4b887711341225e4e8897d112e16144c682d92ab6235c4d288cb3136161420d800f0a62008420e801d002e176c2a5908b0e861dc4b1a816129fe557a44bc9d112fa003c010801d002e171c49a890d0bee269446f888b077626843e388972f62557a44bc7971312171c5e58961112b448c973479f879e62920cac9cb2115062e080899d12fa26dc0c58195066f434c1db8970832b25f419b8895136e062c4c889951292176c1b98c871301062e44a8337032a14844e88897020254344c485e1083626bc4fc8a09140a27f4224852b152e171c9a984231f0e3aec46988d71e2e1e7c3d189d3231a2314775846903160e544ac49af912a0cdc0ca897d13a226244ea86f102021484a8689af0ce6448c79349d7a4764cbc9ac49af8a4227dc4fa89f3152e234c458898928ea187c00e8619002e09dc38383d12c4a364478589af07fa09124eac5211312106c30f86190e063cc478e86ed13f506564c68981112a0cdc4db89d113aa171c0ca89950bba106c20f867313ae134409684c893af1abca9b41958bba106c007841f003a149c0ca49d5912a26424e8c101133926de4d083bb12f92256080833712fa262444a89b7313626742f3950d0bc2003c010801d002e175c3e38df12022260435289492abe112464e89cf82de5b8a4e6c41b001e008499d952113971dc40b049b787760cec4d04895866e2654080899d0c3e0cdc30c8703020254344c48895134926ce04d807319dd255e0bb9614912b1bb444a8980907f))) (q (ReplayFast.packedGroup 6 0x4e0ab14c84f125e47cab0ec7c52199585607281b9039241bcba8521f82fe487aaefc2f11c1957763c5817f1001422e2ec908aab8f03a492e51e183d605dcbad91e0ab6b17649c755a385c25d5c39e87b4ab4316fc2d680cd09fe03e426580410269464624a91909ca30e6c72881b49ad306c40da81770405118e2318d68a27b0f5c89e4d7d907a35f40a48f4eaaef0edc57350a782ca429c190554587a20f8c1f48b6caa331b5c268408d872a02328e4c78b239153562b58f89214952961ce90150f7547dea9091f71ff9466e1cc919aa5df162c8c6883d25de11a2212c63500661092a36c257097a204412c8488a89729943788a5ea7e3182ca6a53dd8af2048462953b98eae1d0296dc5dd099d4a6e08c852ca2371ecc3dc83972e7d427e2ec90c8a0e7175caa24345868a15e2838c5dd099540763f385dd01a92a869f8944b0af616045504b6587c60fa45b250038d762be27c0cdb92bfa253a044c7cd0f9e41cc0444f6d800e4b6a72bce5f05de395a767c23f06b53b2eb7586de9ca7002494d4d459a8a253a6e5c41d0202392c5ec86fd09ed370eae287670f6536ce1528df49b13620cb544d45834e34aa0fac14d160d05fe0bf957703ea5b9a3fcc1b92dad07d60fa817f07820afc55f45519f021f6a0fac3bf02ff55dc3e38b0f1b120e0c6c487970ff21f34aef95a10f8e07d45348dc316aa0dc44cf89a12aee2c3c2de85ab11c2198c9dc85510ef21934320864702fe57f4801417f96aa0d5c88d817f2006058453e90b709a2121c5968b1f1a8a19cc1668b508aa31f1c6e18b551b121e5c3fc81f514d256842d5855106ae05fc97281651b962d0a2a8c7c7133e36244d09577161e1e5c3fc87cd2bbe238433193b92b4207d45348dc316aa0dc42d595fd1b962d0c2a886511b65372e1b8814d0e9e372a6e1cd890ff21f1c4cf89a12aee4f745874d898ff21f1c0fa8a692aee2c3cad087cd05c22bf416b8d891ca605945a1814d1b85394ebc5878b0f8e267c4d085eb073a56d26e0c0e9167136263e387cd05c22bf4ad082d703ea29a45aa8d890f0a05bc2d590030292529441c886f07c641c26c4ca6915fa0d8c0b296df1b822d0a3fcc7c72aee2c3cad083f907f62bf455d87f928da2d523fcc7c70f7a56840fa8a69079a1fec3e69577161e0fe41708afd07f62aec6c48b4b0ff2267c4d087cf0b563e6420890150f7136260dc82d706c6427c8ce8847109221ec43883b5066a0c141548e5304aa3b2a0fac7c7133e2684abb8b0f2b421f343e785c1135e2aec0fa83f915fa51b45aa90152a3907d6abb87c7161e26844cf8d890b8226bc55d95a11d9e07d4ad14ecf96aa51b457e4d898f9a5e2ca8e8ecf1ed507d63e39577161e07d42d585c1135e267c4d095a10f9a1e5c1c28f6d2a324074b918b5520061de45a1874f145a2aec89983e91b1157163218641211556d62e085ab0f6a1ee432c8924ab67106c77e819d0a95568e1c28f471eda40740a0824f036952961b894a4ab431f1c574558187d20732abbc7c72d19558e3328064aa731e2c8a786410f7154d6330845caa3f0f4c559551b8f6e097c6dc551982f657f40d38356aa2f05dc0f681e0aa235de40fe550f8c96191c6dc550dadb21b92a7ecb1f2ba22cb2a7bc5352fbd4af627d8495257a472aa74d3a706b5533617f82fd11f5532e1bf81b0a98b07640918202a98715ac2b694cc8d130e5c344549f8c865e22a46c47d24dd5216561947b87762b4aa1ed43d193551ce61a8ca30a76323aa1ecca30f4631eaa08c2170a6614c4350864b0c51503613c934ca80b21e442f53ed8fae32ba9f4c3a918e54f1e3908ed2a77f076408e81fca73714cc29893c6a72f063c5fd53958a5e15a42438489097e4cd29acc04129054c5632c9314a657169c096812b0bfd4ca609985fca62b14cc298863f27894b7e39192bf8d361c1a946c04b02c549fe2978535008549a613c945f0435492e11a8320a457182c3068704a3fb08d41514bd9802e007407f41a183b2104c7b481d908260ffc0ec8413024207f45ec81a109ce44040bd960922a543d62be90f4a3df0524355515d868a0d1cb0450ffadf6234a823c0730ce605348234851ae162a5a418c099209d0686915915d10a20764090958717b217a420981fd04064aec87f96ad1f860b4ca5a85fd2e7a16a42d5843f249649643ff84ed29fe15e441881a12f861de4133829b053a3c748f791fd15b949662b987fd09dd492e1d0924aa457457442881d90242561c2098bd903fa080c95d96ad1f8652d41ca973d087e48ac925d0b90f7148ae915924b1e3a3cac3398b2b08462d02925cb1f16262c5c35c8f2f2b8e2c743a58f32a4572c6c59495ad167d48562118adaa41b47bc78e44eb8bd215a427585c2a3fb3bdc17f8f32a3df3cbc2518d58a33f02b407f5195881e407c3f9515d83b253a28a9c3ff2c7a1012428c1d902422f64209885104065ab420251338026006407f51299b7e33740c78ea4929f50444a750018e0a404c8004db99b660bf417d82ff1b710876015821d29ae01da891c8130d8143fe2dc856b0b4e104c09081d9040643fc3ff4851882604840ec81fd04060964131826505a609445ec83ff080a5f64b35879706b23ffc8a788510b4e16e4b1e90ffa20217f2428c7970bd253fc8dd942b00c658cc07f80a3015a0a8a32bc65710a1) (q (ReplayFast.packedGroup 6 0xb1c5a18b3d14c2161c19d8b250b922accbcc93d111a62d147db962a858f2cf4530858706762c943fc82c715ea48ec90388d322fe2d12163c7f914c25efcb4c8b3d0b0e262c4c68c1d168a0b1c59e833b164a2cfc8be923a983b0fdc0c197bd05ba1e3ca4388e10f9e451a3fccb3d14c20cec59285c92f7e2acc9e887f9168a2bd460e98a0afbf0fdcbef58b38b5260162de87e4af7f0cec5928b3d0b92459c5a18b412e86234c7db962b280e2d12b15d771221a2accaa4d32715e90ade15b8718aa631eec3c4877ca50713f47b78d372e21308694186f301d230828a3c39303065efc1ad4f61a16a44fc9514df1b00a3d84b1549158cb21ee228bc1050a2d022604495308a7319cc37691470a710ceeaa485d52a7e0cea386c38507ee5cb448a433baa924c645309549093e0cec0fd8df1144a3dc4a5a8b17166201cc38680e72d7d62b69a6974726895e5e1c995dcad6719ccb0ac4492d6507365598af5162e06e41f281ccab47298455995bf1681552624f833b16794c7e5a295bb168143360dc90cc9be32cf40f98ab286772c9419d8df115ea4c7caa48b072b4625645a055a387762d0ca6498b6aa934c7c6f88af506763904559954916821614c1d98b8aa930cec6f88af5263e3904559839f2a922d0cc3794c9268e2b2c9a68ae12b465e5aaa4c5cb2d7139064c5898d02ee5dc41fd81eb234a07945a183bf15c20e44720531f94c24c7c6f88af502de2acc1f281b9038e3edc4698f4aa63f37c457a931f160e549e1e7951f86ce53568768f4aa63f0cec903d77123d137c6a6a8b07315a481ca6a8b07067617bc5128df11566547c10197a92c2a2d026f8d4d5160e481c0bd833b0f2e262c4c683fd2a4e2d04ba888d310c60e241ad8239047e0f441dd83b716862b843e38df125ce1bfc375931f1661549e19d83fd29aa549c5835207a9aa2c1c53085872a922acc9039082aa9353545838a61067655245a098af86e6627e1e89851881e2224c23d0892ea155261fe9527a3b662d2162c3c1058a2b2a60ec3f9070e3072a6ac33b221a47a65a1916787820afc565433bb1662cfc5a287c5313e2bd43c39173125a417c844833b160e62bcc2385f705b22cc42c885532a910cee16598b3167e2d14c4f8af522e624ac47c94d1317629843e290b522ce2d0419d98511661459ec598b3f168a627c57a9173125623e48f498bb14c242d433586ef03d624b484481770bda262c4c6903913f20e7c01e98bd168617748b395270f762b84ad181670ec20b5c0dd94d51dc562f66f097e7162d627ec5d8a6123d22d143e298b3167e62f458383d522f224b482f9089317e28940f4989f16826244a0b8b16b13f627cc5b58bfb08e0b6459885532b8d62f68f498bb14c22d14c598b3f131626341fb972523c22c5c5a083eb28b162ee5a298b32fee2cfac56c3b9315962e61658a24a3d32d145598557aa0e234c16c85570aaa47a2c5bc3b715c162d61dd8b42b1670b3458383b905862b2ac58c3cf0f8a416ac57c3b9144a62b61608aca858f0b1cc50c3c11595627e2f6971f29ea44b2c4ec1e9305360a4110502d871a40b2c4bc7432045622e2ee95c0ad735ae49935873ae3e5404ba54c1d983a105ac37c5dd0dba5702c31c6d114196146335867310622c5ac23c82711a623cc6a085f7162e610e2e295d0b077481ca07583382ee4064c2846cf81de1dfa362c6c50d9d60ae27b8100906313e441858298b824042befc37b0eca40a4bef58238f16201a8b2c0c722c960861eb8338a8e351c416c580d87f65772bfbd17d1e955f7e1bd878f0eca1eec128835a8677161419d57c5870e060c1fb878f06b65ef483581bb22123efcc2357a587ea5e929fbd3f70f714e2e2c9938aaf7f198c83c94a49dab5f146ef491583da620448a803d1da958e60f691c52285416e82d836723314e9e9d386650f3549761fa80ef24b9229e37687bf0ba21ae424797bf114e2464b1c4be98dde1bc45f453b58de2551a275c1ed02ee06b2057c0630ad2170c27580ae88534ed421457d5933e0eec4bc57d3a67612fc7e146fbad262b62083c6fb020d5f268578ac283eb07d452c579da05e1f8abccd75f0be95e0607b84952f015e263c292c89b930bac17e8dc8a8bb574ca2e87e2af03001c00880daadf3107cb7c577f883a107c2778100aef313bc94a8fc109e15d8e1c993f2a1eb173487a575b87d60f8c57f574591ba5d1c3f357298bb61f243ae87e4adf31074b7c8100ae4700642ed92e486e30dc45355717801a007c0b19310a9c3006ca7056318bc258c2a05c76528155c462de8e9523255c3e00c800b01b55bee297980cadf3142c278559d8cf240bcace87b4adeb004c0038166ab9703e4ae54dfb84d637eab73c26f262e5b9605881de9bf70fac6fd55b18bb6483cad89512adc709c4137860d31155b7eb6e824b06a623bcb6c56dd8f1e1ee2b6cc78f20520d6a72bc0bb15b90bb61768e571b755b5e00c800b01a53b1e0048ec6ad8f00f40b056c38c9e4f3ab54d3ff2b454a5e1f48abca24f182c94b4f4787f23d1a6d6c3e92c2936ae8938f4a8c0f181c7a54da99b5636b43888da8ad1703a4ac45683afde3cc2b39d0d902cd58760dc961ca92317042d694909fb303ec7bf4e158c2e3f626f6d07d0dde23cc38c4de39bda0c1c17f8de29bdb385417d8deca5131774944563b8b0a) (ReplayFast.packedGroup 6 0x7a4c5046898ed21a22a8cc5dd2a313e3e08b938485df04947c7421185de084248bc2d1122d636e0159234884b128c21253b98f124ee2ad5c3132b554b3686092cc960f07145834ee78a063b9ac6cc6f90dea1bf40808628b1af4d1c37a86f91b6a04048175101824a440290ec58d24394eb6c5093ac831b16240c6582d87be60b25c8c571172157ae2f495ea93d716344f544af895e1f8a2afc3ed0abd63567f38488a60f1e6498352ab8ae61e4c95558d3804603ec48558c3916e5492a65c17b299561d61b99874b057483c4a94b7581ca03a45ba5123a24621628ccd19924415fae3b9969e90571bcc41589e483230db40c851b58de646d2bdcc6d12eeb143c80b97ec971717a43cc8b8aac7f1bcc4eb50178932405c215850f02aa5dd2538d7b90e5a29c2ae7c41d083e60aa9bdd0d32aed4b861e8840e9f433d547d046858f161a143b587590f1605fcb1f52b5a5761d8c89a8e972fd61eec0ad92e12435430e3c58e4721853dd6ae78f74a10b3a5c20d91350ec6176c3c593470f8e4dec8a78dc30f661a6c81b9085277218a41d092b4a6c70e643b5815d30fe615c0da936331851d9e080850b2efd1a163b386850f65621608085e9310963161cc876b318963460ad8a8eb18b40a4c6252fda0f24bf2c67cd3723ed416e1ed905ab19b5d947af58cb88ae3e5ac64c3df19c5631e4de90b4b18b1dac0ae9857073261fcc04847f0f75630e23f87b6b17362e4a3a51fb8ed647ecae298bca9d30f7cc60501f86ce47cc80f91849ff71e3c297838b1ff653a2c60c6f310563d428e8c6f313a24742c5fc863057962f63c783810f6d62ee29796eb1fa162e699785f6b16f013424550df8f8e437a743c4f102010cce1998e86b16b3f3c37044db8afa136a289c5d50a2562861ca809326594da62f09368a2934524190524b8ede492ac3cc74312094926924966ab02746243f1506d82ee17b49d5930b20da008abdfc5a70b6e1342bddc5bb03cd5e663469168aa2f1e3cbdd53778bba4dda119c15904660c9a848c5dd212141b6a8b906ca57b175495e5149a2920c7a920c4fb2481491e923871ca85f50bc2bc572582fe404293ec801079a49f2a10c6db284102360ac808cae1707c4c1456e58baa13ec8e551c181f2470484c569984c60944a77c79707fa53bab15d2010d9243ba80ed01d0545588e38593d52dc9568e25a84c10b852e662f5971f29ea46b2394c7290e3e2e642fe4dcb883e372aac0c5d72b81523e30b948eaae7426c9a2556ba7660412aaacfc71275552607482bd02221c6c11c806b2c85545e2dd81deaa2316b40ef50b181d242c2a68c3d713bd523e30e8706a90f03e498651f581f247d2a22c51523e14dfe378952ea4fb03bc93e535b8eca0e5c8a7531fa28616b4a8b530ba75603f401145138a264dfa938c6f324e14abe1ed89dea4e3555495152558de246d6074923ea2cf17548a14e2583d2554a07ac0f500d12636a888f988fef1bc4074871909ba043c35791b48b2f17843c2836b0ce643442248907139e22c42cb470da0be27ea19dc9f1231a1634039925484a70ff40c187970a1a404498085c11c4a58220e2c1c5131a262c1298ab302ee07ac386839f207227e401e89b106762cfc8b38b432b3a1f2c3618a0d1d8e059c09f81df2eca1bdc24d86ad057e09ba19dc70d04a62acc0e2898d131647841fb90a1168a2bd43c387c5079a07ac0bb833b164a1bbc3fb892b125a23e4844924d168652cc59e957330f22c5a386c2cd168207141298ab306762c943868b4329665dc459e8b451c831724a03470d967e07141298ab306762c942e887c30e1a2bd43c29271167a39042c28b4529a2510a938caf506762c9435c825315664bfc5a29173125623e4a22470d967e0cec59286b90ba207141298ab3131626343869725167a2e0c58b51e989361ab2129c1c523d252cc59e833b164a49c41298af520df4c9c8379742a4e307148f494b3167a0cec59285c9168216142fa88d31f6e417c98f910d2a9141ae35c8dec84a707141299873167a155c5a250578f260d5a68dc0952cdd2a0e71c829f1a3925463848f3a923b05e40d948c9a9ea47822add3a125a64d6a163d70b2e85071616381c503e6523c19d8b25058e07140f9891d0ba2156cc388b308ab70cec59282c7038a07cc48e91b1162e4bfc5a287c507d661b451285e3091e03a454188c924e22bd42ad88b320d606dc463491d858e07140f9948f058e071497f8b45167e0cec59282c58dde45e40e6c92b11f249320e2cab3038a07341688a25058e460ca438b16839b2cfc1628a25058e07142eb8a61156605b419d8b25037224745a2910d04120f340e696232cae2cc248ecab3058a289416381c50bae29840b6898b131a4c2c42492af107a2cc4b2b8b170b1601cc82b8ae12f22568a162c2c7038a175c5308ab302da07eca408d1b162e254459841c596860b145598a2503721f0c19d8b250ba2298448e8b3102da0b1cac08b172cae140422885a909e2037c0e2884b105a561c979806b2ad55606559948794c206e4ac05207800e604a8bfc5010c09451e30d86210e0d1a763c58e470d3930766ae82831a711fe6099812b1ab10b1e59e8a610b0e0cec59285c92f7e0b1c5a187f92ee22d143e28c1d15ea53443c39442983b5dc45a2838707ee5f7c0b28ae107d6373c17e8ee88ff3)))) (q (q (ReplayFast.packedGroup 6 0x4cb2a8bc38d2a2d56c686995b0b1731e24c9a53b98f924ee2b6fc2cd1585558e1c396de88131024ab15017b1a2405abdcd8d12f714a0e700928291270a1444952718b9262e22b7c0e924e102be2b780aea8db51b499a51b9a3722be2138c5dd1f82237413855a1892a13fc07b90c9037a06ecad0802296e303bc5b8427184e209bca6e80b109a2183400496fb088565ee8bc8b56ad9f03a4b6751538dd64c02435c7c722a5137e15d886b09bd65e63798fd291b70f8446d44d789ae0442cb8c1eb32e165de2c391b915d954162bd8a24a8cf0faca3351138b5a444a46dc88111b63edc82f85950b265412cbad3d1156d65ce1008e20b2e305dc956596f842e4fd4485596d85ce0eca646ca97137a323260bc6f1182d65ae3b598bca5671d6c959596987fa3ba2c19c37f0f2e0ff4c778fcd306557de2e480bb2bed659e5848a8d15695b9e9a696e70aee64ea711c1c11c456596cb08ac4b2c7086410b83b2b2c301cc465918d107a06345ea4e099c1251dacafc8bd2061454e8a99222b2ab1c9c9a3593984c21ee2a30c60b28c163ce556932715dd3df621185cd1ef9600ea6c8a64a8d74d34c9c5391837251aa3d0cb55167228b458f87a114d13d961bf817b02b2023c0d846398c723d94a3a51eda72247b43dd5795a5d229541b08a569ba305346e8557f8dca1afc71c5279829244d493c53d9829244d40fa53a19922329c2518c12a59b1e3c200504f8a0e61c4966868d0356413a97dccdf24de3c0a87bc0bb21ed4ba61b3836d15ad3df62248f7ca49f11249d0957f116e1594495924ea5270694bca4ba797361e845d34b718d9e4b4c9084b6d96e22db27dcc6f11fa51e8622485e10b1a05b40738fb925f64a4c3d093d898431e0c61052998cd61cc288ed59f161542de974929880bb01747cb4d6b8b9e655202dd0b70136016c02e8f9c9a2319cc5774cd3a3662b6a5ebc5d330052ed62c4911c95172e241b18bb48fa31f443768bd694ef29dc5454ccb8e12334a1b8c37115d52efe3e298f296e7332c688810b1ad52db65b68b73177d2db61f683e716d95a8e28696a2a6e305749b851c38f0a470acaec3c51431511e3c785e70a5e174c8fd876b0dd2511cc5e595ba616077a5ebcbd711e51f463768c8c868f185430b87d0868b0d1c1a2595991ee1c72cabc3730ce601cc76652ab88624aaa289c4990192144aa9ec3eb2b8d4b5e2f1878725ae54f2caac5d1164950165ab86f3166d0dd6a028374b23f130cc8f540b8702502a0abc1570a992ee62b98e4695272a4c1b58bb8b2a75b5c0df5805a62241e2bb7c21708020602a01c14305bd1d068c987411ea94f5e0be976e9d0f107420f8e86a5970044a0142a18542028c96550718bba6014838525989de496422b93d6b2a315b40d8594f8eae12babc7cd7b1eb203628ded1bd24015bd6323978eac571b64b154f8789d23e1a9b5d6f526d520260038808b29b09e41394bdb8aee2f6a14ac0a7052a4fe2ca5c7ff2e2a43baca4c45f0a51009e02a8026b28f4bb43f347558b561d52976c5ab25d94d862d69360b28b05dc0f35943840e078aca0c6a30e090b8675382e0b27f194402682c3046d64f6030929ab2775d1c3ff5939ae8e200ac9bcfe9160564d63ac87b4b26763ec58757f58c2e196432f99152fe964c613c8270b07b17b4c1e592fa4a6079ac96c73f05cd030e7c88358817f011402684d0800702fc00180c280eb15ac2dc87fe804f009c03a58c383da630a5f3c07317cd64ae22f8522b253117c2205927821203fa04ec09d0e1542b6050828501813f9635388d0906720cc41090ac906700c47f2415190660542c92c1ab040d648e99a90e1241d6486c7c8a28b23f04b414f80d8b23b26f491d47218e4251fac8dc0bb1651646650f84231449645e0b2976a84770cb411d5915872e1ee2c89c4e91f25644613c80d6ab3f567c588590f81d22c12c86c3d107c62bb2c7ec3d131f9642e8bc8b58b2031bbcc8058c382ee630ac84c6a92ea9641e1358ac2b20b03940778a22b2072abc5568423156551260a68581289164065a986f1167563fe35080b310fa09da807d00f0b8563f61f58b10b1f72c343a58b068f5f123c3d758f98dde28ba5c0c6ef14d51afe5c08acf16521afc5a84b81970204e435e8b2c97031aec5c049038166240ac7bc6a90fa14a2e039858b231a20f494547af8bca231c42388b30f5d468e0bb91a2996309e4169403b807632c2c7acfc302664362604c3f51812225229cc539174d2a7e3a88a9f15455aa61cf87632b625aa44a757759d765f3aacbd8d12ee943de35f8d5ca01b07ac0bb90f688c7118c35543f387e6565a6fbcdf70aca4032bf6c4952fd94a2e94590ba97471bbc3798ba2a5cb04f497258f387d66302c6dd75729294aae28192ab2b79555e37980e92aad23261c283f72e5a17b44645773aee65622767c7991d9d60863c2816f3041535e3c283690f5949261c49249206500ae015807729ae636ac78c10101f25be476458ef82a60b6c5b756ed810e5bb2741c0d90bb23a0ac76d097106d63ae1b49850b1d3141c95d58e79e3a4d946ac58e58e86638e3c283691f4955263789548a27b05bc89e58c3aa22450aa35c9ad01de630c4254bcf87c251ac5e7892d0ac621340e358e1a4421bbc89558dfa3263e82c6ec495171639fa95bd2b72f254866bbf9218b143) (q (ReplayFast.packedGroup 6 0x27f6bfb8a528c0f1bbc135917907d644aa1b8c2bf07ee28146fd8ace856f5f140f382cd13fa07142e382b7280e2d3a15bc9fd038a2a5c469905f22f2079e0af83f72e5a44344d2900d02be443453582b703ce5f1215bc15f221a2d5c0af910d14d6079c88483711c2d079e0af910d07ee0b345a982bf15aa060c767972d03de28bc7a588d904d623e451f87930c0e079c2d6950b2e8a1abc6bc82b71d59181e56a826b134a037c98b860710da0a345978f591d8128fe0af910d057e2b5413583f703de28bc0c1835706b6091c12783bd15d628fc0f380df262e181c1438e48947f16b451f9745062a44a26c4c2811d4927f60f58183251e27f22abd54f15790dee1de8aea84930a1c1408e4882bf057c15f8ad306f60fdc16582490f2e0b34a77908704d6201408f8f871d7109260af824914d20b340af998e86f70b2c0af8249157617bc0ff85572b722d62124d10b02be09242f782cb2d9109260af987311922d642ab8aba82bf0b2c0af82bf081609241e0896512d2487c5678d89077e2b5455f837b2c92210cb81564983d660ca90fc3c1057e102cb6f4d8982be4fec0e2424982be071415f83c1142e621c552415f859a057c2e582bf1b12060c90f837b07822b3c56885850596285c2fa88d72c9209243cb92f114a659dc56386b9197e2e0c56495bd158959de2ec8f4d32c9592615f8ad10b96501c56a54cf851a3cba90fc15f243e661a3b9c3130ee53ed63228fb49b13362415f83c1154a5b3452953ff95b62b94b138ae69a1f61946874d89ae4e3624124921e9b13057c3e985ef33163624a674ffb8d762e0a145cdef1c720a2c68e415fb126057a125c5870b06296a0afc2bf02be092c15f815f1ff64a5e1df8abe9ff71aec9ff87c30b961d0c3ed892121125c721c3c15b2ced092e56783c915c9057e3c783870a5e1daccb59151252e17b41fb81832c8a5ef41ad857905b6019c1258ffb064e057cc6952978fa62724c0d964894df0fac94b43ed94de2be21f2c3ed15fe0f9455e49c7938e2b5ab24d8030b965922c01d9a70b0e17d44698fb720be600c480998cb34f29449e88a6ab34b1dac845564994d22aec5ac964916a13dd67ba81010a0a5dfac01cab707d2600a48ac78d1229668e07280e91561504e2ed9412adb31eec12896d8b1db16e42d9942b23252f46b848a25221a289c2e38bd0a933464ca4c4bd1942a4f4451742c795722d245ab8a2b169e0b1c37780e520fa2cacc76882711a623cc2ee810f1a8202dc5e88b1ca18f431c75359a18f0e26a2bf6c4f92fd9667e1e68416ae372d4c5a3910f169d58a6b14940eaad703946b84bd9ae362f64ab556bfad7e56625fec0e517fa0442ccec3f12aad2a4e87a8a9326a5666e0a489aa8aa31ae42a8923ab31f663c5ac56c9969628b455d8dad16a9240e4818276abe31a04b644dc99b9257c46e65531aa621ee2cccccaf192214ec61c5997883a106c241491d81022472ccacae515d62b9ca2c8adab3270c9c0a08320b2eb65d45a953cb91a6417caa7998c9b13172c2c285f511a6417c6c493cb1579664604c89f89eff3dfc2ba845912153dfe7bf84f70b7e64bacc7d7f716a166368bc8abca99f28545168a27299e28bacc5cb4916aa2ae4a678b56abbf577c5a34f618dde3d829a1cdf5268635c2bcbc5b923261984c1e467f8d923d54852867e8a833e140a48540a9730fecbcb4ed9a9723b62cc4d8d70fc50fb61f683e71551661e2e583bf15ce501c5754cc589e213cc22b901297571bbc5a34ba999f2339c29d8cc482d3285450d8a2f144664140b44a47948e28525cecb2f16a61ae45ac4a45975229145d78bab2d662e72a04c73d2bd935866ae87d71ac10d563c187bf0e960d54a0458ed94562ae4b808b36abbf2cd455b9701145148262e887daa147577c6f74f4797b23b223b9c31131da153a124c15d299605ec1c8852f2a020fe47a382dd049254b419387730bd60e4498883f90f2e53fc7a394cb2146199c904845cb30b1d94bb1839304b20c9abdcd5510be92ece3c28bb2ac7f5824403559d82b206d401f803d064d346e7bb8d1aa89b08641099148a833458c3c88408a7fb0564bdc53e1a0464ff45c15389b1464212940c5031ab1470e1d0959ca02f186430f87052efd26a6377944c893b4f844d440838d1a50640478083004603ec24e92809d0703a4b1f49a9a386143c2ec842b2126405c265938913523a0aa8dc7430292546c0d8522982ba0e643b5985730fe48a29ccd01927320792bf4c17703d25fa2cc1c0e9022157361ca83fd0f2e63bcae659819e1a0e9c75c51518432454251bc0f9146d65fe010841b1d2e059a9ded3bd1c1965f62bd87449f1b05dc7c65953ab2a07127c6c1df2ae23e32c40c2190c26084c31287750641534ea6987650f12095c75351d78f1a475a4fec1eb07ee0e1491889fd049e62027afcf5f05c9427e297909e972b1ae45ca50c98bba47d42b490c8a59319cc9645935844e0c92affc397064d4d361cb95fea10f5d1c9a692e6a0af1f1c9a387e5210e1eea16ec2dd20ad63866ad8d490f463582bdcc22d064d2a4e3a18149064d21ce4398a92814b0294ca956ef8afa453254fc537153d405e20f9016a5070f7cc7051c39c025ee288dd28320b929de2b5911a94eb0dac8e142a194ea29da08dc11b054106160c296eeaf035e0440458d183da) (ReplayFast.packedGroup 6 0x4e4560815f2ab62b0a09cc0d9159a161433e83f122e624ac49688f9211204e4567923b216a5164bfb8ac70cd62b144188a5282730364566923b22ea2a5c6a08ac715a62b2c95c8ac481b3036456a89fd158604e43e9867d142e52d41f781f3147a2a947e18507159e1afc6f643ef8cfa52d409c87d330e255fa06cc9fd158604e43e9867d142e25a44b292ff2d5a2a942f283f915a25d2c3c594b51582036456386e50d7e0fbc3e180e50ba23c4c7978ca51aba366460d8413103e1404ac384a11e4243649ae87b487f319f4b568acf13fa04e450b83f90ade28f4c3b96c12d422b1a51ece5d1585232656181eb16b9210e0f588428fdf2a5cb8e8d412ea25d0c5658ad3158a2b44b898ac68cfb2b243f78ad50cfa294c4648acd16c2285c074840b12d2259451e835f06e60db45688abf23560b4a5b0ca17159a294c2c382d911a63edc561815f1582503c55283fb21aa2d7656183fb10861534568981b2bb9232633e87ef15aa2b2450b80e9027223240828b5d158635c442183f915a2606c94b4b5d881607f46b848c9a5fe28fa33ec7ef15aa19f409c88c925fe2d72464c67d1592285c074810513fa2b0c0fc8d708cfb2b2450b8acd0cfa2a941f495e08cfb2b345648a1701d21fbc56a88c915a219f4ba88a3d11a60d7c1b48863158253bc11c83d122a60af23f7cac9142e03a437987ef14a62d8456697012e9e2a9446988c92ea22b425b0c1390f7e285c3f78a5316c261dc0f68aa513ef49742b189f696c3285c3f78a530de603a42248c4924ba1e0c55288c915a11fbe07486f3184a2b345b08aa517a25d3c41388f3185231243f792a730ee2b14495848f03e622dc5638ac30baa14341ef919520b61fdc1b9954b158130a65e885612a7930962c3974f24092f462c987bf02723a0c5664b618de65c040b68acd13ee1efc09c48c9942e03a45b08ac32142232456a8ac10f8a1bcc3c38c4933222b125b0d0af142e2d845668b7d15aa2e1ea64947a96fb0f7c74185930b22571c2b092a696c304e40f6987708be1124be38ad516bf0f7c3df95c68cfb285c5648177158607ac5af8acd0b0a057c560878507c62d8456a977107f62b4c9cc83bf22ea2afc46a92ad07223e1433e96a703692d863e2982f254d2d7ec3b92ff18422b5251ec8e325c115365668a3d142e153410390d329092d761dd8ac28a9b0ba420581eb02be2d745298ac1158e05bc3c2836b0b92348473e805702925b7c2a686e52c362b4a51ecacd0b0a2afc51e8ac72e86235c465883d2f9207ac0af8a5315823d3c1df93830292566c5694a3d957e285c5668a3d16bb07ac0af8a53158242a45be8ac48adf2b2c1fc89fd1586607450b43f987f22a94c278a3f0ade61dc1fc8da08adf0fe42b78a3f25fe2a9251fc9fd158515be56a83f9147e2e1c5b083f90ba604e486085fd16ba141c2b78b5e970f294c09c988915862af61b99590947f2b543398f61027123862e9996087f327f456181c10ba628fc55e83f90bfa2384880926a957b27f4561813915aa1efc3c195332bea294a51fc9fd1586174ca9f85d31582309452949fd877604e2471c881111222c484492ce906b113cbf3467d838a2b0a2abc5571cee0a0c724455784f60a2476044378f2e05ec21b83892add10de3e387972402540416394a70bb61f9cb9493c4870b176c3b695c5086e194a163c2c70f32185c0bd90d30aae0e14b3695fd1069181e7e388ce8aaf14bc0bd82c72cf617ac2f687990c2e434c2ab95fd2665155e297817b2cf6179c2f6924887ef18dc32b4383add22c2a163c7990c2e05ec8698389047e3b3c1ac82c7082657f481942c782f60b1c869861707121e6411f835907ee57f492442c7a1a6185c1c1838902f63b3c3cc823f06b20fdc2ab8257058e0b0c1e6852f171653bcafe91350a4e3a64cca4557abfa59aa1fbc3890f3205ec11f83590c2e434c7ce83f704ae57f499f43f78c1614bc0bd8b8b07060b1c16183f70f323e7433085e728560e2411f83591d9e186c30c86170c2a434c2ed82670aae57f417291a30032101413b87c73295155e29192930dd10fde36e83878a464aea163c3890f3205ec11f8359070614bc5c5861721a60b1cbb282e4858f0e0c169867d07121e640bd823f06b23b3c86991e50a5e2e2c16385db070e152cb5b938707ee16cc82e43f785a6186430d8491079a14bc2bc84470cc2176c2a582d32b621f9c39887bd097e086c5648a172b8e2b521c3c38305a608fcad883890cfa099c3cc817b06b2434c8f281a526850e0e3cc817b21a614bc1608389047e024caa995b106b2048413391e5285619646148cac86e3478c13b42c782f6176c1c48386856f1d8c81641e783ce33ec1468d7283cf0a241438d0082bf0e0c15b81e702be44341638abd03720b2c517855704d60fa407288d3170e57844368d410dd62cec5978b9716410b1e16383eb250e611c49642c78596079c0af910d0bde0b341639709038a171c54b8bd1279665d215bc2bf03ce2a940af910d15aa4f442e381c52e122b443c195bf11c6294c0729727142d079e15f82cd03ce0adc0f5837113fa2b3a1b8c1e702be060c1fb82bf28ce4c5cc00974484df0fdcb9681830bda0afcbef95632f7a653ca7b82e52db2006401081bb2dae40bc137821b0fbe3f3a15bc1e707ee0b340c182bf03ca037c15b83710c0e))) (q (q (ReplayFast.packedGroup 6 0xafc0418623073a09bc4d582e70d7d1b9e15f800f003a034c3f746278c46189c30886e731b2372c1fd978a8dcf04043c583f10bd21b9cbb8910d22b11b9e00e82bf001e034c30f86110dc21fbc3c5839d0adf09643dc43f18dce15bc40583f1073e04042f494f5001e4cb481c94d332fd0fc6373880b057e020c2b783f10c3e0074308827328de0b3437185dd12623d1a405c9a10dce1f8615f83c101051b9e3f086e712fa0f144d046e792fa1f842b781010c3e184449a89a112e21b9cb509871130a265436f91ce8dcf008400b800f003a106cc2b9561020217a4a7a955f13222a5c37388d32b9225823f0c56f20a21f844c887d3020217a4a7a800f0042007400b955f12fa2584c5383d927a62694a6483f912e11f862b790511322252c3e981010bd253d40078021003a005cc55955f0fc226923fac11100d660c22b7c1010bd253d40078021003a005c2b798ab03da07ac4a589912abe25f44d286e70fc365f4c5346e7801e007400b81010bd253d4010955f315626941ed841b283e0f142bd897130ae55822b7c3f10c3e1f8415f86e70ade54746e5908d04b21fba373c7e103f2264420d8e97038a04042f494f5001e008400e80172abe25849c698a48adf1f840fc83f10fea15bc37347f5929604042f494f50836003c010801d002e615c0e289a5132215ecaaf8a8112c11b9e30882bf0c3e1b9c00782370fdd1f863f082028fdf187c00e827304351f861f881010bd253d420f861f083a007430c80170cfa03fc63384f70a0e17ec3828efd0f1656cc0d1819d0f721f8412c802113551f8677e9029020217a4a7a861f0c46008430882e30efa5704371829d0d7f0bb44b8468da00e1ee233ec1010836107cc08462daebe17da1f8c67d020217a4a7a800f0c3e107400e861901aa0fc438292410c5a26421f8c41d020217a4298856f02ee15e43c094f521820fc44c8467d820217a4a7a800f0042107400e8017315603fc06a8f9712962644aaf96b912c118b60078021003a005c4a589a5132a5cacaaf43f1801e008400e80171c0226244d289811342557c1f8858321ad15be0808f4709fa319a2a8c93f144a25049a9893c8547130c8f8421b8546086c041454d910a37e2250c51d2b5d124e1b18d1e87f315ec2e385f511be222ca66840e87df15ec2e38550875b2d8cacc43ab8d264c8217cc76520ad041e6ce80d98fae3662041c0d901060f4470240d981b20b2c04140d981b228fc56640d98bde2b0c04180d915aa041c0c4858705b2234c46a88d7119620f41f78ad11c460dcc55283bb15a60be48df8ac085f321bc2ef80830212259c4b1816f1e9e1e148b58bbd14ea49cc19c862d00aa00a41d683ab05f214ac2e3921d118e2b14405848d2132124c56443ef9586041c2c382d911ae20f44698fb701b22b541f78ac121060fe455243ef95860ca4a1683ef157e0eec5698765072e415a1f7c2e9119a0f148428ad2820f036456a8ac3215e294c08383ee89371d0c3eb924687df294c5c38ad0820f51ec0838aa52ea2234c7db808329ca2b0482485632d22037c46c88f911be222c46b918d11aa3e148698acb081e03bc5648917159e04e456296632c4e2b1c375930c82733d9468d4107810625a44b2912d1c4a5fa45688ac1158a1e141b483bb15a6434c56585c725922b3c8c59605158e0e54b3040d99586020c4b489650fda5f2409c8aa5020e294c06c912d2a2a2b42083c08312d225942c382d911a6237c82f888b306a1bac83f8ac10de61bbc5648acf250e447c07c81072b962b443c085bd09360e04959862920f25bf209ccb85158503660f487e08107128456a80d9159a020c56283ef15821e1c2c183f10a9a0fbc56084a115aa0fc43c380d9159a020c562858328ae15bc56780d9159a04e456889650b9637cc569456f87de2b042508ad501b22b340418ac50b0651c22a6cacb0b8e515a250ca1707de2b0406c8acd01062b142c1813915a20f8cc1d8aa509422afc2a6980d158515361b096da894303645668083158a160c50b83ef158260ec55283e302722b4425089df170e294a250c13915a2036456188c929725c0a1f7c3ef01b22b340af8ac302722b444b4896507760edc5698abf28161d9451c981287df020c56280d9159a3504469905f159e42f41f78aa501b22b340af8ac302722b441fcd8a328f50fbe0418ac5142e036456698831a81020e50b83ef11a63edcc3d84a102722b4433e845107f217a44b489650a9a05dc2bc853501060b4a2a6c0d909422b0c1f788df111619f422883f90bd2294c1038df91582060c6298578894304e4568895b07f304e4568878b15aa1e3c56080d9159a0fe456290eb1a810fe609c8ad10f162b543c78ac107e21e343c487810cfa25a44b283ef11a6417c99e87f523e62b4c3758acf23121a34281873087df03643f78acc8273036456683f91582057c561947b01b22b341fc8ac102be0fbc101813927450fe606c8acd0b0a285c1fc983b15490fe61f780d90a9a0fe4205884287f3036456683f915aa60b456143f981b22b341f7854d15962a5c46f888b2f6223221f7c13915aa19f41fc8aa507de2b041f196e701b22b342c2896912ca435470383fb320e0eecc7182d315a61d0c37e91bd0fc50fe650b80d9159a0fbc560858530750fbe09c8ad501b22b3450b98291b5a2a9209cc0d9159a) (ReplayFast.packedGroup 6 0x45600790a123c20f343f099a116b104060af82bf01060f0457e40d78202664406b4101a1420afc1bd808281af0074069c0d3002e057c15f808301ae2bec56b839f13f24d8c37794d3038a323457e40d7802e0afc0419173125a42241e0810115ce65c406b4101801e057c1cf8101004225b457485c90b8e2b74bba81c482034d8c06bca970389034e00b815f15f22c6c5a783e70f0e160c1cf89f9003a2b94a6990d716a1005e15f8083077a005a00ec2bf077a020a00bc017038a65c400e87ed0f3a057c56b83e73329005e00e87830b8e005a010cad715b61f141f389c6803b05dc0af801d0042522c57f8b5316422e345758365259217142e3995280432e340078177135e16b4aca81c507f60794005800d00125d7482581491ca1007615f8083003a0dec0bb82bf01060fec0f283bd2eb90076007879d02ee057c15f80830bde65c41c881c5003a5dc41fd89af310240640c087c1140a48c42d685bf270a4c2c2938e51269e05243728c5b1a860f8c57e401d801e65c40e285c702ee057ca458b5313462c8433990230e861d2c60b8b5917062cec00e86af02a6463ccad401d82ee0e6c0d7401791e2057c4ee8aee801f04042f48121001e00742ed8021002e24c44c889a502be25d4069896122e624b48448f4b12ae2522069c021003a005c4c8815f12ea003c2ed8931134a443c0cb40218042003c0ca801c8043003c00e833712f900764d083bb12ba25f200bc9cd001f003c31181210c22048c3ba861901ae267400b86950d4a3ce200bc0d30c22040420d964f1ee2099498d400f81a643044c281150202034c283977f0dd64304b56818b0242003c010801d002e26744c08985134a558495188bf2061045608080d30a0e5dfc743849f08361844b27931b022a1c7c90640d381a609cc4be43adb23a4932139c1233135065e090899c81af048c090800f0042007400b89a1133a1d2cab040d393220afc041818b059a034c35d899481a7034c15f861f0c22048c16686e10202107c20e8a13032d034e15f861f0c22048c16686e10316020c007801d01ae034c2e581210202106c26684f9133a26547fd898081af0b3415f861f0c22048c370801d001e035c0c589c1032f0afc041861f003a357414082731d81062e4d08123875a065c0c58121001e008400e8017134a2674ab089611322048c0af910f12e9048e4288935024226744be807920b21bacbbf81232b9d0eb60c583ad1d7e065c7a343adb1d204021d5c2770435065e0c58197038a0eac4d2899102be61ac4ba43ab832e0afc0418101001e187c010801d0c22005c2eb81f3285217fca7184fb0dc64dca0cbc18b024204040cb899124ea24d41d589a5133a25f44c0878307aa54ec49488cb0772020c1d6914512910eb6090899d30a65d3488b8994875704048c18501202d065e0c5800f0042007400b89a52ac2171c090899d121a25f20c5c00f0042007400b8197031655844c88a9711be222c4be8121133a14c420e83d12f62103c4ba837329fe2522169c3cd10021e5caa2418b82025ab4090818b2e921d0c3e3800f0042107400e8017132a2674ab089812d02261433e8f97292609fa0cbc9d504120f34bb8910d001e008400e80172ac225d44b098a51321062e2eb965682430484165818a8243062c080819709fe3a1c0908e32832f0eac169899103161f4c0cb8995130a629c54b88d911f20eb43c592010dd60fc6aba82c0875b065c80b81970316049476443ab92fa062c4d083c705830b0404142d3831604042848e8704df048430241978316040472587672df2142cc7886eb01be065c70189e1257625f44a48961134a26841f087bf0759065e0cb818b05a225f20cbc18b315226040c58e4b134a065c080818b1c9663c42f489910b062524a7a894512c22a044ba4197832e26440c58e4b31e20b4c4b041978316392c4d2418b831626440cb83ab020243042838981137226120c5c18b12fa0eec0cb8101083609bc7b789a084df09bc29b98a684df17bc0cb83ab04de0fc44a18a250aa20534bf1893687e30fc44c24627af6e020a1f8c00f002e008400e956104de0fc40078017032e0eac04d841b0c4e01cc2118ce68c4f065c4c083ab8202106cbcc42d38b0e0f84aea8c03125a1fcc37595cf01be43fc16c426f87e225220cbc3f1032e25220c8c14d0321065e49a819702920b4ca78897104de4d340c58935032e25f40a482d329e225c43b2989a85a7062c4be841b0a6e153cc53876b078a25c20cbc3f1020217a40078531083a005c0cb806b01361a4cccb85011322252c2c385f511ae20f40c9816b02de15e43c78974832f062c1f881010836003c010801d002e25f4169820703fa6264b27964502c655844c0897500e60d9c0b78cc1032e13ec4c242d387e2040420d800f0042007400b82d331325a84b2781632ac226146d3898085a7062c4be8101083610744c8894b0b0e17dc46b883d285a25d41d5898105a612121d5d0bb02d66212169c4f9075509be169818b87e2106c30f86110c4e0b3480b826f3132062c74b86df0a521a4cbb682570dcd09be15f83f1001e0084308816304de08dccc28611057e0b3430f86e1057e187c00e8273001e034c31382cd1e8e3b2404189a507d6350c0ec946e84df0b3430f82bf0c2209bc37086e684df0fc4007802102c6189c1668f470c32)) (q (ReplayFast.packedGroup 6 0x51aa7ddc2792869144e28980828e831d040414d7b84f235ea404c27910113e8613c993a954b09e45524f9784f2653a052c27901493e46c3780829f1f09e48054f8d84f2648a7c3c2792b613dfe13c982a9edf59fc04149f993f2020a4eec9dd0105271e4e380829ed709e4c5a4f61a496020a119c23301053d669ed808292ab25540414a839506020a4e0c9c101053d5680e80829e93524c0414f4784f241da78bc27928b93bf613c970e9d9309e4a704ebf84f25e02743c2792e8939fe13c97789cbb09e49f8495384f2254a728c2792d85392e13c93f89c4b5ac40414e2384f25b5a702c27929b9380680080829bf709e47c74de3a3fa020a6e5c2792a19066e13c819a93eb27d40414db384f24c72257c279095d09fe13c827e8ea709e43a94da784f2483a6d0c2792911367613c93ce9b2309e478b4d8184f25d1a632cc65010534c613c95d29a5b09e4b0048dd84f22372691c2792bf1255e4ab8082818b03140414d2184f24a5268dc27927092dee13c8b7a9a0309e498b4cfb84f2517a673c2791f8123be13c88ee998309e47e548319062020a365c6cb01051b263648082853b0a7404142298452020a11bc279046d0a6e14d8082853f0a7c04140d181a2020a147c28f01050a4e149808285230a44041426d84da020a064c0c90105089e113808285930b2404142c38586020a36ac6d501051b9613c86e481b709e406d46db8db6020a36cc6d9010508ae1158082846b08d404146e184f21b82065c0cb010532b694480828dbb1b740414121824232a6c208b4e82430e5c090467faffa17f22a4cfc30ba644d43b18e972e52323484087e300961f2c25e93af0cfe1522652c1832cf52b465688082991b34dc3b6952092d31d8cc678e96819f033c04140d7a28a2ada069cb4701ae2d4c06994b314ca175c4c98969169e1e0cac98ab703e63e62633c3672279316ebe580229893054c0114c29952e5d0c6a08b3f16525c4c58d4c2593421eda60dcb3f168219cc58b4c038bae1fa25e8c3170632153a5c8c3bd00ad2a8e1e08aa2970f33741408cb496c70a0c14683a51a6114c615f853096c3089c1be831e85bf05144d582de96bb063ca6f807695ab1a9c314400f801e63b2569c00f28252b4600794988cff003c33f4acf801e3dfa566c00f2f2d2b2e00795cc9593003cbc648e5801e2392563c00f1f192b1600791c29587003ccb74ac1801e568255fc00f25551d060078740954b003cbc74a81801e496253dc00f300929ce00791bc94a7003cbb7406d801e01b2061c00f018528fe007983c947b003cc974a17801e55ca509c00f25f9281600796ec93fb003cacb49f9801e3e824eec00f31bd275600798dc8d0b003c34249cd801e41b24e3c00f28412706007962a9373003c8b249af801e5e724d2c00f2e211b1600786c49343003c852499d801e5292044c00f0111265600790529323003c8c44989801e4dda03fc00f00fd261600790be9303003c9d64491801e12424bec00f14e525d6007966492e3003c929496d801e2e424b4c00f2f21259e00791308fd7003c3f54965801e5f3a343c00f0d0d258e0078d9092c3003c6c0495d801e3d224abc00f2bf5031600780c49297003c7c84949801e3daa4a2c00f2029250e00790449283003c654493f801e39fa49ec00f28f11f0600787c0926f003c8e94935801e40d2498c00f2765249600791ac9217003c8c948cd801e46aa464c00f20f101f6007807c918f003c81748bf801e4482450c00f124921c600790ee90a3003c84d4243801e090a39dc00f0e75210e007890a906b003c7ac4831801e3d52314c00f0c51008e0078022903f2284237480b8b9e594a3f7d0d3057e5aa23b3c6132da11cfe2b681b28dc70a346a9416185d236e44a781410dc6058238fc289051a348a373cfbb04351b8e6dc819d1bc51b4e7628dbf0a763ac235fcdb31c411a96a7b900e8d2b198c96f467d801e50d437086210d3655ca30cc6191a5a0a3473b461985121862311cdef04f6381a30fc2bf0516020a30cc2871ab9184615f96e28b03646c5144551801e475c8174531a6e6020a285c0251c59107e3c592cc883b1f8c1fdc6d301050e6e1fd839a8837007c006801b002a251caaf971f13310fee1db896c87cf1e5c10a821907fa060c1ae43e3a922020a1cfc72d0435035606a821a873725e415f8083077a25b21c8c6bb1d350e3e007869b0cbe464c31487350fc90dee3c3999c866f37e49c5905a8647182c53d42738b5650ea0f5c00f042e4fd20cbc2bf11b9065615f94dc83173ffcafe873f0fd10606c058ae28247057c15f876507265d8cca782591d4d048600789930eca1f8cb7a97cf167e160408a8b470b8e17d4469905f22ee45cc57c4115801e1f8cb7a85d72f4104061f3816f0f0a0dac8b9892910e20ce416a911115ca43cc3a1814902022c2cc9a83b901050406879874307ce05bc3c2836b22e624a4438833905aa4444572838f0645035e15f81230105034e00e8ae4802f04040f5817702be005c1cd80d7003a2bacbf380d281af07ac0bb82bf01060fec0f292312eba0b7c98b9462802f07ac06b815f15f6005c1cd97cc820307ac0bb9971106a0ba40f580d7057e020c00b80d316ae0f04bb88b5481af057c15f8083073e27e406b936329a607142bd85c70202048408a812387822d42090c3c1133d) (ReplayFast.packedGroup 6 0x178c28990190f063f0c80786eb1d5e249c494892b125a3e14433884d150e2aec5578ab320622ab2543cfc3202a2a1c65e9807145a288450f90311449406674a98e9202f0eec5aa501582da1634ba0919c8a2743f4289870a9d2b377cc3885730b46102c9ab82cf03f9377e28380b309e134860398423254a33aa65eca6b14a229a45338a5b14c22974a27995e8b47141c95d83bb0b4532e61e382c294271d0c5708adb21ea2b722d1c5070b4617f42d48e951f8661c40f690c124ea5ab410b8b59145a29a45a18b2d07be32e42798f730d4e2c7c51d8a1315d132e6860987103da29a493a8a2d0a0e3f0c0ec8cb9163e408403992fa9973141c2fe85a91bbe348416149efa38e27bc88345a387765ab45aa8b590b46610453445a38a0e536a0e1c5890f061efc2f185d10a5640c445e905f0b4623140e19250996f32f465b853b197130a66148b06a01f4f94279500b8dba1332051c0a300c2008a5f7c36115f52fb65f68bef0b852b5632c8ad49ec70eec55d4f4387be471a78bc36f06cb0d94576405d80ba42dc04d405d80b20172771cfb711a6212c45b923b0aa648e276ec0ef24e138fe9de8e1682470e840914e3587421eda662c1a5040d32962f68ca496df2c4452c8b0f32ee2c22185ce731bae0c2c79c40bd817a3d0a35fc6bf1c0d2d867248e7916a70aa471f4acd8bd25a524dcce3b1c0e0aa46fa49b188f228fa17bce711baa0bdc76e495d82aa008a34cc6eb1ef919d684495668bb3161cb8c438f940e1bb449588b72a5d0a5e54b8ae081ef5c9457540f18c56195433a407f8c961b82001c29700060b3c109838f0d3607bc2ee87c701ee1c1ca0686610cc61f940788cfb11de2dbc265807f042608b407ac97101ea008a265c3bd07722b621c7c003311632a414b40f181e23d8a14bc227052e0d8e37d968d077e2c3a14bcf9100050a16bca8a5915b20d8c57640c7818e2d2a07bc49509fe03dc00185dd0f8e43240de8b6080070b3c08080030dd6521cc8041ef8c963f72001c003059e04040f784ff01f24ac48fa86610e0a1a6c79786bb058107be3848f31026638ea063c3bb1611000e1678101136a07bc0018b4b16b22c3c06385d916861bbc1ef8151952e234c82f9834818f000c0f78b0f018e0ee406740c780060b3c5ac81010dde084c0638d5f05820a341408f3b052e3b0a063c709245638548fa96bb08ae3f744e34003936a000c160402f8c6a1a62001c3b903de2c240f78b110f8a00bc00181ef059e084c1608da7018e033478b40c795b20404848911d12ba2c344d88e9727b205946848dd51b7e0a14288900b0e3100be0f78b110f8a031c36e80cf1e9200bc3f140c783de054458680030bba0b3c109822d045e257427f80f9256212548fa80f70ae6031c74984ca818f125484c84ff01ee084c063838f13722d4c408495d8b0a2c4488e8b05254224ac49688b721122a5c2fa8b070b222574a978b00871f177410984ff01f24ac424a80f723220e3c265cacd16c105462ee82cf04261d947cb87e50f9604ee1cb89450f7500be2de85dd0fba1dc42688e351021000e2ee82cf0212127c26586dd019e38943f181010e123d2405987c925da1f2c71a923304ee204400c85370ee20b94c808d5f1dc6376c001813b005e0bcc0a844cb8bba3a1a0f7c2cf09961c240f78101320238ea265c1ef059e13fc07c849523ea03dc66293d71ec6132c2ba9510a01b2c843768b14a01723cc82f900b16122d345038b32a01723f484488f311622a5c5a28b31162e1bb4803c5f30b2254ba125c24b05b1116e22d8ffaa003185424b893e9ff726847cd4f63818e06f49d44e6b9b4e1322654c3b907822c3a614cb0d161e202c5884b618bda5154265c213004626e402684ca96a7084c45f877316dd23c65aa83bb16191fbe7588d5104fa39aa273c5352eca139c51f47898f121e341f6c90b10621fa2091c7b722da4c92080c0d701a6057c57c8b5302020714091801727a62ada091c0d7020207145a980d302be2be40918b5120c62d8455b412381ae034c0af8af9020207142e38b5307da2b9409188f1169d0fb606b80d316a60fb4532410181ae034c3f78ab7002e29940808ae516a60fb60af83ec8fdf035c069810115ca057c57c8b530bde5c6c6148a650fde2d442e590549853035c069815f15f23d8c5a9410196a6035c069815f15f217bc0808ab72e3663147b18a64820304045b0c0d701a62d445a9801714ca161c0af91b88203035c069801714ca161c0af8af902de2d4c0918b4f06d60404a1240d79616035c514896187720b02090cebb0ed614bc0c1996b001e50ac4b040d781ae04845b08ae506da0d841b78a6515f22d3c1e28b51056e533459f4b6196a60f7c09080d716a62d845a7951506e62d4453290d3167e171c4864b618242035c5a98b6115f20d9c53298c530d62cfa5b0c3bb22ee2d42090c0d716a60f7c5c98b4f081e2204444905f211230a48c08b5081af2d1c5a983bb16a22d8457c93a5076e035c572812114c92d861dd8b5116a632a45328b6101ad32a61c1917719512d861c1917728022d3a13cc27927bd020e5b080828dcf09e4373441984f210627eec2791fb919f613c867c8ecf09e43b34ad395a6020a17cc27905f12b265648082857f0afc0414fcbb26a020a7e3c279315909c613c8270807709e401d4fc184f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24b48448f631f023eb63848f309f030f341fe898515b63a545718aeb22f224b4844892b11f220b4228974315ba47d450c98430bed3d8e7b18adf09f25d0c56e4f6393662b742888b7d14313a56575840b0f8a3a5456f8f51125622dc28b80d71cfe146c2868a192d162b7228bccc90a2d3a562808e7f88164aec37d498587fa2bac20587c5079a117c4c28e7f15be3a540f68f0701ae66548bc86ef1e871e3c495919511f20d7c9fb4f078a0e3f0c0314e95b0e22bac20580d720a25a8457482c515b939fe57587c5177e3d4456e892b116e46d44da8a18930b0ff457587c5079a2b8c4c28adf0de63d44495892d116e42248034de38b2217ca4c2c40b15d60e6c6a088d320be54ec8bc8ae702020ee4b6d86fb07f60d7c4c287e322362b843a1890515b937469a88f509b432cf483d8b4a80b7174c02d40a3842a028a690c583229920ce306900084fb09f44194c2594a6309265cc2e91f012fbe1b78bee97232e4415f43858dae0e12610d44d07350d562e7835497c7609c9c4493d873624f2112c03904492b5610b8ad497af0e549fe411b808a046a5afd71707352af6c9882be9503368415f434386865022529d15107352926988839a93df086439c862893ab1f1cc6b93450f16452a4d2c5e913a925a615f8a52915b655495d47418db21d02366ca8100d9157ec80810080c7145c20690c1115a018c3668a6114ba251c52d8a5f0abe11245af8a6891830f7cae346cd80c622b428b840d11821b3458a83df2aae1e1cc498aee8d9b4abccbc86cc91831034031851721822c8ccbc8b1280c7430428392bb00c632e459640638a2e141c95d806319722c7a031d0c1081a145c283806312d261c4084840b00e626946758a4f302a49bc9df920d0e46403a456c517218222b42838063118225a65308a5d14b6108c415d8e71e3a02dcb3a882a918322b4283851721822304c208968934b01cc67582611ded25a65aa8b4116562c74b0295ac918322b42838517081a43044608abd1682348458e48c1a1822af459548ad915a145c20688c114b6308453348c18a2e4304c3a8b2b177e2c72456c517081a430458a8b311646297c59b842300e60dcc97789292a7520ae99a821a8a2f0eec28b46798f0e0d9ca734517a36214648c1840d0cf2145c41583df1e1920ae0ec8dc11b29145e59c81090a2e2aea33cd1b1081a042420583df0cf2017c0fe46798a324304228840d021243a42d48f732f064de403191b1230607647568d4d0e4a1c8c140968d1bc64c6a2b3d2bb0eca1cb43f1455f8afa108c86085e70bae4aecb0290511492141c3a187570ec243d42f188c10c2a1e3433c88a30abe2f8c2348a5f088e06ac5fb97c28abf157c5628a5e8abf230445688bd1162108c2e684a902165492206cb751056146450f8933218228842af840d1422159c51689692c0a29245128765084628640b28dd08acf2dd44158519143e1034508858b0a0e288c224855f0ace289429592d73126286a2b3cb751056146450f850714464304510855f0ba6616450d91fb32b910365ba882b0a0e288c28c8a1f0892157c860840d07320e3450c8a1b0ace0f145164567943e45144b48a15144a05cc2be8566881b2dd4499855f0cf2103451685d714921d5c3b085e2881b2dd44158519143e141c51190c11442157c3df83c514322f5c51291ed08463bbc20698c090572dd495d8cb914591fbe1dc82c28d9b624c579455f8abe1b3428f87ef1ec607c430247ef8a3e3f0c860860323065814c818f1c8d9b157c8608a21142a28ac499878313de28441b98e7f145a175c8c18a1f1d2a2894b0294390846286477786cd1056288c2838063134a31943f2873306321fba74ad183143e1e0c8608a212cbe20ac5114e7f93de28441b990c114421efc7a18a250ba63f0c8748507143e53a451149efa28a450c98f817703da28b42e983cd13de28922afc55f1cfe56fc1f081c10a3e3f0c7018a61218229743f6840b2d96460cb028a5b08461014783455f9cfe56fc50887c50372157c1db8a1919f2430451090d331d22894b188a229cff2dd45154b7fa306405a5bac3b90591292684087e322721f244c845e39322166e48587e68acf159c2cd859907e5159e2f187870ace2dfa519cb75149203bc5194df1881632a26efd0f1167136160b1832480bb12542ea805c9ad719ac87d4cf9877628b265ec06900452a1e1dd8b1e8c6702a472545a39b72253c0b28141293514f6c40839a81475d9405144f38e963eb21faccf90fae33ca0e1c1c307ea597c031850730e207b40b28ad903ea37521fac1f330e1070e28391f10386018c283826f9f862c1a0e1c5a309e6018c0e1826f209e2c32137c4f300c62c0c27980632d5a2c442798063143a13cc0318aab0a6e070c2d184f304de018c28396ad01ca0fd45868b01084645c42038d851e06561c21f41c389e663a40318b0f09e609bc03196ad1622287455587bf0f061d2c29b8d6b0afe41f46f8929f117a167c2b1853d1606070c21091691601168e28384f303fa1812279c50709e5144e399861889e70afc6738e7f08b2467c279426f8a0e1c9480785fd015a16a431940638a26141c2d180ad04de03fc03192a92ea909be289850704dd144e2898ce70a0e13cea0684f28a2763a4b56851307762d62289d6ad0b460f4474a8ddf08a2111cc74850704d2) (q (ReplayFast.packedGroup 6 0x1f40bf842d07760ee4b2c884b1f6e2ba41af88f911a6021c0658ae72c9a295421b8ae1152e2b8c2eb8c650fce58f45e68ae4819710b47db88d31096219c4238f85037203940bf934721be3e443758ae115ba0aec2958a970b9a0ec457187af18ca032c56f408780fa008420583ff244a476c573407d8042021c03e8ae515d62a9ca8183e1284d021e092802115c601f45728aeb154e2864b9a8adf010e061c35796e5016e5fe20c3c07d15ca2bac0108ded154d021e0108aa7024a2864575808715d201f4572906b15b9049603e8ae515d61bbc575808715d21efc571807d15ca008455383e10fe624ac47c812514aa3fa49268adc824b2bac0438ae90f7e008455383e127821fca043cae300fa2b945758021154e021c56f9735308a2862043c07d15ca00845538aeb010e587450c40cb8bae0e6c2a481152cae52d4509408795c6142495d407d95d60084553807d170a2b8a03ec021154e4304206851700fa2b7456d98e90ab62b7a03ec40d0a2e2b6c8608add00422a9c08483e115d2493c56f81c30a0e3f0c57092151055008603e8ae3010e2b9c2c2969300422b940658ad70816061c57591731252232cb1a87430249061e065808715ce489456b87852d2601f4571802115ca0e6c8c584912ebe060673e87430fc60ee41fd4087ad2601f4571802115ca032c56b839b081637cc5708a9711a6417c8b9818115d501f603e80868303635c092c4cb0839021e50c812503022b8c0658ad707ae0084572839b010e2bacb4683fb09221f8c570874331ae15ecc718ae6810f0604571802115ca061c56e86d5010d061e0658ad703022b8c2e489388303032c56b83d703025a32092ca1901962b5c1eb812515c606041e38ae88303008457280cb15ae460c8a28adb13be2952092c12515ba28640658ad707ae0084572839b078e5d0c4368ae911be037c074888b15be5ec46fc840f15ce29541af8ac50d1e1bdc8fc9766824b008457290c115c60f1c574918b0da22bac043c0cb15ae45cc49690890f8a0084572839b20b65d0c6a08a9714aa2b7456d89fd15c100860658ad700422954043952715c5021e0438adf24ea286401080cb14aa2b5c092850115b64abc4ef929d15d60f34aee8ae6824b102c1428a551dee098c130958519d601cc56d4087810e2b744da802114aa032c56b8a19010e2b742ea8df91f7222044438adb116220b447c850d0fed021e0108a5501962b5c03e8a1913b62bac0438cbf15d1021e0bf85d70fce1abc64b407d94625a4a010c177024a28640f4802115c6060493a8fe915d22b7c56e958b0d721bc42e880df0e32077c47981b70f86359a010c02115d605fc0bb8125143207a4833839b010e2b7c0c380f9146e235446c81df27ae2b6c7c288f90b5a16ec2df807d052e2b043758add09ee230c22c8149140a1aac5704087824a28640108aeb0bbe05dc0f4906701962b5c1eb839b0de20e3c04a8897230e0d7c0a4868715ba17244e88559152e48ec57085850a5e021c8ec8ae71fce1e2c51f4559891e234c43788b123fe158c2ac91028d0f02541cd8511009e2b842bd85c7152e305c46a866b1f0a5a221c7c6f115b60a5c47988fd116242246f1937e852f1c3cc2a93fe8043049450c80cb15ae47cc4969089030e008456f412581962b5c14b8ae3024a2bacb95947123e62df42e285c90b0624ac56f8add15b620b447c95d0824b032c56b83d7052e2b8c0928ae708165a349a3838f0dd62b7c074927109963e4456e438f87360d5e1d09347229e245437f88c6852f032c56b81ed052e2bac815968c852f47cc49588b711f20a5c56f837b24aa334c56e42978dde5a8456e924d20a22ba20c3c17703d249d451b835715c500863768ad722e624b484487c5073626cc54b8add15c2013c0108adb0b220e3a092d22530a103de37787091e29032eb928125081603dc57280cb1432061c5718aeb2ab62b9c0c1878f052e081ca8b94f722f22df44968adf211246ec1abcd4115b5061e57583d501ee2b9409280cb14320a5c0c185ed03da295474a86ef1cfe2b6ccca8fd30f1e3c54645969515bd04960928aeb237e5a32092c3d103060a5c0f280df246203dc57291790dde24ac497886711160af411c97052c15032e07b8ae5052e060c1cd840b2e4a2bac1ea87c5030e1f0483481e103ca16fc06f80f907722b7c065977315ba049437d86dd099d061eb928aeb01ee2b9414b818303e207a45718a550b0e1f141ea91790dde5eb4496919515ce42241af878f1a8248ec54b835715b62b747a68ae081ef03dc14b818715c6145c860840d15b64c7c0848a5500c64adc03998c8830f061c56f8b7d16ea28620c3c2970d0e2bac4c2818715c5261698f8f068d0f05fc37e92e6830f0f7c1678a190d0e2b6c2f782970306102c0848d4111a6417c4c280df030e54ecbeb8ae6930b2b6cb6d8583149e13f416195f715b91a1e0c1839b07be1a1a14bc18307360f341fe8aeb130a2b6c74a8ae31ec60a5c56f86879dce3b544969089152e2b8429795bd17161e4c55f868722d13b563e287f10fe61e043758ed4852f0f341fe898515b63a545718aeb0f8a3d444969089052e0ff457587c5079a261456d8e9515c61bcc4d98add1ec60e6c2978ca52d1a321e2159093190e44dc3ae84970c513d8e1e683fd130a2b6c74a8ae315d61f1408091790dde) (ReplayFast.packedGroup 6 0x5f441ff954518812096299852f0ad215ac3918add0cd226443ba473f80fe14bc12e88113331109617f829d07cb04ac658407f85fe095c12a852f0a6a012418984250ad615b412a829d1a5a0c44123835904b216ec2dc85330ad249fc095807f0cd22a946548413234a1ffc1f28c8a80ff0a7467d85b90b4e1a6c39187e500fd109639f816286270bfc14e831316e90f1e2dd85b7078d0c4e1238259053a15a42b5895b28210bfe297853505fe109418943c7816a230a189c2ff0a5e097440883c7062666621e3c825078e0a6c6ce860d0506234463443c7904a14bc12e881104aa169c1e385b905fe1f9c9f743c78b4e16dc26885b90fd20f1c15f8ba70ab201f45728b951711209617f852f04ba204429a882528e60c4c7df48939ca20a6a412c52f0a6a1096024831102cd0bfe6538247084a224c412828f18d22a2c17f8c3a951701242978535063a059a17fc28f18d214bc12e8811187a00cc25182fe904b10942b5856d04aa0d642db85a70a5e0974408889309a216e46008c05180e33ec19587e9051a14bc12e8811181630c45e1842317810bfe856882510260bfc017442584ae224c5f6828f18d230ec44985b70b4e14bc12e881109a22fb41478c6904aa65442b5856d06b22fcc2128c3317ee063c63a4425851e31a415f82550a5e097440884a3044e0964212979515152fce2d399510b6e14bc12e881109a2314461e442598ea2fcc63c846508492fb612a99510ad615b41ac85bb0b7216dc2d38c01180a301c1958a57051a2ffc0c78bec980f0a346034c05851a3012600c28d1801224e4ed8c6911260a0c14d49db853601141098247014e340412b88c285ff1f5c61b425d84ba1f4c4ed852f266a1944299856905fe51b412c8257189a12242878cb1044e1df49f68ca692b7503433442ff93b60afc12e87d30a5e194429985690ad651b412b8259272a256c3ba82ff0fae329a17fcc11051a328a12ec25904ba15a412b848884bb0bfc12e852f13b61944299856b181a1ee43ba4c0d8a5e276c99a84bd0b7244ba12ec9db0a5e4cd432885b90ad2096c18c825d09125cfc25e912e85ff095460682590ad61edc62f85b90b4e1fa46078c7f193e32bc3d182ff044e2eb2607c9db0a5e4cd46268c6d18d2095c9ca8c0e98db276c29793350b6e169c14a84cf0a1e1434658815f1695317e2b4852f28da276a606d163181931362b485112c3d30364ed85b90a5e15a42b5856d0b4e30346268da71ff251b496e82470fd231ec637943d06b231f462f4c4d8a5e15a4a36828f189a31ba606cc7f0b72169c35787e913b615ac2b68c711b4e3fe496e8257048e4e541ac828d182230146068c6d180131f61958bc898e30a3c9f48c68884b301c2128c7498db0cac3d18bc8981f0a0c1408c0e98a3128c52e4c4d875231a261ec3a918d9224e1d48c6e884b00cc2518893084930ee1d48c04986f0ea46384c318fae30421e3c5b90b4e1fa41e3947318620a3460843c78a5e2d0c1e38b06986351cc1468bff0a76302a60bc25b0f712e9e5d38c3705fa31f25d3c2ff061230c25bacc690502304a4edc2590ad2095c24342318a5e08c40268049045a2dd40e289db0a5e113c299856b0ade1dea5bac22d0092095461f8c2b157f0bf415d486d90da011414a8d1b18d2305412382a7187921b655f886d16e92afe55f8295004a31325bac27518d12b8613a8ae0905720ac7218287174d20ae1408ba68df72dd420986fb057e20ac0cb82811eba3ab43258753048e3b0c1598e809433395c50c4bcd96aa2bf41b58a688df70b3437d4ba397462baa37dcb7508260afc37d8db3032e20ac69c8d5f055a35325d3cd3304f6349237dc2bf0c96065c41586fa8a27144c5964b799cbe39ec3d18e7296ef1054b7a4b75832e0afc4158b6696d7617c68b4b67b0be3472571c7fd29f12b86634827b18b92b7e3cc95430cd12b762b596f095b734c47354ad782ba152a560c3271b72156255fcc4d051230ea553cd0f057d2a161e08b7894ab3be41334a4b9f761a6c96f84951b95290e73282871a9528d65bb8a4b146922662328e8b005a22621bac32d06ea08ea509c13f02c528160128e1293fb51bc15f49db988a30ac29d8c5093a3095c24549b59bfe09ec6f447a18f422aea4c2cde9051238b2461c56d0ad214d465e4897912e0a0c1448e44912f3ad413d8e6c90fb35541408eb490db09ec61d407b905601ec15f886d0e3e1054145486d857e065c7ae482b857e0b2c3994513817628b2124c5e70a5e174c37b407b859601ea104c6191c0a155a03dc2cd0f3a0afc28986e51cba20ac0f984130412092433596331f1e612c08281010abe21b45108a151446641403d486db346366a124c2bf0a261ccc16687af2c0609223d7c7af057d092615f851306be1cccc7082bf11ba0922415c2bf0a260b3482886e48a27144c15f455b8bae156a3fbcc1d051a0a0475142d1857e086c16887328e3f1c7c6a382871cb11f061418d5c8f5f092437dcedb1a71092612482be8def339c6c0887d1ca91a1e07280e916cd178e2f1828304f639922f1ce4305123aaa2adcd810fcd156616682ba871f53dc2bc42bb80fa2b6214bc6150c3a178a0e1ca8514862dac5d38bac830f04243994125a1821cca065c48f07ba03bc77181cb2d36158cb4740878d5e3df203ec9611432008455380e507a2))) (q (ReplayFast.packedGroup 6 0x25240fd86630076099a152c2bf281a3e82137c6fb25fe0afc010826f03f6104c3998801100a3f0410d87cd10a225246a1893117b2198c15295ab183a16041c88512854b1ccc3fb985d146633f41528cfe84df0afc7cc86050b561ffc06a82bf281a1beca37411b836a2814c308c1c81ab04b439940218f16008406a826f02360afc4a18fc7073a0b44a9c89410cfa104c10d825ba6321cca08dc11b01aa096c20893450dfe1c0446482ff05e60aea17fc11b01aa1e2c2e98dc30eb224c2179c78b04b6046c17983a107160b4406a8411268a1bfc38088c92eae645a179c78b04de0b4406a825b08224d1437f811b0e02232417f9581296a17aca9c87b9126227bcb9f866b0d2662e483083110c0a0bcc2bc844705760bb47638f41065648341e28b2c86570bb40a48b01160646a458343118f1603541378411268a096ca9c811b0dfe1c0446482ff2b025cfc4f782d1159a0bcc71f82ba85e70c440ce82ed05750b4612a856e84b709bc08d80d500421e2c2f58cb1072610449a28323291e0b442eb90510a924aec3b295811f221b24568897d04b6148c4a297690742514415d83110aa241941798c2f060a315a179c2f305e230b2168c02101aa09bc2089345291e0c8c80d8cb102361e2c2f5842503421384c61832b03ae0f1c2d385d50ba60b442bc97f50efa54d47c98227240e086a270c39307fe07f41c5966b22e205ec128941a884b4364302877d141e0e5c9e144118f161f343e7817f128a6452195c32b02360354010878b0bd6406c9a281d703a60c8ca479349000229dc8b1973f0f622b5498a831f24fe086a1e3c26f03fa008408d80d50f1617ac34987b9072e57740bf831103a64d14191948f14ee1df48eb85d311410e4e132993886571e2cb4c988c862733e450e425f84be305a188d5dd03ae07f217fc78b1c8e046c06a8021296a1a743ab899485a300842d590c32689096e12d87b11f224d1c3ab8831266a148c330848684df5114010826f308a1a72137d58104de18140fd811b05a20bfc18c836285ff1814095861905810b463c5826f0bfa16ac9a28605025607ecc03811b01aa1ee448a82590582086c6c8871f0d4e2324142426f80421e2c09681330a123e642d59345291e0c8c13787b915aa096410d426f8236008428481331f3216ac9a2948f21b20c8c1cb877c8463123c07792d483ff22dc270411ba29e098c77640d58042084c10b839b02363dc49ad869d0436035409594808237046c1cd935b25fe5f5206ac2170426003400d869d01a9046e1cd935b0042267c4c9821704260034309878b12be25fc08d94450d3a1104c0f89830436262c35c8423025a3c6208dc97f07364d6c4cf878b12660e6c3ce92d9072e2d7c4c581890b9e15f420d8c212b9222f2010c02103fe09bc4ea8a2d13c22c3c08d823084df24ccbbd899e823700843c589d5023628b428f986d2dc217f2118c39b13aa5a320ffc7d300421e2c03f8e0330da278430097d50b5659c40ff811b8702233203fc3bb07820afc50e40218042102c45697d502365a32010c02100fe07fe1df855880ff00843e9807f25fe5f5408dc397119901fe08490c100fe046c15f86fb072660647e3873324d22924466411b8f16046c9a288050b5618045cc83fe82371be437a87230e4a4304776811b269501fe03f81090f165cdc9ab81fc80ff01fcaee402180420e6caee89d5161e01fe20997368043008403f90c10ace07fc1cc89252696084c10b89ed0e520b420ffcb0f07262d7c466402182121e2c8c18519239243a482091b10b56406c9a284110df21bd49ab81fd2022008411881ff161d08c6bea88c883ff15645768a5927ce09ba010d0e90b5604248d8878b2082406c20891c919924d1437c86f526ae07f4808835f0b8a460c1dd8743133e29a457e8b43119205bc968802082370c64464801b001a085c06a407fa1821e2c2e98dc3303e47dc1cd8684804b1e3c1c6817b0b8e15ec54b88d51f0a480ca8d853e800314bc00081c504ae046c14d807f04aa16e42d3802532a233ec3f48ca8804b0004297811b004a04ac512829b04b2011405b8255042615ac2b681ff050631a412380a7292e230c06f81a1021e0d6c658882d21821ee446c8aa105b231fc4398bea83ff046c93f825900fe000412a852f04ba20446478c7b19362fe461a8465031e2a62012c11b053601fc65389db0049046e12e852f102201fc00085b70b4e1344592825d0a5e20449d0407f80fe1cb464c407f80fe0a7408d932b1961046e0ff825700fe084c2d785690ad615b4123822d04624f7408d83c7216626ea118ccb1053907fe03f829d0c9608dc1188cb10237169c994407f853a000412a852f0ad615b408d807f18fe34b467d8259048e0c446578c9f18c60d6463987a306562f1208dc2550ad615ba03fc25504ae654435780010a5e09745508c3903fe2a7454d8a9914ca19cc88a400184aa0bfc12b807f053a0c4c0228259048e046c21282cb059a09fc00041ffa72e31fa000c56b0f721bec151849f32a2192c297825d102216dc2b484f10e7e07bc384977103fe31146158bf1187e3054625818f14da000239fc5330a5e15a42b58669154a1dd4ccc411b853a192c12e85b70ad2130c096811b0e5a1d4c6e3442586260bfc325824704b2095414e82130b7615ac2b6873f11de0d64412842510da) (q (ReplayFast.packedGroup 6 0xafc39981c516f62b9c3a585131ab900ee01d807b0bde0b3406986d70d8a193c32587e30c8a0afc6d38f7f0c1a182c8d08f712e661c0c7d581c5029a2b9c3a58b9b0a722ec20a6ca9f029a36a201dc07b0bde0b3406986d70d8a193c32587e30c8a0afc6d38f7f0c1a182c16581f303f20714279873323423dc4381803b038513ce15f86c51efe07140fc81f300f617bc16680d30dae193c32587e30c8a369c306860b0596095c20a87d123423dc438181c39f5629345d481c3153e1d443a78be6838713cc0e147d18fc61f4443f8bad148243dc5cf487f943263823e8c7e307921d3c3fb90131f550f261e48b548daf1b14327860f0c1a0e6c4ce46c590fe22445bb887f0c8e1becb4f839b0c16183c36286d72e6622440b288a12a1e07140f98f7100f617bc069860d05960afc38294b503861f443a58ba31e7d228620a889190fe4c6437d47d183862ebc5208ba50fa22da243fc60d057e09e430c82be90fb1f1c87098f507361244658487387722c32436c87d051a3a22430cd1115f1217653887e290b70964c2d46c58d8a1bea213c3a12fba109a412c4f1177224c209dc6c71f2e1d9409d481d99d63c0c2328f0890131d743b6862890034cd48d988108ff724740ad462f84ee1c2ca32438f871e0d72013c62f004d1f3e2c390aa8137004c00585351362026a3d8cd551aa61c446ab47a19f1640123b9c5870b0a299a3b3c38d22d918ce000863285f3004c29693d6829f00b4232805510b63432071c2c105960e5c17c8ca881c3053c07180e124251d663878fac8e7f13ec02e8cea8cf7321c215867b2ded1cee44597b08e5319cc2c48a948e4b14bc991471f83722aaa0adc15b12b90d0e1a193668da721c4403434b8696500a1b2cbef06ca2c3235ec55915c91a9e2068a2e8cef10acbcc402788ca195401386768d0b081c9b9467d88ca3caa058c02301623ea2163c76d0eba0b1c3144601874257c22f1cf490dba4bb22d7c5d72be204543ab8ad08b033fbcbe9456f9ee2468427d8fc326bd159e6d1877b2f0e514a2a8c3cd2e725512298cc8319121c44642451f89861b92270c5cf2485134675d96eb2d5e086a25cc69b10e112d63a1841c875718341d54425921620d43f3403f807e62da208c737127a0b1c3bd43c7943a02ec581439d9ce20a1c6ac432b86fe0c8213cc2790aad0c4678982831d590a9643887fe84df3624c7042499dfe0a346a441fbaa561de208dc6a11eb903c6521828d0512349206dc6af253102fe430887f10ba22442328e8b0d7a03c2013c46511ce23a4448881d1d1602ec01340a78c0a04ac399407b80f61054a5140a5814e036a03dc2bf004207ec3c887950f2e01ec37d82a323e212f446e80a50f5e191c2ea8213198233ec4a9883524ee341a052c07b03f61beca5a879521824afc2ea8f9900423dc4b9982cb0f2e1e4497f8a532e920294325841300d9029615f8ea719720f040e1407b80f60b2c0fd87970f2a15cc2b5857725fe0afc01085eb017e35ec3998809014a5ccc86085d51ee247c4122803b1eb612d439d864f04cd02fe01082bf03f61e4403d80bf2b021e5c10d8cc104de43642098d4316c63a6a05fc55b1c0a0924137407b817e0b2c0fd87970f2215cc2b592ff057e00842f58ea719722d9408d8ce71a021bdc7f5940d09ee17540f3807b1465046e15f821b0bc61ccc2099318817f046c2ea8f9908260afc08d85d50bd607ec2b58a530dee4bfc16594b51ee243043ca82a5064648b42df80a5017e13446a18a0110221dcc60e83a514f1046e08d82bf05961ccc2098fc1004209643fb985d18390a960368803045e05fa08dc1fb057e0b2c39987970f2215cc97f802121b2105c7cc8605266a2b8c2d482cd04b2095c24393310a4613dcac38d012266058c08d426fabc61dd4c98864f043507ee13782a503f642cc37d8310854b09bc3068abd054a0cac400817f045e155c15f411b82360afa195c26f08260a94188c60d157a14c217fc39105063af2152c2bf11ba09bc32586470df65a7c2ea86d72e664bfc01082a50df60afc2f58e2309722b8405280430b8658b40bf42a58df61754860826f0dae192c306860b057e2a9c20988050e0e13ec525426f857e09bc00d800d003e084c10b839b14920b2c152973321820bfc3b38a8102c50bfe1098217057e35ec10d42a5857e1becc88821a84df0b3415f826f0bae570487286fb11ba104c91e84c3054a3472179ca6d14210a96c2f82be84df09bc2ea82a5100a104c7cc42a5857e0bcc12b826f1ee21754b9982a505fe4bfc0108fb506561f343fd83111262105c6ce81fb17b2392c1ce8fc3097e27a21cec2bf10221dd40e28ea9073a28cc65b8aa3078e358c0c78d7e878f2a8c1419128873b0e4414186d287233e7c199cf3d0f463cd2195c26f05e60afc00085d5054a0bfc2f58801082642cc15f863313f90c46010826f1ee20bcc15f82ff06225b942ea9733054a4bfc2de85c10ff621443aa92ed017e350c33086630a2a44044088da71f3a02d43b9894b183a0caca558e9b20062f22195c32b1422297c52b8a512daa296a195c32b07221e82195caf906d60a3419943119ee220143ff841325da436440842f3854a0afc17f82f304350bfe3708fdd0f9e1ffa179c26f1ee21754b9982a5057e0bcc20985ff0986155a179c2bf1002201420b87cd10a2) (ReplayFast.packedGroup 6 0x7c29a803d0bce20cc15f90c10dba56040a0821b019e071417c81fd06761b74ac082bf2182086c06880c906fa3d641998ca512e90cee86080d702ca0aec108826104c65a8c1db8a1d14b22c345888b0106762c1217cc14105f1117608682bf007a430436e95810282086c0678401319a07f417cc153034e0846384855f1cb60aea09ec6dd2b020afc20183b2821b1b7410d80cf05f200f4ac082bf0282117201ecf91027e050429a801f0dba086c06480cf057e177429885ed10661344161813d0282007c0a480b702021f9c3f187bd0e6e1d0c32293d72462037c1e68401042201ac127826104ca00f43c087990e0a20244ba82bb1cb663e4086882720be1fc45a688fb168908463f1852d047624dc108452d86fa428c15d423b8fc60404133823b047e0aec382852d2941191608081410c8a081c0a9815505761deca508641245614b672d87111ce60bec77d44d1827e007c29a86dd0436033c0a085310bda20cc09e82bf277213446628645040e054c15d89451972099c33288c689a305049dc813f003e14d42f68833027a004c36e821b01a2032406782bf0bba4f5c918852d083e100424a838b128a00f411f824f127e231cc1884d1214d14c615f820308bb10141d943599396058a1a9c70901ae005430d961316be5f8422e879b08025cc42bc8b6d0a610cce3b8833302f62d7c4a543338eca035c11d83590f3225d44cc8353079a268ca2c897e8477085411f897484233d6c128865b06b1053e3a1877111f62d0203bc6311fd900b615f8259048e0954013824904761fdc1468cf31e423cd47488333005a119402a8cfb113201dc6ec80bb103208440a78ee1065233023fbcd511aba356c65a8d2f0c6a119401680550caa206a11dc2bf0fee0a346a88d5b196a34bc02a80bf1a3a08ec2098d4c8fef33cc199818f19f63762013c2bf0df6127c46e8b871a723ac47528e810d4e3a2c02a8027111e22647ea836b1a191f466a882811d611a9e75e82811ab51a6686082cd0d4e5ab43e891832b02287c3578a211266288c2488a730d322892353c6a714391f4667c82cd14391f3e0a487ce8f834b4c9db474f806248d2381c7272fe5198e3318fbd3226086a370c45f24651b5e32089ee80ff01fc51687c7144e28441db807d21c2289436b8bbb14291b5e3e3840b040e289c1dc8f4914422844c1489d914351b1e5148cf9081a28bc01090c1144228441b383291266102c3f59183092258141d199191ddd1b160f6905119f11aee1db82ba84f739c413d8eb88d5b1a1c760828d1a711a1e14087c08d0329f44b64645834e081a30fc13324c1168e2328ebc866733cc7908f351aba3a4419980268b374cbc6a04581a116059a2b3c13326e514e6ba88b1c8a3f127c44c44f38406381a05ec031017912be5818b0d171e2c1a227d8d912624772212cdd91bb61c446eb43c98dba1f8a1aac6170c1e242c65642379f465d4c20741c58716053442a85ae8337364c0d08e2e829b0e2cb6e411b8716147a07bc03b099500f6061803d04cd034e32381c280770b2c069931900760afc39986fb0c3d00ee06980f720a2436401d844f04b254c207bc0d320a2034c86c81c5003a01ec57386bd057e2ba457586bb06aa202c1af999e81e317542ff40d383f2034c2e9814d02364aec07b86fb097a152c72980f1057e3dfc0cd8f5c829b0afc0698f7f218203c4212411b857e034c7bf803b01e2046c07bc0d3057e3dfc30c80f181a607e416582bf1c46160439940d383f207cc01d807b05960afc2f781c502ca03c46d382370c220b3406982592b0e159c42d80f70792278c2af97af0df605347d540f781e207e40b2803b057e159c42d8413046e367403d85ef059a034c227800b1b4e07cc165839b09e612bc7b8898920e20b946e484fb148a14e407b456780760afc07882591b3a0b342278da70b36175c27999470fba159a2cdd5310ef1159e840803b057e03c46ce82cd09e6369c2eb99470d8e113c11b800b001207cc1cd85e723e212cc28f87252981147eaf888c689e7175c227803b057e0e6c37d87e303ce57c42b343c980f600ec15f844f1b3a3f7412c8e150efa216c3fb83c915cd03c615f807b059607e401d81c502ca10540788ac109e6166c399851f1f2a3f9402394b50abe278a28fc2bf059607e401d8165082a03c456084f30b361ccc2ea85570a3e17f22cdc6190237046c37044f3882a07e407885a302ca2b0420981f300760afc1cd87e3210212bc48584f311ba0afc415853996ca1e645e944f381e21f8c13cc2a30df503c607884f304f2647c95d427981e213cc15f82cb0e6617543f387cb04f113ce15f82cb0e66175471181f30076179c3be973f0e6e17f4ad180a9037d109637d861883cf175c2cd40f1857e03c437d821b0ab60afc505993081e303c46d182bf32621eba078d0c10baa105420981f902ca07cc01d807b05960afca5a842504a21a0438484f305da0d4c07888dd16ca20aa078c10501e2079c3438a4689e700ec15f839b0e7227bcb8688350f96125c2ad86ac884b0e6ca9887b91f2e1e3421241c38d421b8201dc2bf0d8a3dfc01d81c303f205920e1c2bf0d8a3dfc01d844f009259cc09e82570366059201dc07b0bde0b3406986d70d8a193c3258645057e3dfc30582cb00760714399844f0fa1053615f81c50fc605343a783c8829b)))) (q (q (ReplayFast.packedGroup 6 0x5a6cd1816883df084c0f787091c2a632c41a4195802e105c0f981f90076179c15f81951bf6388c39985d50c66083454081630546005c20b803b15023dc403d810103e607e415f92bd0e1210947cf855f19ee366c0c782f2841b005c03d81010fc20d1cca094b5146a2fa46cd4197928a268471a415f851a3c8202bc255048e0afc016826905021a1c5c387d10d4e34bc6a48d090df601540c7851e804f0fac1f48a84803b0a0c7624017857e09ac00b8197048e3a0401382bf0d5a011413f8d7905620c442099372802f065c0ca861105560afca0682690002084c00e802732621bdc02b822d045e0b3412b86150b8a00b43f08249137e2d445a5815f15fa5ae455d8017179a5cac50b8b58832f009c10482be804f1bec15f8027032e1f845a582ab02be0b2c1068f5d04ae2e1c121872d097a07bc5a887d1054e2e5c59c82bf04d61bc476142a79eba2c7c12c84650d4d090e75c82811ab1083626184c71c4609ecab2992d0c65009e5c886fb057e090c123825704b208346d387ab04d6009a121c2bf0df6090646e80d6841b0afc2ee8e87041908ee2ee890b04221d7c3f24211921620d4897420d81ae095c12382590422104c1208ead1722102c1748ea51d7a3a0466e8655065a015411d820c848309ac15f423b90be0dd443c912906ee0c7410ec7a31d89084606b82bf048e08b46fa8e0705020a9c68e827f1ae1059e20a8622821b2c343398b00805f043401740a3872a6342017c147043600bc1f280a2828f00bc3688556827b1254b3e410d805e04347ae40d7805e3d7406b802f021b130c13d40d78aae00ba051cdeb005d010ea7789aa805f1b743f183e31f22028c01e821b01a20324067849f0fa6010c017856f074e010c15f8e491b7e3b0431b88cf10b2204c36083a50d2e3a747618219021a1c0c51e84f28087373c7338ead00863c4a051c6dd1f22028c860821b0fc615bc7b8803d2fa64d7c15f80d7093e1c2410d87d3027a051c1088167084a09441548dbc842339dc3888e7304a22d4a0b3c043055e3664c9e82a91d21051e73c8f3b0086376a09ec1671d85028e01e86dd0436033c15f849f0fa6028c1038e071b5e37bc0218e3881470afc7c886dd08020b0c2ee87e70f960e2405182510692093c11d40a3807a0afc7c886dd08020e24524821b005e0b0c08087e307c617743f380a3010209945649171028e0aec208922b084a0c145b040a394921f2413381b5267e21544a481a1267100be36e8f91007a127c3e9802f0e121c9c086402f8dba086c09e84bf007a0344067849f0fa6084401782af0552086c120821d16c2028c6ba421daf0a0872120ce910146366210ec93b11da3f145ad402f897e1b7424f87d31e4639e479d8ddb0c0e00ba108cec30dba086c25f803d093e1f4c0b3ce491b7e3ac476088cf0c6a1a5c891413d8dba00f424f87d3021b3ae47388f2f0086375207fca2b16ae2c7457d92af14cd010eaaa88ce807b1b7410d803d021a010c1cd8ac901a2059c3b180ff1959010e161810d0dba0afc021821b007a084415d80d102ce3fbc1cd8ac9019225c40678081076e0afc15d838507361b742ee8a1d161a0874585813d31fa2c443f387e315a651640078fdf2ed22c0209ec2bf161a1f1c21b8cad06ca2bb43a1875d0f0a58ec09e8e7d120e2c142c888b12161087615f8b0884230e6c564805101a23fbc0b380c903da1fec06897590bba07b42ff92b5218217b4064839b12e20e148d98ef9097e5a840c4826107121b74ac082bf2182035c24f87090802090c200959f321a338478288991e1d0436021803d0dba086c086821d04220902121c3d10abe3c52120cac9019203444b8914506b2058c19083552fd6277498382e0843b1b7408695812182010c2f6803d0436034406782bf04321884312821114a60d643b8876502ee07b48d996a1043a0d4a108c31b07910436021803d0dba086c08683c8833b23ec583413d81fa24c4ae1410d8ee21d0c0a480d1019204f400a810d131d04f62ee86dd0fce1f2c2dc80d106b205dc18d85ed159225d404082412856099a021c6dd00861f8a07fc7cb0b66059c7f7838502f2116c48540438dba086c01e80ff008603441ac819d02ce0afc067820301921fec1c4824d0279067636e821b01a200f41ac80ff15920afc067804304060c6c48e413d84060ffc35f40ff8dba086c021803d131e0e6c00a814901a2032407f815d07921d0c086c8fb2ac103fe06886dd06b21f8a021c2bf21821b74ac0803d0436033c2ee840501fe0414086804303fa06740d381a5027a062c108413d8f921f2c2dc86dd2b0243042f380d1019204f47ac8f610eca090c7b893a714a904f610c8e9f159258842b98184808704343e487cb0dba560415f8405043600f406880c90bba17fc25f813d0432062c1868fff1d3e2b2412195210ca658840218265266104f636e821b0bba00f42ff84bf021a1f2c068813d043a0e6c0b38fef058e160210ec6dd2b020afc86091b304360344064837d06663d62086c6dd0436032406880cf1ea903fe15f80cf21821b74ac0840501925d8406884fb092a4684b508d2703fa38549158189034e06940868cad1dca3f7c9198fff29860ba422f8f7316da03fc5fa8c5900a20872086c7cb0ade090c1708321129e0aea01ec6dd043600f4086856f0fc5043622e810d027e) (q (ReplayFast.packedGroup 6 0x2d0c92a85c722922ce48b1857908ae0a2a070c189026e054ccc981951a0a1d0c03588fb01c2044215ec1d92f4e2392145c2e1142d09e6a64828b06c201f2120c017079e0ca40c08583048209e4145835f06ce0a145328765141a1eec357866b22290a2e00b87c7079e0edc15d87650fca171487685f484f329a41b396da84830f3c1198a6906ce5b6c0c0423385e60a0a0c0c35304820af40c0879d077609e20c0cb1d06a62a1c1a982bd12fe0c742488b1705162ab48df8aef06d21e148c58b130b9a08cc1db86bd0fd6060458c4385a27610721a3c28307fa0e0449a428b84662c6c18e835305162c641a383d3070a287c52d95e10be246bc58a8b1f1b6a2c721c2c017070a0d1c14581c1063a0d4c4bf8203163e0b345468b1c870b0d1c1a9828b163209043e98a1f1b5a09e21a3c3bd06a60a2c58c831d2316245c58a80cb16250a2e00b81c1063a08cc1a983471c0625fc6688a5b162e0eec68a828a868f1a6418e96ad162a43041a98347163e15745894347802e0d4c34c831d2d5a2c5407396911096219c0e087c710d63194375858e863b090459042bd84662c6a145c6bd0fd62c7a125c743180508ce1458b1906a608cc57783d731d62c741258a8684670d1c556828b163209041a98b2107fa0ef48ed8b1d046662bc52d423386a60a2c1a38aad04822c841de87c725ce1bac1fe91db163a2c64ba888d310c61c3c18e87010dfe060c3cb897f071253bc7e6823907a20ee415e8ce501be25d41198842868f005c1d88a1f05162c641a981c104060d1c58e824b163e5c744698fb701ca503c1ee8bfd2b322bbc0358f6714b50d1e14583b1143e36b458c428b85160d4c1208b2100422c741d88a1f2caa039457783e5163e1f1c2eb95c12c7a1abc37592c72d210a2e556835304822c840108b1d07a20f9458f9749237e1d0c8a28aef31c6163452d424b86a60904590824b155a628c57780211632437c58b8a9711be339444594c91bf2296a125c24106a62c840108b1921be2c5c0e08a9711a63edcc79917719c909061de83850482414458c4241848245f41458189049509061a985ef068e2c7458d835304820ef2145c3e906a617bc1a383bd12fe2c7452d8b1b12ce0a2a1f4c35307d2296c5568ce506a617bc1a38b1d07aa1f144bf870f077a0e1486997a707321d9458b932d2b3a171c2bd874528862bbc3c089cd06390fa65c2835287cb0eec1a943c9802e10021deca8706a50e463b2811594a604521c2c353077a0d1c58e839107760ee46728b1f070a189c58d43bd87220d4c0f681f7155a287c9d28aef0776339458f917728022c721d8c96106a50ebe8be974287230d4c6728a5b07222c741a987c520b62bbc8bb8a86872361041a943858f8a0e140f681f7155a433450f438596320e1486993fb162d0e16672835281ef1d9407b43778eca0e5c08a437593821b741acc9310a450d4e00b8b00868f0d4c58c8347163e0f548f583b70b8e01f48698b1686a7610452d434793ce2c6219dc3df07f10cce1ef8b9284f325fc58f8b21163a0ee413c432daf4a591a18ecb1516360cb4469831d1642235443183bb163e4c0400b86eb0f8e0ff43cb897f03062c541dc8ce514720df4113832306b63b3c1e88239089e27e415c802f162e0ec41d7963116250cb658c8a87163614e454b8b1712fe17b458a98a3164240343e289b316260484672431da0be281a188c01719610bfe00b820685f3005c51595791422434c35d42f38772189a170c78b0dfe1c0446487b4859b249414142cb82de20fa057c755015d0afe00b8b0e8563005c58542a791921eea151c2a705450abe7df976a854f0c1c1828ddc854739ec1848dba85170edc2ac42838ab20e6c13f83bd04f109fe00b836284f30feccc4425b844e57fa120c3b9076e189c2ac420d87be1bbc20791951112164c9b641f982f605d417141f3802e2c0a0f7c3272116429a0e1c1331a1d06560ba8153036105a600b86ba82cf005c2024079802e07040b396bd02d2005c0808079145e161416c88df11165a1457f88d31f6e2a345ac83d101ca59349c981cb14d616542b2941727c22c820b4c0170382059e160820280ab015444c4105802e084c10b802e803f1f1c10c800d003e084c1cd899929921d948708d8481a71bfc380897480f7005c1ff40578dce0b02016c90506124d4a013cf930435005e1658017082a00b401382bf11ba3814145403b9b0209d48978732805b009c00b8167057d005e00b8027057e155c15f8e05005a005e01382bf0df601ec00b803b2e66430408280570d42034c0e1994d064e5a7c75441058df6009c12082be80f709e400b4057804e1eba016c2bf004e186200ec3911f3e00743d182fe804f005c0138413005a096c15f402d802e009c209802d00f60b3415f90d904b2095c40080010bce175437b803b045a1ab41178f6b2e66284c02b402d804e104c86c880104ae0414134802c820b009c20986fb13f901ee013841320a1009e15f80171722179c01d807b082e08bc116800104b2095c166824702020654013940d11ba1bdc3f0855b0baa17ec28987b0804f065400b841703e60afc0138105296a1bec3564027832a0afc356801700f6105c0f982bf0df607bca5a8169004e362c3f08a3482d3005ca5a841703e601ec01d821304762b7c0fc81691b1507e600b807b2eb5) (ReplayFast.packedGroup 6 0x90659c8dc109b6277c03580a314d106361dd8003003e060486c83cf03e207b451689df14d104361df82be81c32a4c583409b802e550404d401f803e021e001801719520b0a00fc0170006060404380c50776031c5a88673003e2bf498086eb2aa2350204dcaed06d62962043c01700060afc1e0808705822872043c0170302000c15f8087018e0ac42c1917511b223e446988b10b965f541b183bf078217ac0849255029e038443a810d0aea15cc2b484592882090404d87d717060634586409b8302000c15f858322ea235482685cb0f861f6c357809a8483060415882bf0b0607cc29497ef075906361cb849a821b441427a40e1802e1bac37f87012c4e1c6c586866b072e0a9a04dc0170302000c15f858322ea234c4589255029e089c46f882f11ae463446a8f850b9625dc4bd8573088e116422b818d08da11a4335810d08420e5c34487b710a21dac3ad88c9160e45244988397092a042411388752562585c133971504da3fac47580e10135063600b857500d601cc52c83951ef206c40a4819c810f0ac400182bf0f86060404386af002e063415f4087802e0ac400182bf0f860604043818d818e0d8c2e58de11706235446c8b0d209a23e43c5839709361f6a043c017010e000c0c680c7002e000c15f80f9143a037c0c08de111be20bca948a59002e25e400182bf0b960ac435c81f303020d8c3eb8241161a4c04b5a9022848305dc07d80fd01f21e2cc3f8689011a110c01182bd09ce09cc403418d802e021c07c8311143a037c00182bf03024f5406383631bc2089c46f821b105e432a043c01701be000c15f82b10302053c3bf88b111a63784063402f802e6514ca1402d872a118a00fc7850481000e00b802d0f8e0604808800317c6176c870801f0576244c1db801715da0ac458682d70ce63b7a001c017005a021c3e9818d005e000c13582df03e509ae0c0849f2c0a14a41418f1c831b005c3e39011005a021c0c0879d04d609c4339886118362d1c1b4828b2c0a2ca42118d41120a4d4c77788d30e860ee41c18149072a21bc7e582d503190a2e3e3912f07721b72138c79d003e06042c483b91f22581478f889b29ae24448448271164e5d7c2f942718846350459e426b805a1e7400f87c70bd606041588673051644bc36e827104d63af2145c1812c0a07cc78f828388462c1a00fc7c710aa5972001c0170f8e1f4c0178087161a4d1401686eb00060a0c00f80f905821f1c9a286ff0e02231cc5989af1f8e3e5cbc388250c9603547ae4003802e1f1c2f58f91000609c406b4283802e053c0c0960503e614844db95ad17c1021e00b8021010e2c345188017010e0a0c016818105ba0a2c1c382df99623e4216ec01712f10a2e00b8a1d228a32c458397492b02191c7c889c112621d7c00b8a5916062c2c8238ad88507005cba495810c8e00b43e390e121b23f0cb94839b03e221f41ba4087802e5d24ac086470e8600b43e38181018a021c141887d21b23f0cb948f91138207c41ac4283802e46fc0168021018a64348a285d715120a0c35d852b2e9256043e3802d004203142eb8a89228a46fc2f581810b1255043a1828b0ce6218453287852c6a05bc483891121e2210459a82cb24ea1b1a145cc9f1df663fc1878ebd07523b7a141c181167e2bd460d8a61194232744e798530892289493a8b30810f0e6c4c9810513064384b40898a805b1f1c0c0802d0c0631941dc80172b021abcba487430f8e3194043918b078e2c1c7268b02805b005c3e9802d005e2c34bf18282805b00b4043c7c721c20e6c248402d851646fc8c581812ebe021c0168b0715ea0ee43c2836913a61072043c28b237e462c0f98af107721e141b48384805b00b41dc84b5120900b600b8087005a0aea043c01712f20b7437586f90dea1bf44ba814f010e1f8a16ec01712f229cc16dd8790fc50a2e00b87ef161109061b48ba084670dccc10418daa822994c108af8829f005c582413780e619cc38d88fd11ee210445288cb24da2f5458385d30319038e84e8662818b0eec017c181005e03145aa8b49237e451457d8a6701c628c451540e3ae921d0c165883b077255dc7c28f910ee22cac87a8b40818b06040108b4b31460f4457b80c5144e277c1458a62818b038c0b4402f818a2d540b48181237e0f443e385eb026e0ee4113802e826f26648c5849116562d04482874310b900be00b8afb0302160c5a781371a822cac46988d52db600bc4588f8506be0d9c1388a67058232b48698a2b029e2d0492a81490b8e452459b82df22c63b9209bc5c90b0617d446f888b11aa3e146fc918514ce0d7c8698a931681031600b85ef03021e2c09b82410466267c5348afd07a2060c1fe83471a825b6c46f835f06da20bc97894ef05760ee411e822705ba0b6c179831d016e5fec0628a2c863b08fc1fe81810436271cb4c82c1049e5694294864910390bce56180090c5d08ce00b81810b062f8cc51934704662bd452b8af9321a1bac2e397b92db619ac1af93f325d109060c4841b04820a2ea64816884830b340bb878b16a22bf46a0989d07fa0e344698a2d1162495459c968d31de3f3404688e5108504de3c58241026e0a0c166919b133d04de00b824102ee0f3c194878b0302160c2f58279133e2d446a096db11a623541af836111623e1415d83b93142089c9148689145a))) (q (q (ReplayFast.packedGroup 6 0x1ac05b966b0e32052435796e516561aac9bd8b4081db0014131826531a203ae1418a2b1572039400286051f62036e0d08d9481a702640c040c5a2f2005c0318b3702ee4eac00280c50bae17fc83981812d422cac0438999124e3e144c082bb01a62d04aca95f30ff605541c488e52e61034e355830921e903160318b37000a5a845958283010e2d3c5ab86ef16aa07344fd4087800a018cc388b36800b2d240318b370506266c4cb83d105b2021c55c83b92aee0edc0628b410af62a5c3cf88d311ae2bec7db918d085a4844a6c90491456037c07580ed14ce158c0b88e2502722cac0c0842326a611a40148004818b0a0c1e890d30bb2299a043c017010e2d3c5a48063166e21cc0628b5722f224b484497431a822a5c595818116821b74bf640c5802e0a0c5a4957710e60f440318b371332000c3e38451018a235446f88d91f0a222c47c840f06be034c59585c901b64c047ec8afb13b2089c53381770132434c0ca9161011a2d0447280230af64524567956d28323a7a06dc087169e018c59b89990dd61c0437f871912ea489a069c7c7172e034c65640c5ae863d245954087802e21cc1614063850613540318087169205b45a780c501b505b61ee80ef0de20cf40e589ad2d36158c2cf968e818b0a0c0438b4900c6032c595918b202d021e1418063010e03145a78519218206049c88b2a818b021c03180c51656143416540c582da28ac03180c52c4905b604380630a360b2a043c06309aa021c06dd40516ae022e4fb85a10115021e141806307ba03bc06d8b4f010e601c533816d2b3206344258181116e3dc4ac48b2a81b7036c375828300c60f7407790c1165651d445d884f2b32299cc03842d1455036e06d8b4f05061bc403183dd01de066a06dc06301de43045958fc3091e2d042e681ff03021124a9284230afa22cc45a88a9231a129c06d846683ff43a42d587ff17ca021e03180ef03821354b83406389aa0a0c55c8063280a1bc40018b4f16fe135455c8063280a000c3788b4f010e1bac4cc82bd16aa29cc3488730810f2d2414180630de22d3c55c84d5280a000c375851d0a1e28ac59580e911c65d0c46988df116220bc91c84d700d6405c141899914e61f1c9118491237e1f8c3ff83cd16822bec3a18577081e23ec1b3835f029206c453340639572018c0ff8087068e2d3a043c08716920c74288824116550c76141870f05b22d2426a8a2b0a4a17745be84d9063a2d5a1a3c087169214742878a2b06a62caa0ffc063050613540ff8b4f1f5a405c5a4834716560904515835381d249c2120c24105810d1e2ee84d9063b402435795c083ff07fc16c828313323cc41dc95770df21bd44ba841c85e70f4414142d996aa0af61dd828283ff0a0c55c8063010e2d245ab83df23a22cac15e81ff30690af64cc85cb0b8e2d5433d8b4083ff24b4844828316922d5c8e88b2b0bda266454b85f516821dcc057c04f0939021e5a48283030200b42c18b5707be374469d82d880c70a0c55c8087015e07fc0168b571f86536c03141ffa1822cac8c18b55236207c451580e90c720b0a057c0af03e21354c47977d000502be5a785ed09aa0a0c51580e9057a22ec458831d105e23cc057802d03fd02be2ea80e909aa402438d9983021e1abc335806b016e12249c09361015e15d42b49348857b28ac074923f28ea0af20ffc2830e122d5c1ef819b83363c2a043c08705e628ac074923f28ea06042868b2a810f2ae41a38519010e43040ff8180868f22dc49588b111e60a0c55c8b4f05e628ac18e850d030200b42248b57118240244fd87bd0d5e44bc5aa431d94562d3c59580e92b162d5445b892b116223cc80486af2b0265ea179c2831572146c28a8181005a07fe5958bbf16ad022e07789f7112a30242ce884b0ac207fa02bcf7b1f86015c08e966e80af11440458485009a011c2178435276216a42eb93791da6015a16fc9750fc50b5e27c8e32815f175428684891b264d8405742cb96e2060202ec4fb0212060402e96f2857b2cac153cf7103010a2e00190e90b564042141c017161909c63fc8e33025a3472136c49504d74de40c04241aaea26f4ba1418d8f821b3a062c8bb109e10b200fc22706c5000e00b81810006007c010802d010e2c2c5878b0d0ce6031452c818d160a5acc3788a1d2a8e165c0f88b0315da60fc4d38253178e523c19198fb0eea3ca20c6c017005a031452c801f030249d450e8073031a1cfc581418d802e00b40438b0b030228740628a5900062c3c00f8021161a19cc35c96c10e3a2c1c47088f6818b005c0168003161e021c585801f00422c340c085890ce625e40bb81ed2c722bb43c280c5160a5a849d58b030d725b048ab8b0706be1fec8d140c5802e5acc3788a1d2a8e64da016c3bb005a031400f800303022bf4b1c8a69031a5c2c516418d831a2d441e89852831b0ff4b569301263e2ce43758fd314d100b60c080c50b12007c0018785077606345a1852b005a07c40f68a2d14d24a740b782cb16a220e4b568dde805b005c00183bb031a2d0c062878506d20f3c0c0801f06c609045a8867321a224244878f85114609ac516985314d2585459c96a1005a2cb2135c1810ce62d0c295878524ea2ce42f084490e52273cb5290208483005c001836319520eec0c68b43079e007c0c090c12d5a2cb412082c90d31) (ReplayFast.packedGroup 6 0x5d24ac087c7144243843b7875f079a1d0c35789c1144a24c42bf8a232b1e641450a98e3237e286a13cc0210009092e3d286af049505c633586732e7a060203fc07f02e104861419199145d01fe141816904f201fc5138121144a28bc17c986327f6104a17cc07f0506289c0908a250b8e28bc486800484f301fc1418a21144e0484512857b0b8e28bc3e283d5152e1d148f588d311ae286c002905f231a1d943f987f10ac209e40c08d210cd662f213cc3810f1e01fc8209920824309e4155807f050628bc1ea8a2721a6176c5088587024228842e4874523d6286c00281830f1e65ac8fd8e9708e63e6a090c07f0506434c5088279055628bc3e283d512660be4469905f250a45cc002812114350be67a58a2684f301fc1418a2f144e28549e89507298e17244698a2514420be44068d41030101fe03f828304f2080c50a8933144e107416680051b6253948c587c7143658f451086fd0196288a20eca2704f2080c50a8413083a06046a088d31f6e107c8478a1a883f0604bd48d4111ae463446588d51f0a234c7db80051b6219cc3e38437144a171c20f807d06fe118c8248a2107721594c4b8cac883f0dbcb4b441d883a505c50d441da9ca00141dd879f145a437c512427982e21f1c8088a1b00fe05c4513841d0506437ca828278883b0a0c50d841992b2001220bc73b11bd01fe03f8282882b560435797490e863e942078781110e480447c86eb0e31104e2038a2888231d0c0a482d51f95102e1cb8004880f258415842c9ab025d2432390e50972488a104cb5107760ac2093c1270ba207ca092c5e70cfd029e053812504120b0a053c1250a0e029c164886d05850b26b2085d702aa0a3a053c4072182141c05382c8880f430439996410bae007a202c1ed0bfd005e00b84ae8807005c38f4401802e310a1b2c01706c90ffe00b8550878f005c1e343e9802e643a15dc01705750f9600b8b6e87a7005c78b43bd802e132a1d8c0173265031e00b80c6850b005c14243a9802e10621d1c017083d0e1e00b94ae85a7005c1694383802e0e0a1c2c01732e50dd600b996686d7005c9ec4363802e4472150c01705410d6600b992486a7005cc7d4347802e643219ec01713190cb600b97d483eb005c0fa431d802e3da2189c01729890c2600b90b885e7005cbec42eb802e5cc216cc0172ce1080e00b82028403005c10041fd802e07f2102c01704090b2e00b83a2857b005c5844297802e2bb2141c017143909be00b897a8483005c4bb421d802e2aaa103c017080507fe00b8c28824b1cac00b96ad0a0e4304092958503023f0cb3a8723201e18140d098fd1039079e00b98fc824b04940f382c2803f005c00f41e784ae1c8c283900f1fee3d720e6c01714b1066e3c1874b0b9e049e3df9523258904962838125024e1812092c125053d06365ee8f3282e3005c1894155802e32a209cd8e1050209bc10e86a6803b005c002801d19f635a4342411d8a5e097440841178bae0a5c13b40ff802e4f6410381651a0503b61cf8d2881d7005c0f98423120a1d0c3f186af07f60f1c25540db802e2c42062c0950301012600b8e17009237bc17d82ba8093005c55f8017073636bc7b68e530092008c0a08e0d05d60aea043c22706fa0c9a031c48b030101762d485bd0fcd015e46387e4800b0a0c0318b37000a021c02b96ad1e0e2d5a02dc797030646ea02bc0571456021c533800500c62cdc179805b1ee2017202dc28300c62cdc002808714ce015c51580c51572016c280917f1ef60764786405b8506018c59b8005010e299c5a780571456031455c85e90302000c0398b5701fe1bbc0c180db00b633ac6718bfb19ee17ec0e98b8b2cd1016e1418063166e00140438a67169e015c5158b2b018a2ae40018b570302016c5a0926f01d656b202dc6ef03025e4c02d81490f024884494892b251620b447c927b2ff503ae00b80050506015c5158b4f16560604043981500c62cdc53380c51572000c07f818316ae1bbc5a0948d084632447918b8b1962095c70040db9656021c53380051c664364b038b41291a51da062c01703820f7407281fd2d7e45fc039818080af005c1418b4f010e299c0028063166e49d42848ab907ba031406d948100ae263206dd1b31eee2e5c08b80df023a1bacb7295992b0a1abc425866b0e29031600b8063166e00140c085091f862d040628b2b08463c74b0288f0818b018c59b94b50009021e0028063166e5cbc0028063166e0a0c51580c50a0e5ab40438b5703da0f7c55c80e501b63c32062c063166e00140758501169e28ac06280ed027103160028ab9000607b40628b56827328ac5a780eb027205540d08063166e0014280818109f62cac86c8e091681055600b8b4f027203940e0800500c62cdc27d8b2b184e05541ff8063166e0a0c0bd8797159a0eec9008b5482ab005c0728c2703822d3c0028063166e26645ab84070dde5e940bd8b8b1b3623cc382922b249a1a6c0f38b5482730a0c07283dd1b160a0c1ee8063166e13a478a86ef16ae488c80b40ed82aa0a0a075c28300c62cdc00280ed2e7a04e40168ab9145603ac0aac35f0712560c0b98afa82732d3c141800516ae0f7c377813916aa1efca6d919506be03aa09cc2831456018c59b8b57169e1bbc00280ed2e7a06042eb85ff03da2ae4b1497a530720cb457d88bd11e6)) (q (ReplayFast.packedGroup 6 0x5dc9d583d1081e5a341af81b3035e5e7c0478c48804b0afc14580af16b2009457e8093157607a40f6803d16962df459c809516a247cca38972b1256160c2e285c9105a23e4a7e4095815e2d640128afd21d60a2c0498abb03da2d2c15f80af16b2009457e81e9007a60b40028b7d16722a5cba18d4116862cb433b818081270094057968716b1017e0fb803c804b0a2c012803d03ee2d2c0578b59057e07a45c28aba804b017c14580af16b200940f68abb0f1e0e3483e88f30125009601281811696350446c88f900be1e3c145838d015e2d64049c7b926ae19ac85a8b5080bf0a2c0578b59057e001402f8abb03da556c5a5405f80be00f40578b59000a1e0c049930f1671024e15f80af16b2017c0e08203000a00940c080a731222d4202fc005015e2d6415f828b02f607dc0f48b4b1576236c1f0840f06de024c15d8f79298e2d0a012c28b02f602bc5ac82bf133e017c55d83e1004a00143c180cb007a07dc04a8b4b11b6103c1af836f05763d940ca8f7916862a5c82c88d30dd6417c7ba89e51671032e15f80af00be2aec5ac828b0212080c28b8b512e6a2ce42808f7b0712013e0d08fb0804b0afc0578b5900be2aec145817b0f1e009401e82030a2e2d44b9a8b3908a2140409240258f1e017c55d828b02f60afc4cf81f7169600945a1804f2b7a2cb40658b38804b054415d828b03ee2d2c04a805f157602bc5ac82bf20b20094377842109422d420a8c28b03ee2d2c04a838d00be2aec0578b59057e267c4e48f65032a2d0c82c86eb0de63dd459c405f859a1e3c02f86eb051607b45a581e9007a05ec0578b59057e0f7c5be8b392b7a05445a142cd80be1bac14581ed169602bc5ac82bf000a0f7c1998eaf06de24b415d952d21124bd202fc28b03da2d2c16680050b0a02bc5ac878303d200f415f83df16fa0ccc59c836f172e0aec02f952d2ebe26a45a842cd851607b45a581e9007a05ec0578b59057e1e3c166831523762df459c431585760a2c0f68b4b015e2d6415f852f06762d0a166c28b03da2d2c0f4803d02f602bc5ac82bf133e63bc7b28b7d167211448dd88e52c3102be14582cd157602bc57e82bf005a1fbc16cc79702f617ac980811f202207442d585b900b64d22166c2bf12c20b3400282bf07ba07040578afd051600f4101842d108e212c7c2882d10ce23e4b46837f05b22d441dc82272a922ce40b88315296a2cb218ac28b02f64bcca5f871d00d6128c25294cb1ef205245a1857f0a7d0b6614582bf014e430459c82d916590b3615f80210382258410140af85160afc0578b4b03ee07b4010803d15760976b2a8004815f17bc2f5828b057e267c1ff8109040600b412e8b51059a0014bd8888921122a5cba18b43015e2cb212ec2bf0bde0ffc0848203005a0a2c0bb83d731d6001412e8b391b821bc426c88e30e36103c335835f06c2401404c82bb0e861dac0d896ff1685097615f83d731d600143c5828b0bde0424101802d02ee56f48dd8b4304ba0fe454b857b0b8e0aec46a83991f0a603c8a4831522c10ffe15f828b133e00f40f48abb29ca00141668b5102da2ce493181811a82234c7db908e85170afc534828b15fa0f5c1ff951f16950ffe1458afd14d210341458afd004200143c28a690b1a0ffc15f83d702de0d9c89e97b11a6a3e9416a888505761d0c41e962f1f95103615f8b59203e2d4405390c1081a2ce41bd8b2c87ff0ee415f428b85160bfc18ec961057d0a2e15f828b00420014534837307a20c7455d996906fa5a32145c28b16a229a415f8b590f8a0f54bd686ef22f23d0c002428b857e029c8608b39165a0a2c5ac85170f8a0f54c60818085170a2c55d831d8382080453482bf2106213c497911906e6001401098933216040216cc48f0382380c01e80e72d22212c45b92392a4a137422381810dd643a403a85ab29fe0b6418e8802878f0ffc53740ff8f6e45b47a2403b85860f1c25c87650ab21d8c167868f00761ab430c8d8104ae095467d905d0d1a03fa01dce510076155a1e3c4b509721b4436183fb0eca15641cd8763059e2b1407fc3c3078e03fa25ac3fb096a09d4396827a89731f8c1fd86d1059e1ccc3f183fb10b61cb41ce44b5afc61eaa257c0df2bed12aea0e8cd4863f0e5c18f44a78c3a188430a83bd106209fa24ec399036512466748f18890f2074031446d80f62012234c5850afe2cf222ec1090621116e39683108387070c69440f5837a3f9c07a4115890e060207bc0f702290646a24903d0321113e03d831d018510be0bb841e884b0e6c1cc8a52883f4f5c62d441d9ada042c68943b588ca060217cc023045a26aa141c2f30af1072603581c7ab0a0602042c085030106e614e84cc824314d451f407fa63643d40c0407d88a2060201ec28305f228bc1ea807f0d32104c1dd83b7145a01f420e9177000a1e0c01e8a150d8a28441b98120807b0be4517807f076e01f41dd8a2d083a45dc002953b125a2134494918d124e21ec3c183b90f8a0f5434c84130372420c50890d306fe2894295857f038e07242b18227083e5b4c3a180871eb20b541da8269007a28845e785cd2dde288cb2d8180883f05c4c82441d85f228bc50d841d274a285220ec07f05f21b145088a2f14360d9c3c383d50d32048420942f9926601fc34c8413004200141dd83b9076e28b47c8807d0592) (ReplayFast.packedGroup 6 0x402a8d81005a1cb43f3402d9b02339c01f8055008a1fa496d864f005a369c02687711fad00b612c80cb04ae02940168181051a1242022c001059e00fc12b8ceb1b0209643688ff71f1a035201fc001059e015474381470e6603b2000c311000202ec01f80a710d900fe00080bb0acd000605d800101ae096401f8001062202ec06b82570a22122c2628242807f0c440c0803f017600040828407008a04ec00286730d4e647c7954045817601fc000403f8176000406b825704b21eac6d3803f0302024c02280bb0002035c12b82551a5a06d4024403f8176000406b82591a6200fc2888310808b04cc1884001877a039c11680e70c965e1c000805505563f3c6918e5d1216011412b80bf015e3e34073864b04aa096402a8d231cba242c12b848b23ce579428d80eb0fca03c467d943303f903c60e881d3108503ae02a8f98815f095407b800504b202ec05781810882024c2918407026619cc68c40bf81ce192c12c80550002348c72e890b008a095c05d80af017e06042908441012502fe02a80e70002348c72e864b1216011405d80af017e149405294831f0e0bfc5b540bf81ce192c12a8259048e5e1c000805505563f3c6918e5d121636cc12b80bf0032055c0dd813f028a4cd41e3844f28660e1205fc0e70c9609641239787000201547e78d231cba242c0228257017603d407580ab017e122c09a94831f0e0802075cd2301ce095c12c98d501ce01540008d231cba192c4858045017602fa022c04505563d1a073c0bb1eba647c13d40d5807a02940168181021632ea066c56d2f75032e3718f24815f02bc05dcd8100aa23743f340af862201540578119025a02ec0828495019a035c09e8adb045e08ea05dc311015e04b475f81190bd2015477e8ec901760004022802324323d1c9a087cb0f8e115c38240bb815e0c44096812b136902be18880af04b2070a057cf5d0622090c0988505030204cc27f88370955024e049802d0502336a049cd5305023aca03fc25901ad015603f80b70126186404980af00fe175c2ed85dd266a095c14680cb026600f417f80bb04b2091c0c48f351d22057c02a8cf2819701fc1468e39012702bc049872d02620c42049c07f050e02bc05b80931eba33647fb8d75021600f40998e6281270964325807f0fbe02bc05b85dd0e5a53b404940bf82662d9a049c255012502be03f80b70bba02bc1ce82430c96091c7fb87532d0502bea67807e814b09644e8407f8bba01fc2ed80a503024d9406a8f1d015e09ec12c82570cfa33aa057c2751e5e56dc144894d1ce1029e095850a814b01fc2ee87330bb60b3c0968129014a111424582590c7e53b413d40a58e6604a4096812b014a122c12c8984814b1ccc0969335008e029444b407f84e200f403f85d70bb617742e285a9160e07cc15e8a970af6235446c88a911f2029c15880af25020fa4afb40af80fe16a42e285dd0bae09c415e85db160e15ec54b88d51152236447c80a7056203ac0c040a7857a07cc01e870f2aea12b4375848f029e12bcad4407f8bba09c4399807f08b63562049c85b0272001203fc5dd04e21ccc30c82710bba1ccc2ed933504aa095c1238259196a0f0c15d85dd0e6635446ad8d5d141a09246978005017e19541b494ac805b353c6598d5309160ed2012c2bf0fde00945a8807f167200b45488b58805b00940498abb30522bf40538005057e024c55d802d00fe2ce45a8831d007a00946e086f12f62220447188b1169651d4b6240a7857e024c55d802d00fe2ce418e803d004a00845a5982915fa37041eb88e32a3e103c534835f02ee5f9a049c07f16722d4415f8093004205b45a54093800a01fc59c82bf063a00f40498afd07ba039c01282bf246e2204413840f02220d7c1b9806b26fa29a2049c2bf07b248dcaf0888116965a1413c407f80fe00f40538093015e2d2a049c025057e49d40108092815f029c03f803d015e2aec06581811a82234c7db80f1264e2bf2078c2bf01e2420c53440f1804a554a065c505019502be01282bf005a03e451b8f7702ee060c59680af14d1032e0128e32814f01fc01e8b51004a2d640538b4b075e2cb427f8e32814f2d645a886ef00fe00f401292750a122aec07897a5165a23cc1f8409395765cec002407f814e2d640498b4b16a2009415f83df031e01fc57e962901962aea03fc2bf07be45ec440882711e6103c85a866b06be01fc0bd818314d22aecc1c8bb7039101fe8bd88f3117a01fc13f418f800a51640a8d17f030101fe01296a1165a511c5a190b50cd645b43a1876900fd032e5ac82bf004a0ca480f91f314d224ac497817705d620b444580df2f621fd400240a781262d2c01282bf014e2aec8bf802c814f008400282bf004a5954b2680e515fa29a40bd842d2cb2212c1af882d204e06ca04ac5010301024e04981811a82234c7db8095000610b455d409596a2024c0c08d4111a6417cc854093804a0b5c22882bf133e2cb40498a69012a2d64053835f06ce0dcc1b68afd000a0aec3cb980f0d261a24cb587430eb62d0c47d89310292063c9758a7b261236aa053d74311be222c15f80a7081d02be4ec8afc814f0f4415f409594d2161c5a882bf066e2bf4106837330920012049cb2d2e86237c417888b11a63edc15f802501262aeca0792f317be2bf4035835f26f9024e01282bf133e))))) (q (q (q (ReplayFast.packedGroup 6 0x1172238c11507b200fa22fc4bd3251116e20385bd0621115e1dd81f2861b18fc320830c845b08b4080430d9c721f5c71e4141828206a418696c688ab01f401e828881330a2c04c818088a724c4277445183060ff40f282490265113e0c183fd307e13a40f24443866615e2220c841114a3b3221fc5cf260910f664680ba886b433c2a6443381a6045203dc5d705925d24ac0805b0e02139403d939b29fd10c686081008857010402584ea884b19ac097868f1a82631c080441daa123fcc3a1907b0049105e16c87e28827160c48284230e8611bc3358766881b056cb3544078002033c19b44018c9a0a521ffc0d3306108de11b840f0aaa248a1fdc07d05150e0e1618100856304ac2ff4209825e01f40c0413f8496152a09ac1812ad20a22080c1010562104c1048b47027e04d453282493052549c57c413587060ac40808135000a53241f34135827e05dc080820907f60ff4980879720225c9435187cd31de04ec09a823f0e0d0fee1048b4705622be41db86bd077600948698b3f082e2a5a104c2b1027e0824532914507cd08260808021000a1634158813f07a208248df974931ca2be21f8c73d05c50fb60358114827f0ac409f83e787760092084c10909a50f8e084992a87b30424ca442bf82120afa17fc1090a49040e084810284070424101424982120bfa0fec10903f900f6124803c812f025c01e40c5818a00f2067c0cf00790f1e28a803c8787142401e4133826600f2096c12d007907c60f8803c85830b0401e40f981f200f20f4c1e900790b3e167803c876b174497c4283a9d60a0a170c39905c10c0600085ae832f10940cb4035860200d2108c0010e8104160828210875f1774ca343ab8b9247321cec62110650b4e1698a6e870b00047ac436785b235da016c04700590d56000835486870d0c998410d876e043208cc00102310d76a75840086b700042f143598002402a19ec00112a90cee6f98548866f0b6496d43338002255a18ec00110610c5600083e286230b6489742f180020552175c0010dc90b9600086c885b3000436e42d780020fea166c0010db10afe22f85268543117c21e429588be110a146c45f087d060624481808517120c0c04289890a0602143c43303010a0627c818084f7140c0c0427588f60602138c47d0301092e2158180849314140c0424388f2060211dc473030108be2388180845b1a440c04097812e0602048c0910301084e3418180840b10c40c041f9886a06020fbc68b0301073e23b8180839312040c0408f811e06020e2c4550301070e229818083830c141788dc4835f4f5c563418f820a269201ac03516b90586a54922c82bf0f9c565415780021e220a3c00115a104fe1588ab7000204fc3f186dd1326101c20981012e9227041018e330e4255aa09fc1010e860edc35e875f0ede1d9409f8005168e2adc20384132caa2be44c985d70bfa00047c8805b15a224c433099a317b2148c61394ff067904fe3e390e100023e44002975f0b0a17d446a88d71f0a232cb1a8af92c7a1bac09f89310432084c501837d229104fe2f784130212577a02dc0011382570201fc03f19d5000e02d8002827b15a4b0c402f8f2e0ff440287010dfe060c00191c1000228e44ba8831231e00bc11082ff31de3d94472413b8306000c1fe982923820b6417f41398f1e060c00183fd08a246ec27c85052c120334a3f92e6826b0d6c1ae837f05c904c63e980c6825f1a4c0c0412b8302146c01e412983061e5c98090110b5616e42e09348823b1e0c22486730b1227c4981871311961ef41254119838a45dc1cd40f78a320602045c6f3011503d6b6096812f660092078d777007903b600180c702ee14bc22880af000244dc5694027a57e009a075c0011f2103562868180819735349dd8d8a814f095405340bf80020fb205dc00115a502d67428ea105523bd2053d3350ca2084c4b28001053a029c99a8837009a19444df811d013202d47c587e2816b000416082c304b2091c113828f05360a7410980012a161f9cae0805d15a616cc05a967b31b60a841e48dc929623ba205acff108a615dc33487030e1202d4ac2894b05fe0f2435f40a7a66a013432889bf0132434c05390950eba09540d881f91b920aea057c5eb0f2a15e2053cf8b00020a743f14099814e01040578099248902c629785710d0205d4058821a815f029c3f1809930d1029e02091b7017602bc23e8fc3014d02be057825700821104c0a92cb075502ee00082c0815f4d64c34847d015e025c7198fc306b102be9ac9869015e1dc4155847508fa010400086d9137e1b2412b847f14a602ec00280bf12ae3e6c0c1809703fa38c471587a31c2102fe3b890c6815f61a423a847d0082000436c89bf26b21b2412b839b015e1d8c4048fc304c202fc1508e17025e0bfa05fc52f194a025c05f40af81aa025c1cd8001019642541cd80010db21b241658097015e4b947fd40e7929e0584a1740d5a92a253c15d40cb92ae02bc7cd9723129502fe05f81fd0dd102fe102804881771d8c61240af8b6216cc2da8c19188d029e17f8e32814b073c0784093afb6073203fccc708ca379a02ac41d1999011625e9482807f3cac2328f1c805b12fc7eb401d99e61194790400180020b3c01f825904ae095401682950e661b44860803b003900b60168243005a000439686ac805b) (q (ReplayFast.packedGroup 6 0x115a213c4570212109c22dd47d0009115e6b88cd50216347220bc41700960ebc3708149022e108416087e3004a031c13f83bb1bc2496c46b8b072516246c0e6442b87b20b0220bc04b0976151414641638a5e5d649ce8162880f0f64c948c6b29760e7a1e3c8bf1c160aea1d7c64908bd0cf66098bfb0216309a15cc0bb0e02016a0e0cd5b1b2e042c6774117822e04040e0842105721abc32482d932520a8402591351ffa00143a1830a85c7193420099290ee2003a15cc2b90382560408b810108420b8c00784fb067a157c00296270ce623dc9b78743082d0b8e0e08d3732510b5e37780da85730b0402581c12b02045c08084210572003c27d833d000a1624339855f2c4e23cc47e88f711622104452936f066e119c3a1995708923dbc52f42b9814e011c10d80092976029c023821b001207042eb85e7054214bca858902822f07042eb90c105ae34dcc9482a10012003408b848283830e0c0128421038212f425f83c709f6029c10d82e30fae09a41d78407000a008415c83bb08921c3c2af83e903ce137a15cc70f0abe053c59d83c507be27ec15d892b072e219c47c82b90e3608e4b214407884234fc45a8406875f009421081c1078e13ec035804104ca09841d78311113a102e458840787760cda1d7c673000a1eec13f83a58ed61002171c70f05c619cc00280210abe254202cc05902050b8e38e88f311fa22c4452831100d601cc1718337a4aa053a171c269078a0e9415d80a324be668c6cc41c185820ebc0258047014e108417187430c9a0a840e0821b0d5e0c2c002987d04fd0c2e3398d3f32b1070632682a10e86012c3878025014e1084b0681c130fa001469f88ab123e4bdc22b41c1809601040058009000e0aec1e281f30d720c2c03981cd085659ac10e99270c1203940e08d728617335c1828cc285c70ebc025800b014e3ff4150949f0c1e0cdc15d8db91a560c2c17186730716001219bc04b004a029c2108bd7064e096c043835f000a16243398337080e1ae4b60942322ad0ebe01283bb075d101e52e94d115e10ebe160802503e61ae405399290c92193414685d3212a486c21083af13fe0aec0ae81cd0b1601cc3dd80050ce6207a1d7c261075e07340398cf119ae33b4183867308160aea1d7c5d3123609fa1d3c82101810e96387944b14be1124b5980e9000a137c01083df14d50e760f98cbf029d0dc606d81f3114e053a109c21308e50d9e27482fe86b302540c043559f161eea053c22704fe003c053433b9f12197c3144337800a009458383b109c10c561dd81cc84771edc11d8578862311ac2a9846e85fb0c4417e814930120012188c025018e0eec92d8b0685fb009406383bb24ca2c1a176c7c700421212147c39b028d09ce00d810284330e5c0978266832f0f6409781151f161eda01fc03f00c5062e0c58ed88243086410b812103170e9c1d28e9c8243086410b8ed881af3bfc77d87111e01033e09080228187003c13f40b5840638ca007c00f00020b0a026c5dd06aa609491580be801f062c06780050576040400785dd05b200041cd812306b20cdc8e58497093211e432680d704aa01341478247032e51843bd8fb30e0e1cd406183650169065e1ac824b06ce19cc77882fd1ba5035e007812301ad062e007812304b2035e19b80d7092e126413b412380021202082cb07152e0af2067c00f2576033c08d845a819f033c0828761226a003c16c839b26d60174091417581a611ca091d1350bba0b64000833709920344564829502ea034c99b41058576003c95d82d900020e6c1aa8fdb08f21f2c20389450236048c082411b849238ca082c3a1032e08ac4a740cf801e0b641cd83110fc61f2c3aa82730ec61d84463896f0dc205944d08175019d00ee15d8165058d003e0c582bb082e046c00785dd05b2000418a83110b7216ccbb5803b0dc24bb406489028077041418887c9082e046c16c80010076092c14892ec85a347644b142c78492367a0c7d6cf029d041620b8761001e4ee43b180eb03160aec082860102ca0bb41c5975b0792599a0c5c001051e046e16c87e30236035c00782bb1126035c16c8255075e1b846e4414580020b0208dc0d705b2046c125951311260eba0a1c1c30426045208dc0d705b20e6c18887e30f961f24327877b13420b42007c5dd05b20e6c20b800f0622244c0c587cb027e050c06b811b1f65050e20b8fbf02860c443e585dd1226003c39c82d9073600ec3c789af019f070cb04403b85b20174000877b1a6e0a44a8c400f862a105c00785dd05b200041cd83110b721f2c0c597571f7e050c15d8145075e152c067818f00763ecc1b8418f82020afc5c5818f118e1b5c32780050ce6375c1828e72828b000418884171f7e050c00c97570b6616e4007864d031e051415f82c0828b1774c9f890301ad003e16c87e32182040406a83c70bce177416c839b091214bc19d876d03165d5c7df8a8f2676004c0a2814309620e74b7d82bb000a0b1c0078673021233bc03983b7039912262ee84891f66046448944898bce17741b884970f961a921b8c73906e2035a242d0371385120e8cb8a7d04351206148829b01ad0e661cc839088ff01f409a447d838a01a223dc91d004511e62d4931288ef034c0d84475834e0922181c3bb07d20c0c0a740dd85864afc34a80dc88e7070c0c0445d8e1e) (ReplayFast.packedGroup 6 0x2942978205049608fc2bc82ff0f260cec7ec402b81560b041618101008209d413880a70492058c1338239041a00ac15e81cd1e96234c46f88d910c620bc47c9549029e17a414081f300760a5c01a8e0f199a38746f280710d721adc17d83ca807717247a588d310de29d4b9580052696036a015c20d02c60b04124804104ea0d74015803507920edc15d934b000a026c2079851110a298c6be8af6806b01041388275014e058c13382c1045e0d3c1a483510af214d4297803b251a020a015c20d008209c413a80a702c6099c160824901560b0c080822f1c1e333470e8e1b1bca1c443158e1f01c635b402a8053008e12fc148802b006a31ac1d983731b4a18ec1a6819700090836020827104ea029c0b1826705820b0c1e8820c8467026c002420d84920af40e68f4b11a63edc13d834703ce1144071983e82c70b040208163041a085411981cd1e96234c7db825b04f710b410e425b849a08bc2f6834706fa060c0f38797071d08ce160816307a2083210ac3d1057908361248e2082c70d7c16082c30202029c1e68163057a298c207964b1102221455a886f119620f41068b4d2b1a407c002838b15ed083615e83fd15ee05bc1db82bb072e0014a5b8bbd2afa08ca0b1c3cd06be0b0412480ab05860404020822f014e058c0e68f4b0b0e234c46b886f119620f41068025042a0e5c1c582bb052e0f949f393750bd61e2c58381491f360d2c1634215804a00146298c551c720d143eb8bbd052d08360e683cd06be029c1068005042a0df414b816f177a3d3c3c284110671085615d82cb001e0cfc6cf8f8b1c1508360e6835f072e0e2c15d800f052e0dac68f81f282c7103ca6a888921120834b8e85f714d600942e295c082770b744c7894732c60f34a6a410787ea3584085810681cf0ba40738db88157010435782c104e202ac0228007001204ecc938214827712f40559451008a1114020813b04f609c42f486490d5e0b0411780a704b605dc1248163052613a40ee8e071c760ab4710425b852a15e412d869b0cbe25ac7004295987231741828c5305760234124425b8016001c12d808d2cd60aec1f8976a84b715ac1248e3b0526381c15482ad1bea38841a8944081571924020813b04f612f411780ab059e1b7c12d828702020b0414a824902ee434c14c42cf8d365d9a14cc2bb073617a432486af04fe129c1db89bf05723fec15e82d7138a001214ac0ab00820b0413886af02c5096e05586af0582010413882158406058e5418cd5021635c2055c04104e209d409d827b0582029c25e828709c6058c13382ef052614bc2f48649045e085407e80ab1fb2096c51f82950a86151415182bb072a09244dc42958a5e3f442e1972906661f7484a84752bda0f1a12dc6490c420e6c16e86df21a60e5c1be89bf128e001421a8972815716b42e080ab11ca57ac0904215840626e2055c0ab0026096a0b1c5e90c92029c10a824d00c208fc0b180ab0046096e0dd9926847f150c2a281be82c708542978fd10b865ca405d87dd047e32e486382ba827712f4160872d05fd04ce7888f150e223c4a08bc649278d02ce25e84bf043501362b6853502c5010605981330166045c05380410276096c1618203052a184c14686430c1a182c200824908420a6402682af82ee0aae17e827e85330afc1d784bf04360924baa8101267215cc71a80050ce6070212dc0a7053212ec25e804b0276010408b80b30492080c0bb84210586040499b800504b619cc3a1936f061624a446b82ab1a820aba14cc117053104ee08b813b05330b0c1ec413b808202cc08b8249040605dc7bc80c2808301040538117016609240d281ab037e1934c9483af0532086c200854304060b0c09d82be837f36e419382ba827706940d58a490082020412780a50bda14bc84b909f12060b8c39b98f70032010c0bf412d87760fa2059c2c3025a0c940df94bd037e0ebc0598005020219cc09682170b120c9420b8117014e108425d82c1057e0b3c09d831100d601cc12d8a6305a2100209dc2bd0202001444e918d1146417c47b890f055e1c6ca6b802515ee0dd409d8bab16990b3e1d78005020219cc12d858908421d0c171936f004a235c8ba41bf816600140808673082e045c0538421037e12f421c825b0e860c2c9b788d70556003c6a082bd05822e3453183731bed0abe15e95c12a762d32155c005020219cc9b788d70b1200948ba87d924162cf212dc005020219cc3f180250546579c15d8263064d06fe08b842a825b0c9408b80a7025a011c10d839f037d02ce19280a7016604b4023839f04b504b61d7821b025a12fc635425b8166045c0538047043606fe25e842a81670c9420b80b3001609dc3069929052a605c89a827e81670b0c0598041064a105c08b80a705820f6415f84bb096210ec21c85e9052609dc385861d0d5206fc12d8397063e26ac19482ab1fc637bc71c8cd51bea0fdc71d42abae72079c710425b801e1df20dfc25b05761a9469540b3837e02cc15541bf814e045c20b8325055e085c01181bf12e2588c1c082c0855f0b3c20382770c1a0a54c0b82ae87030f6415f80fd2b850aae20b80a705560abe15d82af05450c9622b82c085570aac1d28327064a0e048b1992d05ce170c30784bb3251115e1618009075e004420b8117014e0f6425f821b015a109e080842704ca))) (q (ReplayFast.packedGroup 6 0x3c24f80e301d2157c38480eb1132389a075c0e320a2009438d961511e61c3459d40e9a182040401a80eb004200940028a8d2d66297c8b38ab081c70cdc02681cd116222dca0a88f312560a5cb1391f3000a008406d40b380b2430408084fb01aa00d4071866b01660bb41f39615029d039e1dd804c8167430427d80b281c70164860810109f603546678673000a0084059c55f1995016602c82d905e21b2c357806b2182040427d80d50baa003c01a80e70166038c00285890ce6456c38e814f14be23f41b9844081cf3e640d281ab0a962924071829d03f606fa02cc2f1001e0d6c06a803504ca1754178800f271e430427d802500b204b406c40e393420e4a06cc1011b2e036433982790e1103666cc8d970e22366a059c015001a0422058c09f074d02b66638d650216342a055ce371bde381c68e867104f9029601a849f03820294338827d1aa2119465a40a59d62168c66e4083872e09fa03ac21d16e2053a020c0a7037100ee32c92be806b0bc4160402d800237c2015ca5d14be29ac07483df2ab1003e020800f01ee04040538271045e09d4015802d006a00ec095809501aa414403a403b81ee04ac080809501aa179c2fd81fd0076020c05287e703ce04cc0eb83c90af245741a88266814b157c08080251e7633dc73c8f370d721ad45ce8a090faa29740f98b2311825eb442c844b041d020eac08075804a0eec1ce403b8bce451c3848323291e00840948347007615e4057833b15c63e4c0dd82e7031500ee0be81d703aa0b9c0658291031500d6016802b0082003c095809501ee03541178035257e045c38480af0cbe40ac87281d703f900d6149829f0c9200b4020800f01ee04ac015809501aa179c13a822f04e2029c01a85fb03fa1abc080803b14be261c03a855f00b601b40e98fd080eb261c0a786af02021c6467b8d5f11fe042c4458d9b1bf207440ea8af308863f4201dcc970de239e46af8ec31e6e18c413e40358d5e010400780f7020204ac06a803b192e00d40f9403b8082003c04a814f006b003c82883e6805b003c02080f70a5e04ac04a80d504e200ec03a83231fae00b401a404d8de2053a01dc55f0e1232aa01ac0070012040c19e402b801e0104095809501ee03542f38275045e09c4053802b006a0e241ca82bb0076012c0d38f8b009a067c1a18e0a80770e6c095809501ee179c117827109d6497ccd18083035a029432687252f861cd43bd8777017602bc32f803a814b0aec2f38d2b2d3a469cbe1408383460aec86c905100e31de4151404582f20a1c0584035800a6344133925f334600d42bb817b02f248bc236803b8abe366a01ac1010362012c7c58b79006a0aecc2680451fae46dc191802501b23eaa01ac2fb060e360a015c5e700420e842af870931a2497ccd18a6f1b0e308c103830929e5003e0208275045e09c40538421058202ac16181010056003c01a82030bda05dc038803b000a0e8499b82670292496c0308355050202cc8ee8b3116fa03a43788b450f1615e4b1f8313184501860ae8547057603fc6a2403b80e2003c01a8275045e09c4ba888df1116234c82f820302ee040421097b52f6200ec35981d90436085c05680830292012c0d3925b04ce0184561815b0a6a2bd4a7f8b4481075d4446f888b02ee020a01dd7b1040605dc01d8083acd606c41af8347081d00ee2f684210292012c0d3925b1172020c01d8af4810705dc0c2884307760edc1fe80250576434c5a24071801e00d410181770bda040413a822f04e2263c0388af72cd60e240258267047208f4052800501ce0bfc7c580e301be210c1a4832b0105038e4c7817701c6086c05b86b318d6043c4218fd9104e0f3437598be81c705dc13480e3169a53fc1fe85351585039e0028101050202cc8ee8b3304d24c040748b4d01c71e0c94140a58096040413a822f0ece1e3c7c58579050202cc29a91dd166607ac07486f1184501c60078035040605dc080827504e210841eb8071000a0e8499b8149014a103c1b082bb02ba2cf41aa828101662ccc13480e90de25b3c26f886510d2154c7c2881529f614fa052c3a104ea2204443886320be20b447c954923e62ccc5a682810f4101c61eb820302ee040413a82712f621e141b48881110a221cac6886310de232c41688f9169a01c413381b12a9208e4599833505020b547c583210107351415d4071931e080c23a8395057643e459e80ed0c3d00d60808271282a0d1c01a8071156a05dc9ce816880e309c4a0a8af704ea503cb14965510962d34002882d10ce23e43c583a12a921edc0da8b3305023e2a01ac271282a0d1c080822f084200d402a8005074206d49988149032e496c1258281156605b45984055b1d66144ba88aa906be234c07281b31f6e05ac0e5403582ee4cb4c18835f30a20012007c2bd020209d41178271084200d414b8055001e06d49968149043a496cc1d9629160e161406d8547200a0012007c2bd05ba08bc138835f07420e541268005057616143c283bf204a60ec0128b07043a003c14391d9035e239417f4055852e0af4101805506be11d41d08395000a0aec3c283bf204a0094583800f083a07ca02ac1770bda10840d881490096496c583803b8a5e151c0ae80e7057500d615e82dd04ea08bc13884212cd60e24a0a817b0292012c133820324b608f42f68b07081a) (q (ReplayFast.packedGroup 6 0x413446593c901b6057c14b8bb308ed01c601a8071022e004a038c117002213041788111053604c4082854b02ee60c4aa680710575041600882f101a203240998971020904ce09d835f149104160988117022204cc1af8263049a12ac00882f1006a009426080b701a204fc082882d021e037c23e841e820b221c46c971d020a0854207413380220bc401a81310536045c01284c101a23b4415d8cd502660a0409f8139327a099c10c8fa682734f5c20f89ab038a0612099c073062904c60088117004a02dc01a812d80d6044c41688d92e3a04c2094c11704fd047e1788382822f048c008411185e2003a06cc70f01b100ee387803a804f1c3c013410b8e1e0e02084c70f06cd041e3878eca82071c3c1ec41018e1e0f8a07fc70f027103de38782fe81db1c3c2af40eb8e1e270a074c70f08e101e6387807881c71c3c19140c38e1e451a059c70f2c0502c638782ea815b1c3c1d440ab8e1e2e72052c70f1755027e387869c81271c3cc5d40898e1e48aa042c70f2b4d01fe3878e0080df1c3cc4a40698e1e260202cc70f2bd1010e38784b680731c3caeb40338e1e527200fc70f2bb1006e3478100802b17ac73a4011802a0bc400886db0c1a08acbaa821a802b0bc400780110db65efc889801b043600542ea938f0bce240a00ac2f100221b6c01a800f06b6009400a864104ca041a00ac2f100221b6c00d80f7006a0054124800f25da007c14080d306460224b558114803f0bc4007801b00221b6c329835b01ee00d400a824922260404976849f057e125484f801f074247e43dc84f70f1648aa00fc0050ef219cc1748e731ab6365c78f8f57007202c200ac2f1001e006c24f8e29002a347200dc2f1002208d406140118022038c02c8013006900560198def1ae202c41054013804a031c1dd971d31060872008c01305e2003c01a8015050213f400f80110012006c07d8e93085e0a4cada8ea9084d007e07182f1003e004c00a8085089e13f401a81010502038c012805905e2003c02180df27ae09fc063832d07765c742c18069052e235c0e690a902de20f4039800503260e5cccd404385e2003c02c80e3006a005427e81010026010c47c882d00de0a04012849f0222043c039807f2226027c1dd809280ff1abc149871d08ca19c403f827d1bf9027e00a84e90026021403784fd05020bc400792ed043609dc30a84ab268a270a042c06f002a13f401a81010502038c00982f1001e127c7148d1d0956335412c826300e6042c6f78e171ae218f417d84e901fa09f415d8e3b1c0e2e0410b80a501d501be00a84fd02020a0400982f1001e127c12b82651c5234740558e371bde00cc149874f1c72215c38888231c760304274809f1ae1010e07f8024802b03dc071801300b20bc401a804301be00540428101004a09fc06383bb044e5c74037821b11a608841348863068e063a042c0f70202038c01280590d5e031c1dd804d2f56053a00ac0350086005407b85ed01c6004c178800f0b5a16ec2e09113037a06ec0ed98ff0d9603a413f81030da60ecc4389621291e0b9a021c043006a016400980e301ee03b415f802505e2003c24f808503be444c14e83bb015a0fa405940858aea060c08a8263025e08cc5b94043806a016400980e301ee03b415f82f1001e090c048826104ae093c08493d7010a444cbdf821b03be085c2bb8183147e25a4ada827f1d52010a042c01301ee00d408493d700b20afc042809101c60bc425982931f060cb4011410980d600d4071802500b2037c088882d01ff2364b8e80c681ef0bc416140ed82ee0afc069939d04fd0296a1b827e80d305dc2f697db0b5a16ec2e0911331fe03b420f8459010201a41288247014a37ba076cb8d04fd03ae5c6802281d3016417886d5053a0222071c2f1001e0d6a059cbcb1add01be15e80db06c6053c2e589d680270bc4007835b004a00d403781010026016405980cb84920af406d82d70b9640fcb958005052e10948b840b385e2003c1ad83e681130bc40078035093e157c15f87091e462f2c73c406f8026016401a82f1001e13f41ad802507760af40a780db0b963a0a036c19d0579005600a8272802700d402c82030bda01bc189812100da0224274948f27aa062c09482e700260064081406f85e2003c1ad803500b2080c124811f00de19ac05982c3001e0afc1248347040605dc069833d0196045413f8573072a089c2048266816719ac14084fd020219cc002878b26a901be02c82f1001e0d6c012806f050213f408080b304ca365c063824f0b96160c74782b52f7102ce01a806f09fa0404140805904060bc4007835b004a09240bb80c7065a09fc2e585832f463de4bdc86af0dd64bb408382a5268a578a037c03500b20bc4007835b004a01bc397812d1b2d01be12482bf00de034c0e0406f8492080c08f834702ee17b40e481cf067a032c2bc832d04fe096413188710f220e8c7bc95e31d4d0166178800f006a430406a84fb0202016403780b30042001433980e3067a07044e1865b0cba1964057880503ae0bcc0fe40e3a182040406a803505e2003c27d805900de02cc01080050ce6175492f825303a207641a3812100da322c788865902c102ce080855f0e12357cbf88cf71e46042c335807308c2366c92b925f03da297a037c0590166035401a806f00e6430408084fb05e2) (ReplayFast.packedGroup 6 0x10141db806980d20aea0f7c6eb085a211406a402f848e0094060810504f617bc21b822d11b223e446f882f11a6218c7db820700020edc15d837f07a210b4119802f044e07bc073427daf52628c101427b8376556c002827b056e042a13dca97023f234c82f815481830304123802522ee05a2038c071023d00ee01d811e80eb01d408f4027804e047a06bd7a3023d00ae06b811e8023047c008802a84f3047c008839c809b013408f427785ae047a13ac337023d09ce0088371023d04260088109023d047608e811e820f047c008810682070044081811e8203047c008810081eb03d408f417182e2047a07fc0ff023d03de08f801101ed061e008818684e30044635426dad16047a134d3b5023d096e008828c84a70044150424d88ba047a076c0ed023d0266008809881d703ac08f4135802204d2074c01101d2047a125c01108fd091e0088af08487105408f423f802255a2093c011024d01e603c811e826f04dc08f423dabde047a11cc759023d005e008801681c7038c08f40c38186047a11ad115023d08ce0088aae8167047c00880b281630044058811e815b02b408f422f87de047a116c0110c5908ae1d6811e84432ed408f42198936047a10ac011164d083e162811e841b0044baf40ab802202ac08f420b88c6047a052c0a5023d0826630811e840f00444c1409f8022027c08f41fb9702047a049c11f0022024a0f9d27d023d07beaa4811e83d7485c08f40898112047a042c11f0022021203fc07f023d074e4fd811e83a35cd408f41cf80220bba0e5d547023d0706b60811e837b594408f406f80de047a0ddc011165d01a608f801100d106e6c48811e836b516408f41b3a046047a0d7cb83023d016608f801100b106b6b40811e8357325c08f41a7ac4e047a0d1d625023d010e021811e8073004401c811e8067047c0088032803f004400f811e8343563c08f419f997e047a0cbd55d023d064e457811e831f455c08f41799a7a047a0b6d537023d05ae926811e82c7475408f4161823e0044a34415fa1a2047a0aed29d023d056ea2d811e82ab45e408f413f80224b8a09dd141023d04e67d7811e826700447c54131a2be047a096c66f023d04a6336811e82471bb408f41178d62047a089c6b9023d04460088fe1023d043e0088fd682170044592410580222972073c0111645036638b811e81ab1c6408f40d18ce6047a067c01103e5032e38d811e81931c7408f40c1800a0044060802515e203248df9841165d0326008811f0b1a0dccc208b2f0f8e0b4c20a40c1802200141b9989f164d02be03580730411027640385bd04d5021e3a180868033004400c800b18d501b64698fb71f9101462cd9524809f00448734041920a2c1a018c14f0de6036a00dcbdb118655c451f8200802301b41c180310022006c020826c8037013c018806d0036004471989f305260322027c051004a00c4008830300690106027806d0036004424f89f31ab23cac02082930ce239c413e8eb88063004400d8f2b009e3564036849f008239c401886310e9e09f442b8eb91046027406040818cc202ba029c0cf324d013e00891f100da0e0c036829f00a2009400d8011006a020408d80532bde27cc00283a10f7247e43c5915f0196125402784f08103004471980350036004412480d300c610841258011006a02d402882ae80db01440aa401b84c60344008803501b2006c06a82bd016a05dc02880250b960994178866b04fe3de4040812f266e54dc0a487d700d9036600891f081ab01441f340d184ca014401283bb002200d40e68ceb00e638cc153824881930684cc0401b803610c401a8053049201440638005045a014401284310cd60efc6f086bd11ae232c8c69371077600941e08081804a0d4c4fa814900d9014e0088e3280a300442ee82d9024601742674011806a045c02884fb01aa10c40088005004a039cb13840b11e5004600880510862035427d8117004a00d401080ed077607347e9814e8023045c13f808100a2014c0f68395002213040888ad705e2089c21880d509f6045c01284c3016e00d424f925f334603646cc8d8f1aea043c4fa87d708521504414408180a2014c0f6843109f600d4010925f334603b48af8d9a80e3497ccd18a6f040e03b48af8d8680a700442608f9900a304a40828189022e047c029801105e2001403880250986130406880c90222127c56b8153072a11a429e802300a2020408587430e961f5c1fa8b3d1e42226488a410b82920eec0364105822e047c029801105e200140388149004a130c0888035093e092471c8e290fb21f5c71e81050576089c6f78bcb0852116c29b830d224e03aa082c3c5057a4b0c0e640538222014ccd2812880a7045c01283bb006a00441788053040601c40a48117004a0344064811105ba0af458388fb2e421d0c15d8227072e07bccc9847a80a701c40a48117004a04b416e82bd160e5c8415d801105e2045c01285cb016e00d4bff85f711be20bc089805300d6236447c8397044e01c40a4811f01a20324088849f24b623ec3a181ef332606240118899020a1c6c375810a825b045c1f34105825e071408a4071823e00441788117004a130405b80d10192044401a80710492080c2a58177020a04b499b410584fe00142348177004a3dbc1ca874307760af458385cb0bee234c46a88d720be)))) (q (q (ReplayFast.packedGroup 6 0xfc016984103ce103c4408047088e158c04c8fa3001e0fb2023cb3b116203b48ff4037812a06ea011d33b001e0bda00dc013005a006c011800502d200dc1b9858d0776009401f81e7081e221446594311dae1e9c0a48087291500fe12183cd02420b2201bc1690026006c4a3810514d60eec01285d72e92560402d875f0ede1abc49880278356297a011c02113460eec012837702d1006e00d83d50f8a1fb40098023081e4654440905f22e607ec207888120be1fc42b28885107a46540918013046e438c097814d15e60254057402386be008c1b682bb07220f9a011c947077600941bb81190509006e1ea813b0009004e00d80130492080c0bb85ed005a008c00280e70742009c0d88061007e009c0098249040605dc1db82bb1ef2008c00283a1032a023401682270bda039c0d88061006e350446c88f911be222c2c1801b031219ac11a80cb0d5e5f0402480551a8223547c288d711a6094474686eb0576089c2c185df00c60764033841b008e4864b4c80ec80cf160c2ef8331065e33ac15a8d8d183e4faa031ccdf19023c0c7308461306e195a02ac3cd149d0126207825105663a12013c0130492008c00283a1003604fa011c01b002609241018037005a1614ba888d911f2008c1b4836f0576009c335823501961abc1328177011a089c7bc823f2f8239c467582510cae3a32023c24715262bd2013c0130492080c0bb802306de0aec016822706be00dcba888d911f2235c8c6801b004e3cc40238049047a0602024c23d01a5011e223804700d60884069404784ce019c3338245260203b411e807c804f023437581a701a606040318f7900fa038c0874023806e006c0098249040605dc0169851079a008c33580d102ea034c0c080630ae601f40e280a70092009c061929b008e210a024c80501da08e2011d75111b223e446b88cb0b0a08d406587ad0f4e1abc37587810f061d0c40287e30155006e0098249040605dc2f68037005a03dc081800f00fa034c0738115000a19ac2c2975111ae236446588f929ae032c3758fd904c609440d8802302d225cc0bb8153011a239400d955e804700b400780130492040c07b807d01a6045410181770bda039c12c82630cd600dc002975111b223e406586eb1fb2235c4658585046a1abc024836f057663bc04682710436085c4728185004501263d68c7f2af5004e0168e3301ee040c007807d00260124069932d04c60452024c0371c66040c00980f700fa00b400780d3282a04541e8812f00aa0012009c077006e38cc08180f700fa00b40078049000a004c1e8807930a20dcc5284013806e004c1db87c705760b4c870806f2c7a0df451c86ff0e022d7c18e82de80ef00dc719810301ee01f4016800f0092001403b844f068e01ba03bc037005a38cc081800f01ee01f402480052ea2237c44592e106e604147208a6a809338a43ce812f01d238dc130824f04ae01246fa8def05d201dc53f822480df026cc284037806e01bc55a80b501ca0f74081812f014a01ac06996bf14c5029608183b9018101be01b85ed00de060c3c781090492046c07b810301fe01f45a68579014a16ec62781cf03bd04260378183065217b401b879d042a06241c680e702060edc15d89c9011a2cf412d84231dd609341bc80c7044e21dc3b28e6910a6087c78d406f80de09240bb80370bda0e840738103021204fe0d282571d3206fc15d876507cd042601b824901ce040c10a933707720184ad68b3d1d2e615cb4640618742012c053813f00c2096a073c3a1025e034c99b83b90182060403185730ad204cc11d40c181ee003c03e811480df2bdc01b8e3301ee040c03e812f00de298cc588b4d0f160eec0128001001e0e4c08a406f82ee0ffa01bc06f006e2bda037c0c101ce0f4403793011e1a03dc08480cd000501be1e880e7000a2d34c20813b036a3c340ad8a6305e219ac037800f01a603a2073c0c1000a08541e6803715ee0ff40738b4d041e029409d81b5004a08e433581bb80fa026201bc03707cd039e08180f700fa0f341fe8b4d308204ec53182f10cd6003c21940c1800a2ad410180b52caa59340818af714c601960699414806f0014bd888811f6e4c9c55a8885107a232c4418f8510de0da48928b4d079e1e143e9802f000200dc0328a63287e3d3c633974d08220aea032c3cf06d21e140af87d302ee034c03281b1072a0aec64a8f5325823682032c14900ca039c59e40658f0a0da40af80d3065200042e683b70afe584429f82bb29ae1d0c2108395044e19ac0a183851d4e099c8b1879100c900debd8888511960f3c3c2836902be20f44418f850fa600bc01b817701a603040a480e7167a11a42e6853f29ae10843358115090e042e03e80f681cf434c0b440c18f0a0da40af80d303620e540b440378f0a00043e98a630492046c7a78c672e9a003c01b8e18805f00bc0608419004a030401780e703760f6ca8f810512720edc10690d30575039e86f83cf2a4e042c08283f929920aea060c215005e03040738021040e00941198005059245141b483cd020a163412140e783760304017802504664514c588104818300bc06093a503750306010825d005f0304012802f048e0854082822d0466039c0dd87972b02480435781ee81cf08b411981d101ce09ec140c119000909ee1f08171027508b62eb820703da) (q (ReplayFast.packedGroup 6 0x179c16e802703121fb43758089005e0f0c04a84e503fa162c0398035000a00dc14b878f03063e6c5668b0704a6108c6484037803a05bc8b98929125620f447c819902d60d7c1808024806b0fac0da402f803a1fb404492bb004a05840b1402d803a1e0c3ce80250226049c7e18352804f0074013802b857a161c08f923a804f00741078018803f04ac719401d800e033a00cd0510049001e003802d0581002e1dd82bd000a002c08985d1102e236447c816b019206bc375866b0ba2205c46a904d02261f0c1e087db0e861d2c3d1802b1dee0a740078b7904463bba005c7d30013098c00e80270016009400c801f0012002c012818721ed009e005802504aa0b040168619015a058c067401f801e063200ec00b004a00641f380cf0226007400f8b07004e001479e874d17a20aea013c0cf0032548415e83a107160e5c2a781cd052e0aec0a48492803b00641f3801f00160094067811304c2579c73b8f21003a088a00fc00b004a0f9c0678113003214dc01b8f3c801700941dd802f004a00dc00580b1014e00642a7831704fd002e00586490162003c01a801f04c600bc01c8025003200fc00280270e9a013c12982bb00962f5c1608ffd0235002e058800b058100fe1cb838b057636dc18382f52bda393a005c025001217440038035005e1abc00c80372a420af40b6800a806f0d4c58383970ea20aea005c03504c600bc0588025003200dc1cb83a10576002c08d4037804a00143a58f1f044639ca01ac01f005e02c4012801906be043415d8083000a03441be8395004e0b040038353039a0a5ca90854f02de1f3c15e40278162003c021804d000e0b0200fc02f0162009c007864902c200fc013801f01620a4c131802f004a0aec1cb80050e9202c43248161001e00947938e6f1d6e355c06880a1008602f40038278804f00bc0128019004e0024003816b0ba223f48448033006a006401280b1005e098c013800902d623f48448047006e0aec005c751001501260d1814e806f00242e88007006d002e0038b072a42153c0058141035209247054047805e0c1c738403f860e39ba01bc397006500d61cb82ba806700141a988172a420af2017c26300323ce40138007003e0164058802500320a741308279005e0e840e680330042071c03f827700e633d2019c00b023500be0048007005e009400c800501a200cc1c481c7049238f2019c0050576001c1af829705961e140b88ff3057900be1af839706fa001414b80d10f0a01f4a8483590579009e05882c08047009400883bb018e073433a892080371d0c00840198e860d7c00c866b004a020c0138004803300d401280090226020c00285d1000e00643a1835f0036008c1be8395052e073413080b30f0a33cc79782791cfa01cc04a82bc804700940048113010600140038033077a3cd4797827901a2003c04a807d04c203a200dc083003600cc12a821a8037001c16e80250012044c04180050ba21d0c1af8319061e0df41ca821b03160a5c0e6864702221a7c0b083cd0f0a163413c95db1cfa063c06d82bd01a20254366401980320c6c13f4019816e020c3a1835f004a001400480070032061c08985d1076a242446a87a701a2205c15e85e700461ea49e6878501b60a5c1be877902fe14bc99d82870ba6006a011c0050b1a15fc0e68b0701a60e54b3582bb26763fd40538022804f1e9c4848013a09a00463e183bb019e044c904400d812a09aa005c1030181002601380ce800f05a40088013077600941cc800521a6009c01680091ede5d240a4800700d6034c0cb800a800f0eec01280110012004cba48399000a434c00380a307a2059c006860f0c2e28e4038802f02e203ac788400d877600940098009002200b41e88399000a001c00682cd0fc50036ba483950146059c1138a5321a6175c08780bf0286034478882510cb6583c7534009805a004400983bb004a0e6411390d3072a001c01387430ebe1dbc004800d01a600bc05180ed0262668c92f8d9a801b004400983bb004a0e6400290d3004e06b4005c1b91689002681592bb03da002406981a50202292403d4009ab021abc2eb80090c3622e407581ab005e261a004c14700b61c0406e4007802205a4005800d0012001c1ca808d02b205ec17c402f812a092a013c3bb005d006e05482708023011c012803f004e29ac4a380130022001408c837714ae0a14bcd91848023011c0128027007e006c335801301a200dc0084047807e009c535810503f605ac89f81d280871924021816104d5009e01f80130042001400d866b01a20f9c0829581006e1abc013403f87ce004c01f8021003619ac01685d72576003c74b804913462d1402a8047022a018415d816524f20db41308dcc80c3004c01089a306ed01563e9802f00aa004a024c03f005a004c95d800f1d2e1f4c0178049255e04644b98af500ab0ddc51d82ba809300b401f80132576003c2eb801b0cd6011c08a806b00920e441ea87c506be08da024c013007e006c335839b009242043f187b30f960b344d04049807e00b400992bb001e3a5c0b282bb0736006c33585d7008e0454035803720a207f43e9802f00421d0c3b087570322051c598878d0cf21ee412f8af52ed60cfc1a08f5f0e0619a2023d86703861d943b08757051d00fe009801b0cd6001406883e7006e1f4c01783730b1a) (ReplayFast.packedGroup 6 0x69c1ab8004807f007c00c80db01f2009c15e8297006e010401f810309de16dc00a801d0b9200140058785035e00940d986af0e8611e201fc01901b6007c0138037007e01062bb81dd100d00fe00e8297057a006406d801f004e03e401b803f268e00142c285c9102e235c4658785000203f407d82dd00821e443ca831d008a078412480d3006219ac0fb97890f4a21c41af83d30e8647a40d882bb17ae054c5614045803a1e443ca831d268e00142c285c9102e235c465878503b21f8c02e874309de39f49c180690135010600e8297057a16142e4881711ae232c46a8f85004e006406d85eb05ba15e4029852f22c602441148b070056325433582bb2f120d7c8a4403f803a0af400c80db0bd60094004800b0f16608c0ee87c31f362c1c54b822f11b200e647c8218806f00742dc87c70f9a6424012800b002a07540ee817d32d900d600e82bd0b92006406d88b111a62a5c40b923b160e00142c390df039a4d8c13f4027803a111c15e974311a622c4013814f009a47fa013c01d004e0af4ba1801901b601f4017803509ca051401f8024806b236447c88d5209a15cc9a38025001200d2013c01d057a5d0c46988b1006e009c0a7403784da0072013c01d057a009c08d974311b223e446a904d0ae6006406d82dd00fa00bc1d08357004a00d610c8010804f040c085401f803a007c15e85c9004e15cc10e82970032036c16e8041029e01f42f988d311aa23647db904d11f200bc86d85a1007208047198035006e009201cc03906ae0092020c2bd043a00740369742803f009c14b821d02e6179400c80db0042010400280250f0a0114023814f00b2012c00f4047852e009c0208025043a0114004801901b6008400284470bca01f41e180d11c66017c0e6809b18ee273a022c01d0ba2044c00c80db004200143c28447043a05cc2f28045029e01f42c480d102ba07040e68b070ba60154023404589aa09e2013c297043a05cc2f2801901b6009c01080050f0a01040128045029e01840258279003f017c00f404b803a006406d8021000a07040258b0680c301140138041004a09e402cc01d0032036c01080050012026c01281131dfe013e02c801d029e006406d8021000a013496f826902563bd2022c01d043a009c02080250226002400c80db0042001414b85eb009e174c02283c30dd2017c0e6809b219e212486d81b701263bfa022c01d004e013c2e98041004a044c14b801901b60084002878505ba01142c480d102ba073402a87a5121e23e406440458ba60094010800502a207f402280558e861d3448d82ba808b0074010800502e202542e980250ba2044c00480d3038e0a2410981f70842010c42881931e5a029c09980450361013e00e8027008200942e882970032036c01080050f0a2c1c1d881c1012a013c0a881fd02e243ec21080d30511013e00c80db004200143c2804f00d6031494881cc809f11540e384211ad5012e00e848f0ba2044c2c480d10892227c21095210e86011e3d289071212231482685990fb5010600e8041039a0b7400c80db2b020b3417288710f8e0a94ba485d70042001414b821d02e608c40a78701057225d458380f30575010610e8297003a175c00c80db01e2560417282cd0f8e0b7415286eb10e21abc010800502e6503c118884b029e23e40b880d880730074ba188d31f6e436c2d08038807f007404f816280730074ba188d911f22354826878b0b921f4c01bc113001208643ed4035803a006406d800121be003ca3b8b068063034c015402f803a0af42e48005102e235c46588d51f0a002c0128001052e1e140de815f039a0d7c1b282bb21a6089c0704027857a087414b906f0039006600e87ed0f8a006415e85c9004e08741c384032075009e00e8019057a00dc0a7803100fa17a42e4802f05ba009c0e687ed02ee00d414b975b0f0e47aca2b80050af62c1c2ed87631d2e3e6c1028156806b009c0e68177003a006415e8037029e00c403e85e90b920554a03892d000a42243c78f9b152e2c1a018c01d00320af42e4811f0be5006601381cd006217e401a802f0fa610b400c4035805e00c401381cd0bf207b420187c5109e24bc1f995bb05020a5a018d051005f0074012811305e217443f68027039a00d4002800b006207b42fc83872a0e07fcaed88d31f86003c0174035803a00942e88113004e07343e28039006a07b42fc840307e6541c14b8919218a40b201ac01d0072009c0e687c50c0a436458380351232248482f8209111a45cc0a78297012a47bc8ef4035803a00942e8811300121f143ed8743006a09fa01cc2bd003a00942e88027039a5d0c49c88d5052e413400d902c806f00742e4848f02f100c600e81130fda001430290d9160e07040cd8095006100d68b790292fca072424e4033812a053a017c01d0ba21d0c0194019804e073402f8018805706040078114804f0074013802a805b00743a187630081009e00e87ed005e00c401a8005004e0094089827303362c1a013c01d004e1fb40178031029e00d4002802d0bf61e0c247811d02564a9c00e87bd0fce1abc0d5402da57600b201ac01d005e053c013808b043a07c40cf837b004a046414b402f805e009c3f682771e6200742fd83c3012a0934039800f19ee099412b8f2304c23cdc73c84231e02034417d8b07000a410c15d402f803a))) (q (q (ReplayFast.packedGroup 6 0x40ac0128009029e09e40e582b0801b007400c80db00420014001800120a260fc012821d001a053c247800f0ba609e413482b0801f007401285d102262c1c1d8852b273d003600c80db000641440128021000a002400e801901b6000c82880250ba2044c000983f043a00840028b07076214ac07a939f091a0032004c01d02260bc43748095001e0344a9080c90e86004c47a4003803a006406d80010f2e002400d801f057a00840028015240200940e082f1160e14bc134814f000607f41604015803a006406d801f057a0084002800900021bac00a814f039600948df8074802b1bac00c80db003e0af401080050036073400480010dfe1c0400a81fd237e04dc0124015803a006406d801f057a0084002800905ba0f0c00a801d004200142e9843d020e009408981392b8a03aa00fc01d00360024000801901b617bc100824907fa007c43a80cd0dd626dc001814e803f007406f80f900a2053a00dc01d0012006c02f82bd003e0014000838d00465d0c46b918d02f609fc4e48b070846104c03582aa8047006406d802d229d007e00e801f0036017c15e85c9035e002200fc01d0036017c15e80090002006406d86af0226009421b82db160d006e00e80090002006406d801b0d5e044c01287c7086e560458382bd040609f454b92e7000a236437588f9034d006e00e801901b60004004879700360af4101810301ae1724ba181af07fa19ac46980050ece22c413e808504ea324c001401b8032036c0108005001203442fc80c92a9e23ca00ac0f5160d002600c80db00021e5c00a80250012006c00f817b00be049404a8278803f006c00c80db00021e5c00f81fd03065824808401f801207c410e8015004a007c00e812b004a044c04b845500863cba00fc01d0226007c0a7401b803a002400a8025022601f40a7801b03e2087400fc0ef0341006e03e801504f20092004c01d002a009400480010032036c16e82bd2e86234c46a88d91162413447c801b043a080c100804902f61e5c2f5807d1f36007a00dc01d00160af400c80db00021e5c16e83fd0036000c03e80ff005e027200dc0010046006c8b64015802a0af400c80db0f8e00043cb85eb05ba009c1fe92e703061bac015814f000601f4017c041019900ae00e974311a622c493891ff01be111c0668578804f007400a82bd2e86234c458801901b6000416e821d0406080421b8049003f05ec06285eb00fa00f422a94ff2cf204d40fc85b708a5005600e801901b61f1c0008797237e100c10e92bb03e600ca000c01d052e006406d8001004200143c2801f05ba00542c480d101ea2c1c2e98027004a00ac178802f0bfe003cb1b402f8b4a0042015c0150032036c0008021000a007c14b81ed03e205740e640278ba614bc164902b087a016c0eb8080802b0074000801f0032036c00a80252b0240ac95d86af03e202540d5814e802b0074000801901b6008400f87d30226002400a807d012a009c7798043051600a61328288804f001404d80d331a10056000801901b600840028015013600743e98009022609e4095804f1de500563e980090002007cc6882790189000600e801f0032036c2f582bd004e005400080250012002c3c58029152e559c58381cd02ee3e6a014c01d11aa236447c904d0032036c005878b0046006c3db4023803a19ac02681ea8003007401382bd0b920a5c0008023005600142c28785102e235c4658029005e1d0c3d281b30cd600c2017c01d003e00a40bb8297057a009c011802b000a172440b88d71196006406d87c7000200543f485db160e325415d8bd71ede05249a980d3273a04d407b81e88053007414b82bd004e008c01580050b92205c46b88cb107a235445488d30032036c3e38001002a053c2ef826f048207348b58bbd1e9e49cc094812d0e8600a43f485db160e14ac3a3853b029627ac1d584a9089a045c40780b9058100ae00c80db0f16437c8ed95c1141a1f8c2d382bb0e860a0c0fa819c804700740008015029e009c15e801901b61abc0118005268e013401d81ab136e025c0154023803a1abc00a82bd0b92205c46c88f9009a035200ac01d057a172401186eb002a001440b88d911f200bc35780d4805f007416e82970032036c01186ff0e02005400282bd0b0a002c01285c9102e235c465803f007200dc013801f231e11e40f1994509e20924017803c807f1d0c4ba9383057500e600e82bd0b920054002881711ae232c469886f0032036c00580250f8e0a5c3c280230e021bfc16e83cd0ffa00e45838c95057625d43f287e30b4e00fc10881cd0136437201cd4a70175005600c80db00461c0437f8027003e0b743c5803902ee582400a85a705c2015c13f403980460af400e81cd0b0e48ec46c88f90032036c3c587010dfe1bac16e8039004a00248aa81ea8073231c4d787b30d5e19ac06c4023806e007c00c80db004e0af427b813d0b7a16fc9f180450f164d1c141802500120734ab388d90072008a022c01d004e00dc27b801901b616a416e800b00b6009201fc027003e006406d85eb02ee15e201bc027057a007c00c80db05ba010401b803f03b6200a020c0f901fa03ec37584e9023605dc02080450f1600540298533011e24c40fc8288808b00742e480050016205c01288d9013223e433580ca808300742e485f30b06236411588f9004a) (ReplayFast.packedGroup 3 0x10dc583801305760dfc933820b0079004e00e800900160094000801901b610dc15e85c9000a205c46a8f850006005c032400f803a002415e800d043a00142e4881711a63edc0074011803a003410e8009057a1724001801901b60004bd489010399003e83a81cc801b007400482bd0006000400c80db05ba0ff4c1f818303ca00d437580df28ea053c27680408013000c00c80db001240ac0124009803a006406d8021000a0024583857f0b9a14ac08987c306a60704008843f12321084006814f012a01f401483fa801b007400180010032036c0d59369056247142014009803a0034375801901b6008400280030ba6)) (q (ReplayFast.packedGroup 1 0x7400482bd001a0874000814f009a3b72000c011003a006406d800d043a002415e85c900060004002800b102e161401288d511ae38cc7c2918d001e) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43061 : (runProg 6 (evenMask 217) (s43061,get4 s43061 0) p43061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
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
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h40 h64 h78 h84 h87 h88 h93 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3260 u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z826 u78 78),Z4648,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1620 u87 87) u93 93),Z6046,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z7327 u16 16),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z175 84),Z3614,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u30 Z1103 30),Z4987,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1882,(R Z6605 u40 40),Z1882,Z1882⟩,⟨(R u84 Z2663 84),(R (R Z7500 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z348,Z3843,Z348,Z348⟩,⟨Z1321,(R (R Z5148 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2080,Z6897,Z2080,Z2080⟩,⟨Z2830,(R (R Z7767 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4156 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1443,Z5494,Z1443,Z1443⟩,⟨(R u43 Z2246 43),Z7134,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u20 20),(R (R Z4760 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1731,(R Z6148 u40 40),Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3654,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,Z5048,Z1140,Z1140⟩,⟨Z1950,(R (R Z6687 u64 64) u128 128),Z1950,Z1950⟩,⟨(R u113 Z2714 113),(R Z7591 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u88 Z387 88),Z3878,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R Z1355 u94 94),(R (R Z5164 u14 14) u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2096,Z6935,Z2096,Z2096⟩,⟨Z2869,(R (R Z7829 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z596,(R (R Z4184 u14 14) u78 78),Z596,Z596⟩,⟨(R u84 Z1459 84),Z5630,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 Z2311 45),(R Z7175 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3061⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z972 84),Z4835,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1780,(R Z6262 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2550 113),Z7412,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3712,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R (R Z5090 u14 14) u78 78),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1984,(R Z6758 u40 40),Z1984,Z1984⟩,⟨Z2759,(R (R Z7629 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R Z5180 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2178,(R (R Z6991 u64 64) u128 128),Z2178,Z2178⟩,Z2942⟩,⟨⟨Z724,Z4340,Z724,Z724⟩,⟨(R u30 (R u29 Z1528 29) 30),Z5678,(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R u109 Z2327 109),Z7238,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4915 u14 14) u78 78),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1841,Z6392,Z1841,Z1841⟩,⟨(R u113 Z2613 113),(R Z7462 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3765,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R Z1302 u93 93),(R (R Z5121 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2022,Z6860,Z2022,Z2022⟩,⟨Z2782,(R (R Z7729 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4124 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1414,Z5218,Z1414,Z1414⟩,⟨(R u43 Z2222 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2983⟩,⟨⟨Z773,Z4508,Z773,Z773⟩,⟨Z1582,Z5774,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z830,Z4696,Z830,Z830⟩,⟨(R (R Z1624 u87 87) u93 93),Z6072,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2505 49),(R Z7349 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3618,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u30 Z1113 30),Z4997,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z1888 u108 108),Z6618,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u84 Z2669 84),(R Z7540 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z353,Z3859,Z353,Z353⟩,⟨(R u30 Z1326 30),(R (R Z5152 u14 14) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2084,(R (R Z6916 u64 64) u128 128),Z2084,Z2084⟩,⟨(R Z2837 u87 87),(R Z7803 u40 40),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z565,(R (R Z4164 u14 14) u78 78),Z565,Z565⟩,⟨(R u84 Z1447 84),Z5609,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2250 43),Z7150,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3393,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z921 84),(R (R Z4764 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1756,(R (R Z6168 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),(R (R Z5061 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z1965 u40 40),(R (R Z6700 u64 64) u128 128),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2725 113),Z7607,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3883,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1360,(R (R Z5168 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2101,(R Z6940 u40 40),Z2101,Z2101⟩,⟨Z2878,(R Z7835 u40 40),Z2878,Z2878⟩⟩,⟨⟨Z605,Z4206,Z605,Z605⟩,⟨(R u30 (R u29 Z1471 29) 30),Z5637,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u109 Z2315 109),(R Z7183 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),Z4886,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u43 Z1789 43),(R (R Z6272 u16 16) u40 40),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3719,Z283,Z283⟩,⟨(R u88 Z1243 88),(R (R Z5095 u14 14) u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1990,(R Z6766 u16 16),Z1990,Z1990⟩,⟨Z2769,Z7693,Z2769,Z2769⟩⟩,⟨⟨Z459,(R (R Z4052 u14 14) u78 78),Z459,Z459⟩,⟨Z1397,(R (R Z5184 u14 14) u78 78),Z1397,Z1397⟩,⟨(R Z2202 u108 108),(R (R Z7000 u64 64) u128 128),(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z2957⟩,⟨⟨(R Z748 u16 16),Z4358,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1537 30),Z5705,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2331 45),(R (R Z7247 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨Z139,Z3542,Z139,Z139⟩,⟨Z1042,(R (R Z4919 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1859 u40 40),(R (R Z6446 u64 64) u128 128),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2626,(R Z7468 u40 40),Z2626,Z2626⟩⟩,⟨⟨(R u23 Z310 23),Z3799,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1307,(R (R Z5125 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2032,(R Z6870 u40 40),Z2032,Z2032⟩,⟨Z2786,(R (R Z7747 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4132 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1420,Z5244,Z1420,Z1420⟩,⟨(R u107 Z2232 107),(R Z7055 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2987⟩,⟨⟨Z808,Z4568,Z808,Z808⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5852,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7301 u16 16) u40 40),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4733 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1657,Z6094,Z1657,Z1657⟩,⟨(R u113 Z2509 113),(R (R Z7356 u16 16) u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3633,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1124 88),Z5015,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u45 Z1898 45),(R (R Z6650 u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u84 Z2673 84),(R (R Z7563 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3863,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1341,(R (R Z5156 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2088,(R Z6922 u16 16),Z2088,Z2088⟩,⟨Z2841,(R (R Z7811 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4172 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,Z5613,Z1451,Z1451⟩,⟨(R u45 Z2299 45),(R Z7158 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3412,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z925 84),Z4769,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1771,Z6194,Z1771,Z1771⟩,⟨(R u49 Z2526 49),(R (R Z7386 u16 16) u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1165 23),(R (R Z5066 u14 14) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1970,(R Z6715 u16 16),Z1970,Z1970⟩,⟨Z2737,(R (R Z7617 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u88 Z398 88),Z3976,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1369,(R (R Z5172 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6960,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2887 u128 128),(R (R (R Z7841 u40 40) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z615 u108 108),Z4232,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u30 (R u29 Z1475 29) 30),Z5652,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u109 Z2319 109),Z7191,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3093⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4904 u14 14) u78 78),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u107 Z1815 107),(R Z6286 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z7440,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3756,Z292,Z292⟩,⟨(R u88 Z1247 88),(R (R Z5099 u14 14) u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1994,(R Z6775 u16 16),Z1994,Z1994⟩,⟨Z2774,Z7705,Z2774,Z2774⟩⟩,⟨⟨(R Z484 u14 14),Z4076,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1404,(R (R Z5188 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2206,(R (R Z7021 u64 64) u128 128),Z2206,Z2206⟩,Z2965⟩,⟨⟨Z752,Z4452,Z752,Z752⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5757,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 Z2337 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨Z152,Z3575,Z152,Z152⟩,⟨(R (R Z1090 u87 87) u93 93),Z4960,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1864,Z6526,Z1864,Z1864⟩,⟨Z2640,(R (R (R Z7478 u40 40) u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨Z328,Z3823,Z328,Z328⟩,⟨(R u30 Z1312 30),(R (R Z5130 u14 14) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2044,Z6879,Z2044,Z2044⟩,⟨(R u23 Z2797 23),(R Z7754 u40 40),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4140 u14 14) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1429,Z5257,Z1429,Z1429⟩,⟨(R u107 Z2237 107),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2991⟩,⟨⟨Z812,Z4588,Z812,Z812⟩,⟨(R u23 Z1590 23),(R Z5966 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7307 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4755 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6112,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7370 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3641,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1131,Z5023,Z1131,Z1131⟩,⟨(R u109 Z1925 109),(R (R (R Z6670 u40 40) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),Z7583,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3873,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1348,(R (R Z5160 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2092,(R Z6927 u16 16),Z2092,Z2092⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7819 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4178 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1455,Z5622,Z1455,Z1455⟩,⟨(R u45 Z2307 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z4804,Z936,Z936⟩,⟨Z1775,(R (R Z6230 u64 64) u128 128),Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z251,Z3686,Z251,Z251⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z5070 u14 14) u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z1979,Z6741,Z1979,Z1979⟩,⟨Z2748,(R (R (R Z7622 u40 40) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z411 1),Z4004,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1383,(R (R Z5176 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2173,(R (R Z6970 u64 64) u128 128),Z2173,Z2173⟩,⟨(R u113 Z2928 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4252,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u30 (R u29 Z1521 29) 30),Z5667,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R u109 Z2323 109),Z7200,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4911 u14 14) u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u107 Z1828 107),Z6318,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z7449,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3761,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1278,(R (R Z5117 u14 14) u78 78),Z1278,Z1278⟩,⟨(R Z2017 u40 40),(R (R Z6792 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2778,(R (R Z7711 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z499,Z4108,Z499,Z499⟩,⟨Z1410,(R (R Z5192 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u43 Z2216 43),(R (R (R Z7026 u40 40) u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2975⟩,⟨⟨Z758,Z4492,Z758,Z758⟩,⟨Z1578,Z5763,Z1578,Z1578⟩,⟨(R u109 Z2360 109),(R (R Z7289 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u30 Z3178 30)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3585,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1095,Z4982,Z1095,Z1095⟩,⟨Z1870,Z6550,Z1870,Z1870⟩,⟨Z2659,(R (R Z7487 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,⟨Z1317,(R (R Z5134 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2076,(R (R Z6883 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2818,Z7759,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4150 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1437 u20 20),Z5312,(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R (R u107 Z2241 107) u108 108),(R (R Z7106 u64 64) u128 128),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,Z2995⟩,⟨⟨Z822,Z4608,Z822,Z822⟩,⟨Z1605,Z6014,Z1605,Z1605⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7322 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3261 u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z827 u78 78),Z4678,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1621 u93 93),Z6048,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2485 u128 128),(R Z7328 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z176,Z3615,Z176,Z176⟩,⟨(R u30 Z1104 30),Z4988,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z1884 u108 108),Z6610,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u84 Z2664 84),Z7512,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z349 u87 87),Z3848,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1323,(R (R Z5149 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2081,(R Z6901 u16 16),Z2081,Z2081⟩,⟨Z2834,(R Z7797 u40 40),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4158 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u84 Z1444 84),Z5588,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2247 43),Z7135,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R (R Z4761 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1742,Z6158,Z1742,Z1742⟩,⟨(R u113 Z2518 113),(R (R Z7377 u16 16) u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1146 u94 94),Z5054,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1962,Z6694,Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z7593,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z388,Z3880,Z388,Z388⟩,⟨(R Z1356 u94 94),(R (R Z5165 u14 14) u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2098,Z6936,Z2098,Z2098⟩,⟨(R u88 Z2870 88),(R (R Z7831 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z597,(R (R Z4186 u14 14) u78 78),Z597,Z597⟩,⟨Z1462,Z5634,Z1462,Z1462⟩,⟨(R u45 Z2312 45),(R Z7177 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3067⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,Z4836,Z982,Z982⟩,⟨Z1781,(R Z6264 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2551 113),Z7415,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3713,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5092 u14 14) u78 78),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1985,Z6760,Z1985,Z1985⟩,⟨Z2762,(R (R Z7631 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5181 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2198,Z6993,Z2198,Z2198⟩,Z2946⟩,⟨⟨Z736,Z4350,Z736,Z736⟩,⟨(R u30 Z1530 30),Z5685,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2328 109),Z7240,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4916 u14 14) u78 78),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1847,(R (R Z6398 u64 64) u128 128),Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z7463,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3773,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1304,(R (R Z5122 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2026,(R (R Z6862 u64 64) u128 128),Z2026,Z2026⟩,⟨Z2783,(R (R Z7731 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4129 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,Z5221,Z1416,Z1416⟩,⟨(R u43 Z2223 43),Z7049,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2984⟩,⟨⟨Z774,Z4512,Z774,Z774⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5777,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7297 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4708,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,Z6074,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R Z7351 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3619,Z180,Z180⟩,⟨Z1114,Z4999,Z1114,Z1114⟩,⟨(R Z1889 u108 108),(R (R Z6626 u64 64) u128 128),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u84 Z2670 84),(R Z7554 u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,⟨Z1327,(R (R Z5153 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2085,(R Z6917 u16 16),Z2085,Z2085⟩,⟨(R Z2838 u87 87),(R Z7805 u40 40),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z567,(R (R Z4166 u14 14) u78 78),Z567,Z567⟩,⟨(R u84 Z1448 84),Z5610,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2251 43),(R (R Z7151 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3394,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z922 84),(R (R Z4765 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1768,(R Z6170 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R (R Z7383 u16 16) u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3674,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1162 23),(R (R Z5063 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z1966 u40 40),(R (R Z6706 u64 64) u128 128),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2726 113),Z7608,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3884,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1362,(R (R Z5169 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6942,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2879 88),(R (R (R Z7836 u40 40) u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z608,Z4208,Z608,Z608⟩,⟨(R u30 (R u29 Z1472 29) 30),Z5649,(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u109 Z2316 109),(R Z7184 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3076⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),Z4887,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u43 Z1801 43),(R Z6274 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2555 113),Z7434,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z3722,Z285,Z285⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z5096 u14 14) u78 78),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z1991,(R Z6769 u16 16),Z1991,Z1991⟩,⟨Z2770,Z7694,Z2770,Z2770⟩⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,⟨Z1398,(R (R Z5185 u14 14) u78 78),Z1398,Z1398⟩,⟨(R Z2203 u108 108),Z7012,(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z2958⟩,⟨⟨(R Z749 u16 16),Z4364,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 (R Z1545 u14 14) 30),Z5753,(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u45 Z2332 45),Z7255,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨Z141,Z3543,Z141,Z141⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z4920 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R Z1860 u40 40),(R (R Z6448 u64 64) u128 128),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2628,(R (R Z7473 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u23 Z314 23),Z3800,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u30 Z1308 30),(R (R Z5126 u14 14) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2035,(R (R (R Z6873 u40 40) u64 64) u128 128),Z2035,Z2035⟩,⟨Z2787,(R Z7748 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R Z4137 u14 14) u78 78),Z512,Z512⟩,⟨Z1423,Z5245,Z1423,Z1423⟩,⟨(R u107 Z2233 107),(R Z7058 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2988⟩,⟨⟨Z809,Z4572,Z809,Z809⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5854,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4738,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1659 88),(R (R Z6098 u64 64) u128 128),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2510 113),(R Z7358 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3635,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 Z1125 88),Z5016,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z1905 45),(R Z6658 u40 40),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u84 Z2674 84),Z7578,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3864,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1342,(R (R Z5157 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2089,(R Z6924 u16 16),Z2089,Z2089⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7814 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4174 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1452,Z5614,Z1452,Z1452⟩,⟨(R u45 Z2300 45),(R Z7160 u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3415,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z4781,Z926,Z926⟩,⟨Z1772,Z6206,Z1772,Z1772⟩,⟨(R u49 Z2527 49),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1166 23),(R (R Z5067 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1972,(R Z6725 u40 40),Z1972,Z1972⟩,⟨Z2742,(R Z7618 u40 40),Z2742,Z2742⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z3978 u14 14) u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1371,(R (R Z5173 u14 14) u78 78),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6963,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R (R (R Z7842 u40 40) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z616 u108 108),Z4236,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u29 Z1477 29),Z5663,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z7192,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1025 84),(R (R Z4906 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u107 Z1818 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2574,Z7441,Z2574,Z2574⟩⟩,⟨⟨(R Z294 u78 78),Z3758,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z5100 u14 14) u78 78),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z1995,(R Z6776 u16 16),Z1995,Z1995⟩,⟨Z2775,(R Z7706 u40 40),Z2775,Z2775⟩⟩,⟨⟨Z488,Z4084,Z488,Z488⟩,⟨Z1407,(R (R Z5189 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u43 Z2212 43),(R Z7022 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2968⟩,⟨⟨Z753,Z4456,Z753,Z753⟩,⟨(R u29 Z1575 29),Z5760,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2356 109),(R Z7278 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3158⟩⟩,⟨⟨⟨Z159,Z3578,Z159,Z159⟩,⟨(R Z1091 u87 87),Z4961,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1866,(R (R Z6530 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2645,(R (R Z7482 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z330,Z3826,Z330,Z330⟩,⟨(R u30 Z1313 30),(R (R Z5131 u14 14) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2046,(R (R Z6880 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u23 Z2807 23),(R Z7755 u40 40),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4142 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1432,Z5276,Z1432,Z1432⟩,⟨(R u107 Z2238 107),Z7078,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2992⟩,⟨⟨Z813,Z4592,Z813,Z813⟩,⟨Z1591,Z5990,Z1591,Z1591⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7316 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,(R (R Z4756 u14 14) u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6116,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2514 113),(R Z7372 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z3649,Z189,Z189⟩,⟨(R u88 Z1133 88),Z5042,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1930 109),Z6674,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z7584,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,Z3874,Z383,Z383⟩,⟨Z1349,(R (R Z5161 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2093,(R Z6928 u16 16),Z2093,Z2093⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7821 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4179 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1456 84),Z5623,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2308 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z4805,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1776,(R Z6234 u16 16),Z1776,Z1776⟩,⟨(R u49 Z2531 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z263,Z3688,Z263,Z263⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z5071 u14 14) u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z1980,(R Z6742 u40 40),Z1980,Z1980⟩,⟨Z2749,Z7623,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z414 1),Z4012,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1384,(R (R Z5177 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2175,Z6984,Z2175,Z2175⟩,⟨(R u113 Z2930 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4322,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R u29 Z1523 29) 30),Z5668,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u109 Z2324 109),(R (R Z7201 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),(R (R Z4912 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u107 Z1830 107),Z6340,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),Z7450,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3762,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1283,(R (R Z5118 u14 14) u78 78),Z1283,Z1283⟩,⟨(R Z2018 u40 40),(R Z6812 u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2779,(R Z7719 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z500,Z4116,Z500,Z500⟩,⟨Z1411,Z5213,Z1411,Z1411⟩,⟨(R u43 Z2217 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2976⟩,⟨⟨Z764,Z4496,Z764,Z764⟩,⟨Z1579,Z5764,Z1579,Z1579⟩,⟨(R u109 Z2361 109),(R (R Z7291 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3591,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u30 Z1100 30),Z4983,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1875,Z6554,Z1875,Z1875⟩,⟨Z2660,(R (R Z7488 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z341,Z3830,Z341,Z341⟩,⟨(R u30 Z1318 30),(R (R Z5135 u14 14) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2077,Z6886,Z2077,Z2077⟩,⟨Z2819,(R (R Z7762 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4151 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1440,Z5435,Z1440,Z1440⟩,⟨(R u43 Z2243 43),Z7118,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2996⟩,⟨⟨Z823,Z4620,Z823,Z823⟩,⟨Z1608,(R (R Z6026 u64 64) u128 128),Z1608,Z1608⟩,⟨Z2476,(R Z7324 u16 16),Z2476,Z2476⟩,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3262 u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z828,Z4680,Z828,Z828⟩,⟨(R (R Z1622 u87 87) u93 93),Z6058,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R (R Z2486 u108 108) u128 128),(R Z7330 u16 16),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z177 84),Z3616,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1105,Z4989,Z1105,Z1105⟩,⟨(R Z1885 u108 108),Z6614,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2665,(R Z7525 u40 40),Z2665,Z2665⟩⟩,⟨⟨(R Z350 u87 87),Z3854,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1324 30),(R (R Z5150 u14 14) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2082,Z6902,Z2082,Z2082⟩,⟨(R Z2835 u87 87),Z7800,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4160 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1445,Z5595,Z1445,Z1445⟩,⟨(R u43 Z2248 43),(R Z7146 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨Z908,(R (R Z4762 u14 14) u78 78),Z908,Z908⟩,⟨Z1754,Z6160,Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R Z7379 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3658,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1159 23),(R (R Z5058 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1963,(R (R Z6697 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u113 Z2719 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3881,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1358 u94 94),(R (R Z5166 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2099,Z6938,Z2099,Z2099⟩,⟨(R u88 Z2873 88),(R Z7833 u40 40),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z602,(R (R Z4188 u14 14) u78 78),Z602,Z602⟩,⟨(R u30 (R u29 Z1467 29) 30),Z5635,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u109 Z2313 109),(R Z7180 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z988 u87 87),Z4837,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1782,(R Z6266 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z7417 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,Z3716,Z276,Z276⟩,⟨(R u88 Z1241 88),(R (R Z5093 u14 14) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1988,(R (R Z6763 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2763,(R (R Z7632 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R (R Z5182 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2199,Z6996,Z2199,Z2199⟩,Z2947⟩,⟨⟨(R Z746 u16 16),Z4354,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1532 30),Z5695,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨Z2329,Z7244,Z2329,Z2329⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3538,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4917 u14 14) u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1853,(R Z6428 u40 40),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z7464,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3793,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1305 u93 93),(R (R Z5123 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2028,(R Z6863 u40 40),Z2028,Z2028⟩,⟨Z2784,(R (R Z7732 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4130 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1417,Z5235,Z1417,Z1417⟩,⟨(R u43 Z2224 43),(R Z7053 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2985⟩,⟨⟨Z775,Z4556,Z775,Z775⟩,⟨(R u29 Z1584 29),Z5802,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7299 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4716,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u30 Z1626 30),Z6082,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2507 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3620,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u30 Z1115 30),Z5000,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1890,(R (R Z6628 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2671,(R (R (R Z7556 u40 40) u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3861,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1336,(R (R Z5154 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2086,(R Z6918 u16 16),Z2086,Z2086⟩,⟨(R Z2839 u87 87),(R (R (R Z7807 u40 40) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z573,(R (R Z4168 u14 14) u78 78),Z573,Z573⟩,⟨Z1449,Z5611,Z1449,Z1449⟩,⟨(R u43 Z2252 43),(R Z7152 u40 40),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z923 84),(R (R Z4766 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1769,Z6174,Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R (R Z7384 u16 16) u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1163 23),(R (R Z5064 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z1967 u40 40),(R (R Z6708 u64 64) u128 128),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2731,(R (R Z7611 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u88 Z395 88),Z3885,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1365,(R (R Z5170 u14 14) u78 78),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6945 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u88 Z2882 88),(R Z7838 u40 40),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z613 u108 108),Z4216,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z5650,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u109 Z2317 109),(R Z7185 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4891,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u43 Z1802 43),(R Z6278 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2556 113),Z7436,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z3733,Z286,Z286⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5097 u14 14) u78 78),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1992,(R Z6771 u16 16),Z1992,Z1992⟩,⟨Z2771,Z7695,Z2771,Z2771⟩⟩,⟨⟨Z475,Z4062,Z475,Z475⟩,⟨Z1401,(R (R Z5186 u14 14) u78 78),Z1401,Z1401⟩,⟨(R Z2204 u108 108),(R (R Z7015 u64 64) u128 128),(R Z2204 u108 108),(R Z2204 u108 108)⟩,Z2959⟩,⟨⟨Z750,Z4424,Z750,Z750⟩,⟨Z1572,Z5754,Z1572,Z1572⟩,⟨(R u45 Z2334 45),(R (R Z7256 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z146,Z3553,Z146,Z146⟩,⟨Z1078,Z4930,Z1078,Z1078⟩,⟨(R Z1862 u40 40),Z6506,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2633,(R Z7475 u40 40),Z2633,Z2633⟩⟩,⟨⟨(R u23 Z317 23),Z3813,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1309,(R (R Z5128 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2041,Z6874,Z2041,Z2041⟩,⟨Z2795,Z7749,Z2795,Z2795⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4138 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1425,Z5248,Z1425,Z1425⟩,⟨(R u107 Z2234 107),(R Z7060 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2989⟩,⟨⟨Z810,Z4582,Z810,Z810⟩,⟨(R u29 Z1588 29),Z5954,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7305 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4751 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1668 88),(R Z6106 u16 16),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2511 113),(R Z7360 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3637,Z185,Z185⟩,⟨Z1127,Z5017,Z1127,Z1127⟩,⟨(R u109 Z1918 109),(R Z6660 u40 40),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,Z7580,Z2675,Z2675⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨Z1343,(R (R Z5158 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2090,(R Z6925 u16 16),Z2090,Z2090⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7816 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4176 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1453 84),Z5615,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2301 45),(R (R (R Z7162 u40 40) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z4782,Z927,Z927⟩,⟨Z1773,Z6218,Z1773,Z1773⟩,⟨(R u49 Z2528 49),(R Z7388 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3683,Z244,Z244⟩,⟨(R u23 Z1167 23),(R (R Z5068 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1973,(R (R Z6730 u64 64) u128 128),Z1973,Z1973⟩,⟨Z2745,(R Z7619 u40 40),Z2745,Z2745⟩⟩,⟨⟨Z401,(R (R Z3980 u14 14) u78 78),Z401,Z401⟩,⟨Z1381,(R (R Z5174 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6965 u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z617 u108 108),Z4240,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u29 Z1492 29),Z5664,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2321 109),Z7195,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4908 u14 14) u78 78),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u107 Z1819 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z7442,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3759,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,(R (R Z5101 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1996,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1996,Z1996⟩,⟨Z2776,Z7707,Z2776,Z2776⟩⟩,⟨⟨Z489,Z4088,Z489,Z489⟩,⟨Z1408,(R (R Z5190 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u43 Z2213 43),(R Z7023 u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2971⟩,⟨⟨Z755,Z4476,Z755,Z755⟩,⟨(R u29 Z1576 29),Z5761,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z7282 u40 40) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u30 Z3167 30)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3579,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1093 u93 93),Z4979,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1867,Z6542,Z1867,Z1867⟩,⟨(R Z2651 u20 20),Z7484,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z331,Z3827,Z331,Z331⟩,⟨(R u30 Z1314 30),(R (R Z5132 u14 14) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2047,Z6881,Z2047,Z2047⟩,⟨Z2815,(R Z7756 u40 40),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4144 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1434 u20 20),Z5295,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2239 107),(R (R Z7081 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2993⟩,⟨⟨Z820,Z4600,Z820,Z820⟩,⟨(R u23 Z1592 23),Z5998,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3357,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z904 u20 20),(R (R Z4758 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6120,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7373 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3652,Z194,Z194⟩,⟨(R u88 Z1134 88),Z5044,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1931 109),(R (R Z6685 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z384,Z3875,Z384,Z384⟩,⟨Z1353,(R (R Z5162 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2094,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2094,Z2094⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z7822 u40 40) u64 64) u128 128),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z592,(R (R Z4180 u14 14) u78 78),Z592,Z592⟩,⟨(R u84 Z1457 84),Z5624,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2309 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z970 84),Z4806,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1778,(R Z6238 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3707,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z5072 u14 14) u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z1981,Z6746,Z1981,Z1981⟩,⟨Z2750,(R (R Z7626 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,(R (R Z5178 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2176,(R Z6986 u40 40),Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4334,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 (R u29 Z1524 29) 30),Z5669,(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R u109 Z2325 109),(R (R Z7214 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1030 84),(R (R Z4913 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1833,(R (R Z6346 u64 64) u128 128),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z7451,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3763,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1284,(R (R Z5119 u14 14) u78 78),Z1284,Z1284⟩,⟨(R Z2020 u40 40),(R (R Z6817 u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2780,(R (R (R Z7722 u40 40) u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z501,Z4120,Z501,Z501⟩,⟨Z1412,Z5214,Z1412,Z1412⟩,⟨(R u43 Z2218 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2978⟩,⟨⟨Z767,Z4500,Z767,Z767⟩,⟨(R u23 Z1580 23),Z5767,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2363 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3189⟩⟩,⟨⟨⟨Z172,Z3601,Z172,Z172⟩,⟨Z1101,Z4985,Z1101,Z1101⟩,⟨Z1876,Z6562,Z1876,Z1876⟩,⟨(R u84 Z2661 84),Z7493,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z344,Z3831,Z344,Z344⟩,⟨(R u30 Z1319 30),(R (R Z5136 u14 14) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2078,Z6887,Z2078,Z2078⟩,⟨Z2821,Z7764,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4152 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u84 Z1441 84),Z5441,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u43 Z2244 43),Z7125,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2997⟩,⟨⟨(R Z824 u78 78),Z4636,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1617,Z6032,Z1617,Z1617⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7325 u16 16),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z829 u78 78),Z4692,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1623 u87 87),Z6062,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2496 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z178,Z3617,Z178,Z178⟩,⟨(R u30 Z1112 30),Z4992,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1887 u108 108),Z6616,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2666,Z7527,Z2666,Z2666⟩⟩,⟨⟨(R Z351 u87 87),Z3858,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1325 30),(R (R Z5151 u14 14) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2083,Z6910,Z2083,Z2083⟩,⟨(R Z2836 u87 87),(R (R Z7802 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z559,(R (R Z4162 u14 14) u78 78),Z559,Z559⟩,⟨Z1446,Z5608,Z1446,Z1446⟩,⟨(R u43 Z2249 43),Z7149,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z920 84),(R (R Z4763 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1755,(R (R Z6166 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2520 113),(R Z7380 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),(R (R Z5060 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z1964 u40 40),(R (R Z6698 u64 64) u128 128),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2720 113),(R Z7606 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z390,Z3882,Z390,Z390⟩,⟨(R Z1359 u94 94),(R (R Z5167 u14 14) u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2100,Z6939,Z2100,Z2100⟩,⟨(R u88 Z2876 88),(R Z7834 u40 40),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z603,Z4204,Z603,Z603⟩,⟨(R u30 (R u29 Z1468 29) 30),Z5636,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u109 Z2314 109),(R Z7181 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4848,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1784,(R (R Z6270 u16 16) u40 40),Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z7419,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3718,Z277,Z277⟩,⟨(R u88 Z1242 88),(R (R Z5094 u14 14) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1989,(R Z6764 u16 16),Z1989,Z1989⟩,⟨Z2768,Z7689,Z2768,Z2768⟩⟩,⟨⟨Z455,(R (R Z4050 u14 14) u78 78),Z455,Z455⟩,⟨Z1393,(R (R Z5183 u14 14) u78 78),Z1393,Z1393⟩,⟨Z2201,Z6997,Z2201,Z2201⟩,Z2949⟩,⟨⟨(R Z747 u16 16),Z4356,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1534 30),Z5697,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2330 45),Z7246,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1039 84),(R (R Z4918 u14 14) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1858 u40 40),Z6440,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2617 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,Z3794,Z309,Z309⟩,⟨(R Z1306 u93 93),(R (R Z5124 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2029,(R (R Z6868 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2785,Z7744,Z2785,Z2785⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4131 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1419,Z5240,Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R Z7054 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2986⟩,⟨⟨Z776,Z4560,Z776,Z776⟩,⟨(R u29 Z1585 29),Z5814,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7300 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4732,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6086,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7354 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3632,Z182,Z182⟩,⟨(R u88 Z1122 88),Z5013,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 Z1892 45),Z6638,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2672 84),(R (R Z7560 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3862,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1337,(R (R Z5155 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2087,(R Z6919 u16 16),Z2087,Z2087⟩,⟨Z2840,Z7809,Z2840,Z2840⟩⟩,⟨⟨Z579,(R (R Z4170 u14 14) u78 78),Z579,Z579⟩,⟨(R u84 Z1450 84),Z5612,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2298 45),(R (R Z7157 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z924 84),(R (R Z4767 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1770,Z6190,Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R (R Z7385 u16 16) u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1164 23),(R (R Z5065 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z1969 u40 40),(R (R Z6710 u64 64) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2734,(R Z7612 u40 40),Z2734,Z2734⟩⟩,⟨⟨(R u88 Z396 88),Z3886,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1368,(R (R Z5171 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2885 88),(R (R (R Z7839 u40 40) u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z614 u108 108),Z4220,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u30 (R u29 Z1474 29) 30),Z5651,(R u30 (R u29 Z1474 29) 30),(R u30 (R u29 Z1474 29) 30)⟩,⟨(R u109 Z2318 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨Z87,Z3467,Z87,Z87⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4901,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1807,(R Z6282 u16 16),Z1807,Z1807⟩,⟨(R u113 Z2557 113),Z7439,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3735,Z289,Z289⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z5098 u14 14) u78 78),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z1993,(R Z6774 u16 16),Z1993,Z1993⟩,⟨Z2772,(R (R Z7696 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R Z480 u14 14),Z4072,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1403,(R (R Z5187 u14 14) u78 78),Z1403,Z1403⟩,⟨(R Z2205 u108 108),(R Z7016 u40 40),(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z2962⟩,⟨⟨Z751,Z4432,Z751,Z751⟩,⟨(R u29 Z1573 29),Z5755,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2335 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z148,Z3572,Z148,Z148⟩,⟨(R (R Z1089 u87 87) u93 93),Z4957,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1863 u40 40),Z6518,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2639,(R Z7476 u40 40),Z2639,Z2639⟩⟩,⟨⟨(R u23 Z320 23),Z3817,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1310,(R (R Z5129 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2043,(R (R Z6877 u64 64) u128 128),Z2043,Z2043⟩,⟨(R u23 Z2796 23),(R (R Z7753 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4139 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1426,Z5253,Z1426,Z1426⟩,⟨(R u107 Z2235 107),(R Z7061 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2990⟩,⟨⟨Z811,Z4584,Z811,Z811⟩,⟨(R u23 Z1589 23),Z5956,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2435,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2435,Z2435⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4753 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z6108 u16 16),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2512 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3639,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1128,Z5018,Z1128,Z1128⟩,⟨(R u109 Z1924 109),(R Z6664 u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z7582 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z381,Z3868,Z381,Z381⟩,⟨Z1347,(R (R Z5159 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2091,(R (R Z6926 u16 16) u40 40),Z2091,Z2091⟩,⟨(R (R Z2863 u24 24) u40 40),(R Z7818 u40 40),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨Z589,(R (R Z4177 u14 14) u78 78),Z589,Z589⟩,⟨(R u84 Z1454 84),Z5616,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2306 45),(R (R Z7166 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z4800,Z934,Z934⟩,⟨Z1774,Z6226,Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z3684,Z247,Z247⟩,⟨(R u23 Z1168 23),(R (R Z5069 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1975,Z6731,Z1975,Z1975⟩,⟨Z2746,(R Z7620 u40 40),Z2746,Z2746⟩⟩,⟨⟨Z406,Z4000,Z406,Z406⟩,⟨Z1382,(R (R Z5175 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2155,Z6967,Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨(R u30 (R u29 Z1520 29) 30),Z5666,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u109 Z2322 109),Z7197,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4909 u14 14) u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u107 Z1827 107),Z6306,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z3760,Z296,Z296⟩,⟨(R u29 Z1255 29),(R (R Z5115 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2015,Z6789,Z2015,Z2015⟩,⟨Z2777,Z7708,Z2777,Z2777⟩⟩,⟨⟨Z495,Z4100,Z495,Z495⟩,⟨Z1409,(R (R Z5191 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u43 Z2214 43),(R Z7024 u40 40),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2973⟩,⟨⟨Z756,Z4480,Z756,Z756⟩,⟨(R u23 Z1577 23),Z5762,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2358 109),(R (R Z7286 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u30 Z3176 30)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3582,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4981,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1869,(R Z6545 u40 40),Z1869,Z1869⟩,⟨(R Z2652 u20 20),(R (R Z7485 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z333,Z3828,Z333,Z333⟩,⟨Z1315,(R (R Z5133 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2048,(R (R Z6882 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2816,(R (R (R Z7758 u40 40) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4149 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1435 u20 20),Z5296,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2240 107),Z7092,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2994⟩,⟨⟨Z821,Z4604,Z821,Z821⟩,⟨Z1604,Z6002,Z1604,Z1604⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7321 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z905 u20 20),(R (R Z4759 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6145 u40 40),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7374 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3653,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1137 88),Z5045,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1943,(R (R Z6686 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7589,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,Z3876,Z386,Z386⟩,⟨(R Z1354 u94 94),(R (R Z5163 u14 14) u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2095,Z6933,Z2095,Z2095⟩,⟨Z2867,(R (R Z7826 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z594,(R (R Z4182 u14 14) u78 78),Z594,Z594⟩,⟨Z1458,Z5629,Z1458,Z1458⟩,⟨(R u45 Z2310 45),(R Z7173 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3054⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z971 84),Z4810,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1779,(R Z6254 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3708,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5089 u14 14) u78 78),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1982,(R (R Z6747 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2754,Z7628,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z437 65),Z4020,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1387,(R (R Z5179 u14 14) u78 78),Z1387,Z1387⟩,⟨Z2177,Z6988,Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4338,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u30 (R u29 Z1526 29) 30),Z5671,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u109 Z2326 109),(R (R Z7226 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1031 84),(R (R Z4914 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1837,Z6386,Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,⟨(R Z1301 u93 93),(R (R Z5120 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R Z2021 u40 40),(R Z6857 u40 40),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2781,(R (R Z7726 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z505,(R (R Z4122 u14 14) u78 78),Z505,Z505⟩,⟨Z1413,Z5215,Z1413,Z1413⟩,⟨(R u43 Z2221 43),(R (R Z7035 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2979⟩,⟨⟨Z772,Z4504,Z772,Z772⟩,⟨(R u23 Z1581 23),Z5770,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3201⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3613,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1102,Z4986,Z1102,Z1102⟩,⟨Z1879,(R (R Z6566 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2662,(R Z7495 u40 40),Z2662,Z2662⟩⟩,⟨⟨(R Z347 u87 87),Z3832,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1320 30),(R (R Z5137 u14 14) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2079,Z6888,Z2079,Z2079⟩,⟨Z2827,(R (R Z7765 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4154 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1442,Z5451,Z1442,Z1442⟩,⟨(R u43 Z2245 43),Z7133,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2998⟩,⟨⟨(R Z825 u78 78),Z4644,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1619 u87 87) u93 93),Z6034,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2483 u108 108),(R (R Z7326 u16 16) u40 40),(R Z2483 u108 108),(R Z2483 u108 108)⟩,(R Z3258 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43061 ok43061)
