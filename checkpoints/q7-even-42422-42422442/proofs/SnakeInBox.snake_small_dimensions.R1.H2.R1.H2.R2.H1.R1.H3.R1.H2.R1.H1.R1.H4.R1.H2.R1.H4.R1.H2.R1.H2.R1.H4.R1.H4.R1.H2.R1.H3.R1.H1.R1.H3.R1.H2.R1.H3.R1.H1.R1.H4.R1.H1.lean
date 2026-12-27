import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s37626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 130852890460196) (lf 57349)) (node (lf 123708011454609) (lf 878307492533633076) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167502018) (lf 9371756724247253647390) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 116009215361044) (lf 942181) (lf 942181))) (node (node (lf 4899086345) (lf 3244351) (lf 129755526299716) (lf 4899086345)) (node (lf 57727649128485) (lf 1135030264486920288) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 1080969474959999016) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 15570985064) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593097067841052682) (lf 3244397) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 130854635782286) (lf 8265060158517142978576) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912724066449) (lf 7379562419573154644020) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192058063) (lf 8707502790911056789516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5704687637) (lf 109964249595932) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751532957843482) (lf 954865381221548060) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777877) (lf 9371873836529263165504) (lf 1777877) (lf 1777877)) (node (lf 16980599027) (lf 93468420816916) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597579) (lf 3522841) (lf 8707745999584586399782) (lf 1597579)) (node (lf 29140078370853) (lf 131954483085370) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 9298023791147809767454) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1310803) (lf 1990891) (lf 1990891))) (node (node (lf 900812294115631236) (lf 3162443) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 127554691580040) (lf 864770297587531792) (lf 127554691580040) (lf 127554691580040)) (node (lf 121509793800333) (lf 9298167911833444024360) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742795) (lf 76974940848136) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 810734797835190300) (lf 12148170899) (lf 12148170899)) (node (lf 1990867) (lf 1080987067951611956) (lf 1990867) (lf 1990867)) (node (lf 16175177961) (lf 7231871351402665394188) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671546503) (lf 756691601501478942) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 1135017065582231580) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 9298167929425630068808) (lf 1827019) (lf 1827019)) (node (lf 16980599021) (lf 936838893184614436) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 127550328602672) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 918844288233209928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 9298167906335885885470) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 950373881590972452) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559947) (lf 3391829) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055131661) (lf 7084306408210998558736) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 1080966176693501996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792233005) (lf 1062937482117349384) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 107212987195422) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 918826688060915740) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 1080973874214535226) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329300565) (lf 129751768203276) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080595979) (lf 954870333990141982) (lf 2080595979) (lf 2080595979)) (node (lf 2089151) (lf 131956428505116) (lf 2089151) (lf 2089151)) (node (lf 8389369941) (lf 1080987069696442446) (lf 8389369941) (lf 8389369941)) (node (lf 17114833121) (lf 114359947362360) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 134152364916786) (lf 9597689991)) (node (lf 1892519) (lf 1144027568137027662) (lf 1892519) (lf 1892519)) (node (lf 5167996939) (lf 7822230227550390878248) (lf 5167996939) (lf 5167996939)) (node (lf 7449927751) (lf 116012436029488) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787525) (lf 3473761) (lf 112709673787525) (lf 112709673787525)) (node (lf 129753983303820) (lf 7822257235954015617040) (lf 129753983303820) (lf 129753983303820)) (node (lf 44535388905489) (lf 8265096202707324796972) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 1062924286098276360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1204243) (lf 131954482741264) (lf 1204243) (lf 1204243)) (node (lf 12013854871) (lf 1135001672419213340) (lf 12013854871) (lf 12013854871)) (node (lf 1777863) (lf 7527172407557188288576) (lf 1777863) (lf 1777863)) (node (lf 16443416757) (lf 936826793187737614) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960965571011592206) (lf 900827139132686376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 9297915704756752678942) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 74772361117704) (lf 1843423) (lf 1843423)) (node (lf 16175079617) (lf 8560036937906308562980) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 8781713118765142343716) (lf 77978150488493595035746308)) (node (lf 1008911880453079184) (lf 1008913530995081268) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 7600896314765679738910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843811) (lf 14161182740) (lf 843811) (lf 843811))) (node (node (lf 92918464454791) (lf 3440961) (lf 129757942218856) (lf 92918464454791)) (node (lf 31339370061833) (lf 138554572824700) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939107644646129676) (lf 1080973873006575656) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145189) (lf 15973638254) (lf 16175145189) (lf 16175145189))) (node (node (lf 113809185431691) (lf 3211631) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605713) (lf 8265096187314162008080) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353737) (lf 1080969475765305396) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 10738565132) (lf 16175194319) (lf 16175194319))) (node (node (lf 98966046916740) (lf 116553869975580) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001528610987) (lf 1144016568389681180) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 9371900858127027437632) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 936830091722686484) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1089541) (lf 3473693) (lf 882798990016774186) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 900827140743299136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259970569) (lf 1080973872335487006) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 122609506451536) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 3490125) (lf 2885804043) (lf 2885804043)) (node (lf 10994736881380184383522) (lf 131951059238928) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8117504253868195217548) (lf 9372080988917983051816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7181262891) (lf 78074452492296) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 12550824083) (lf 918821190502694940) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 1144046258828066868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587536) (lf 8707628891700623392780) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825377289) (lf 837756396002107422) (lf 3825377289) (lf 3825377289)) (node (lf 12953575611) (lf 1008918473160097820) (lf 12953575611) (lf 12953575611)) (node (lf 2056403) (lf 7822347340931912024140) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703836) (lf 93469226237994) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 15570108464) (lf 11074117765)) (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 9372080983420424912926) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 116009617260582) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964941) (lf 1080956279209656336) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 7600923344060025405484) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 90169080578056) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114908697059465) (lf 711647908310794256) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716797751741530132) (lf 131952669949980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 974937) (lf 9371864826031473524794) (lf 974937) (lf 974937)) (node (lf 13724904574675183108148) (lf 8707529813608332689422) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12550660251) (lf 1008913529518686238) (lf 12550660251) (lf 12550660251)) (node (lf 35738356228145) (lf 139654083887132) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369885) (lf 9371954912317672259668) (lf 8389369885) (lf 8389369885)) (node (lf 2089153) (lf 13959954512) (lf 2089153) (lf 2089153)))) (node (node (node (lf 10134610055) (lf 3227955) (lf 15570108472) (lf 10134610055)) (node (lf 26940786663461) (lf 131955623100451) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 7084387486198430908456) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 1728568) (lf 15638257831) (lf 15638257831))) (node (node (lf 918813498284261508) (lf 3162467) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11476983951) (lf 9371783738148436525072) (lf 11476983951) (lf 11476983951)) (node (lf 12396644407632502292496) (lf 1080987067414741036) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9298240007368015970476) (lf 107761266884616) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10134659219) (lf 92369915805724) (lf 10134659219) (lf 10134659219)) (node (lf 11946737814) (lf 900818886352863260) (lf 11946737814) (lf 11946737814)) (node (lf 1827015) (lf 9298059838636526469184) (lf 1827015) (lf 1827015)) (node (lf 8523800691) (lf 107761669537806) (lf 8523800691) (lf 8523800691))) (node (node (lf 88521357615255) (lf 864785697394393132) (lf 88521357615255) (lf 88521357615255)) (node (lf 42336097181701) (lf 7527046288075924013086) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843297) (lf 1044951121154342920) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 90163711967268) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1044926379994775590) (lf 1335429)) (node (lf 319523) (lf 864793393975787578) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 9297996769550045495326) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 1062965520469164052) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499205) (lf 3178821) (lf 8781713136357328388164) (lf 110510650499205)) (node (lf 92919941079177) (lf 139654084452478) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 1080976072029863976) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241449) (lf 1071984268823871592) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671497359) (lf 3342703) (lf 10671497359) (lf 10671497359)) (node (lf 1369121227708629008) (lf 1080987065535692816) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8855446076609906966728) (lf 7822338320538517733428) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718415) (lf 6272631652368769122316) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087049461892) (lf 123158389325852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998078634) (lf 954868679756480540) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 614427) (lf 1135039060378615872) (lf 614427) (lf 614427)) (node (lf 9372081034555501134010) (lf 129752305074196) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 114360618450986) (lf 4630585349)) (node (lf 125905692598437) (lf 954870336271843392) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527523827993837576) (lf 1080976071358775326) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726437) (lf 90165523906596) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 6641539514444890226704) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 7822230229749414133804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 81372987424776) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 3539325) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 131951998779420) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 7600923351756606799930) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896947) (lf 936825693676109836) (lf 7986896947) (lf 7986896947))) (node (node (lf 1261056277933637640) (lf 878307491057238046) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953575583) (lf 1008919572671741980) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 9298113888429124780108) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902398014) (lf 107762877497392) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221798021) (lf 3162411) (lf 1062957271447273520) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 954875276826345539) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769540) (lf 7822194198753371848744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 1071972720931880998) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 1080958478232944656) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 9298023798844391161900) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 91268592222216) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114909770817677) (lf 878304191582781456) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573461) (lf 837764092583575580) (lf 134702322573461) (lf 134702322573461)) (node (lf 679959) (lf 9298113878533520130106) (lf 679959) (lf 679959)) (node (lf 16443662517) (lf 936836692953399310) (lf 16443662517) (lf 16443662517))) (node (node (lf 1279038238836817932) (lf 1135014319085289502) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222979120) (lf 6862945487022662680606) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 1135039062526099552) (lf 14832804045) (lf 14832804045)) (node (lf 2072801) (lf 16375873652) (lf 2072801) (lf 2072801)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 1062963868517138488) (lf 13356032135)) (node (lf 31339370061863) (lf 1135023667417153620) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772246155) (lf 1080966176425066536) (lf 15772246155) (lf 15772246155)) (node (lf 1071984270166769830) (lf 129756532932664) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 918828891648401540) (lf 3342691) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040419471) (lf 8265006115321614434320) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595533) (lf 1144046258291195948) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324303) (lf 130851011411976) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 98966985670684) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 1008905279020367900) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 8265060184905422045248) (lf 6510288981) (lf 6510288981)) (node (lf 1908953) (lf 8707800029585975410702) (lf 1908953) (lf 1908953))) (node (node (lf 105014032031887) (lf 954870334929666092) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115943859833552900) (lf 9297933719155262193694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 14161117196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 97867541135396) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 1062940778772758566) (lf 1335431)) (node (lf 1368227) (lf 927848738104918074) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 7600923336363444011038) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 10738098224) (lf 1925351) (lf 1925351))) (node (node (lf 900799099506311300) (lf 3293509) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92919873962120) (lf 756683904920027152) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306960662733) (lf 1080980470076440616) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638012073) (lf 6124949611188743929864) (lf 15638012073) (lf 15638012073))) (node (node (lf 10671480967) (lf 3277173) (lf 10671480967) (lf 10671480967)) (node (lf 11289668610479358230546) (lf 1144046256412147728) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855446076609772716176) (lf 8265096207105371308084) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107217) (lf 8707601870102859120652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253975) (lf 16107724828) (lf 253975) (lf 253975)) (node (lf 9224227823600260169882) (lf 1144019866924613660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810643) (lf 9371864833728054919240) (lf 1810643) (lf 1810643)) (node (lf 1711436586065756252) (lf 765702107344224292) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 8707746001783609655338) (lf 2483200005)) (node (lf 125906229502117) (lf 131954483134528) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 1080980469405351966) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 14161313828) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3244369) (lf 11476885643) (lf 11476885643)) (node (lf 15772115115) (lf 7822131135164449013776) (lf 15772115115) (lf 15772115115)) (node (lf 61028197556239) (lf 7084387488397454164012) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250155) (lf 10738532360) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389073414974177288) (lf 3441023) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 29140480991253) (lf 810740295393411100) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 9298023806540972556346) (lf 134704470204565) (lf 134704470204565)) (node (lf 1126034063570387122) (lf 1062926485121597452) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1946378259) (lf 918841536971112478) (lf 1946378259) (lf 1946378259)) (node (lf 12819325087) (lf 1008922871206674460) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 9371954907919625748556) (lf 6510321741) (lf 6510321741)) (node (lf 17114718399) (lf 936846589766008882) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 11945836594) (lf 4764803079)) (node (lf 15503532199) (lf 954876383787122766) (lf 15503532199) (lf 15503532199)) (node (lf 8560262142083443769480) (lf 9371720700947792756776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 14965735472) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3318163) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 1080962876279521296) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 8265060173910305767468) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 8707628889501600137224) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 936828446616682632) (lf 1008885487810928656) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134152566751380) (lf 927836086473162780) (lf 134152566751380) (lf 134152566751380)) (node (lf 581655) (lf 9371954898024021098554) (lf 581655) (lf 581655)) (node (lf 16980549845) (lf 8707601871202370748430) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478164980977407000588) (lf 878296496611885096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 7600815249972386922526) (lf 565315) (lf 565315)) (node (lf 794719) (lf 950340894362599432) (lf 794719) (lf 794719)) (node (lf 16980385985) (lf 747687701318516772) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 2751537159) (lf 3326265) (lf 129755123646526) (lf 2751537159)) (node (lf 57728185999399) (lf 131956429316192) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 7527136365566029725736) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621353597059530792) (lf 14161576004) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 43432789794827) (lf 3309929) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040583311) (lf 7527172381168909221904) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573265) (lf 8264979113515059462196) (lf 123709085573265) (lf 123709085573265)) (node (lf 1648386740300103758) (lf 6051171644292049518604) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 1946329107) (lf 105564055535644) (lf 1946329107) (lf 1946329107)) (node (lf 1531963) (lf 864793387331960860) (lf 1531963) (lf 1531963)) (node (lf 794713) (lf 7822347334334842257472) (lf 794713) (lf 794713)) (node (lf 8389615723) (lf 855771900063236116) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140627843072142) (lf 1135001675037114412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 7822230222052832739358) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101206689) (lf 950349690858405902) (lf 15101206689) (lf 15101206689)) (node (lf 3211529) (lf 107763145932836) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 134151425392676) (lf 90117)) (node (lf 105563922088080) (lf 927848737702264884) (lf 105563922088080) (lf 105563922088080)) (node (lf 7822338331541218279556) (lf 7084387480700872769566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 950349691261059092) (lf 876647) (lf 876647))) (node (node (lf 40134926016521) (lf 3350935) (lf 130855037943876) (lf 40134926016521)) (node (lf 31338833158153) (lf 1144037461594194016) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 9298023796645367906344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 15571083368) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593097067841052678) (lf 3309933) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130854635749518) (lf 1080976070419251216) (lf 130854635749518) (lf 130854635749518)) (node (lf 132506252353741) (lf 7527136372163099492404) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 81373255860236) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 112161125400604) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 1008908577555300380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272265) (lf 8265096213702441074752) (lf 15101272265) (lf 15101272265)) (node (lf 16980599019) (lf 9932505108) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 3375389) (lf 8560226090190170095654) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1135009371618508858) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 9371810767442782191646) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1728672) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3195211) (lf 1138699) (lf 1138699)) (node (lf 127554691563656) (lf 927820693310242832) (lf 127554691563656) (lf 127554691563656)) (node (lf 130305886822541) (lf 9371954888128416448552) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 8707493781512778776584) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 837756396002066460) (lf 16308936883) (lf 16308936883)) (node (lf 1728659) (lf 9298167918430513791028) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 765688905688498188) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302679) (lf 878296495940796446) (lf 1302679) (lf 1302679)) (node (lf 69823216705567) (lf 1144024264971190300) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 9371954905720602493000) (lf 2056415) (lf 2056415)) (node (lf 16980549869) (lf 1044925284241702948) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 12751192112) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 927851487487967304) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 9371954882630858309662) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1071972720797663268) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559941) (lf 3424597) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416811) (lf 7527028265980833103888) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929432590) (lf 9297996777246626889772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944845590604) (lf 6125057697579801018376) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 88520417992845) (lf 107213658325027) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325255864341) (lf 927833887449874460) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 9371846811632964010042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329300533) (lf 130851279847436) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3959676955) (lf 1008893184392323102) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 1135030259721961500) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1144046260572897358) (lf 6241820701) (lf 6241820701)) (node (lf 17114833089) (lf 127554087092280) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 12751192120) (lf 10134560903)) (node (lf 15503515783) (lf 1008922871206674467) (lf 15503515783) (lf 15503515783)) (node (lf 7181295691) (lf 8264952085320225423400) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 127557509644336) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 3490145) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8264979093723850162192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 1080980470344876076) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167116) (lf 97865662087176) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675923) (lf 1135014318145765392) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 1144008871808172060) (lf 12819161239) (lf 12819161239)) (node (lf 1777815) (lf 7822320312737077985344) (lf 1777815) (lf 1777815)) (node (lf 139104664330421) (lf 1062927584633159694) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777399830) (lf 918841537642201128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 9371702681051725103134) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 950357387037261832) (lf 1827023) (lf 1827023)) (node (lf 1144052859925168320) (lf 8707610890496253411364) (lf 1144052859925168320) (lf 1144052859925168320))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 91263223595046) (lf 1106053)) (node (lf 1008911880453079184) (lf 131954483036212) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 7822257243650597011486) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 950363984912433172) (lf 942187) (lf 942187))) (node (node (lf 110510650499207) (lf 3506497) (lf 130857453863016) (lf 110510650499207)) (node (lf 57728186064937) (lf 139654083887139) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306155323595) (lf 9371846801737359360040) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388489) (lf 16376291444) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365063) (lf 3244399) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416572945) (lf 1080980468465827856) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 9298023803242437673012) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718443) (lf 936836692819181580) (lf 17114718443) (lf 17114718443))) (node (node (lf 116558232961156) (lf 116559171977244) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816351084699) (lf 900825483422728220) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 1080987068756918336) (lf 1007709) (lf 1007709)) (node (lf 17114816699) (lf 104463537258516) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 872488965) (lf 3490077) (lf 11408965674) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 918839888039215168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874249) (lf 9298059819944828796958) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 129756533358700) (lf 1597603) (lf 1597603))) (node (node (lf 5033517067) (lf 3359055) (lf 5033517067) (lf 5033517067)) (node (lf 10994736873683535806474) (lf 1134986279256293392) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707800064226900869260) (lf 6862999537914772619308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 8707502788712033533960) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3441021) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308986035) (lf 927828389891653660) (lf 16308986035) (lf 16308986035)) (node (lf 102762089264516544363790356) (lf 9372080995515052818484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 76969572433932) (lf 1990771) (lf 1990771))) (node (node (lf 1261038683465875464) (lf 837759151492251678) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 106115691405471) (lf 131955086163996) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728667) (lf 1080977173957427276) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 11409817642) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 15838576688) (lf 13221601413)) (node (lf 1324080283297005574) (lf 1144024269602144328) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128107668971721) (lf 6641602578033813061672) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 122606687027238) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3424599) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9297915697060171284496) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 7822284272944942678060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639757) (lf 8560027915313891016712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114909770817679) (lf 711647910458277904) (lf 114909770817679) (lf 114909770817679)) (node (lf 11363716797751741415444) (lf 1134999473395925020) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 729111) (lf 1080977172749467706) (lf 729111) (lf 729111)) (node (lf 13724936101521842143284) (lf 87970460073998) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12550627475) (lf 131952335372318) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028280) (lf 1144052852273938460) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 1135039061720793172) (lf 15101305045) (lf 15101305045)) (node (lf 17114734785) (lf 15570567272) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 15838576696) (lf 11208351879)) (node (lf 31338833174565) (lf 131955623100483) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 7527109343968265453608) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 1826872) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040419495) (lf 7527136352371890192400) (lf 16040419495) (lf 16040419495)) (node (lf 12396644407632502259728) (lf 9298167914032467279916) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9298226494919463764140) (lf 114358336749576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 107213658325020) (lf 10403094675) (lf 10403094675)) (node (lf 12752044182) (lf 918833285130780700) (lf 12752044182) (lf 12752044182)) (node (lf 1630359) (lf 9371846814931498893376) (lf 1630359) (lf 1630359)) (node (lf 8523800679) (lf 114358739402766) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357615247) (lf 878307491996762156) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115943860034904130) (lf 7822194193255813709854) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600517712) (lf 1062965519663857672) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 11006246948) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1062940778772693030) (lf 1597573)) (node (lf 352291) (lf 878307492936286266) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 9371783745845017919518) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 1071972719723921428) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111941) (lf 3195205) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402149) (lf 1144052854756982908) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 9371864816135868874792) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145161) (lf 1071986467847127148) (lf 16175145161) (lf 16175145161))) (node (node (lf 113810124972175) (lf 3482023) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369129474381381648) (lf 9298167898639304491024) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8265082710607389065360) (lf 8265060178308352278580) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762366017742) (lf 738667307924226060) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116560313360516) (lf 16106414108) (lf 116560313360516) (lf 116560313360516)) (node (lf 1126004372998078618) (lf 1008911876090232860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007643) (lf 1144046259633373248) (lf 1007643) (lf 1007643)) (node (lf 2072701) (lf 134150351650836) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 127554758180906) (lf 1409392645)) (node (lf 99517145063557) (lf 1008911880586788928) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877768) (lf 9298077834343338311710) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 122606552743972) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 6862900443329807499280) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 1080962878158569516) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 738678308946083848) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398541) (lf 3359103) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579237) (lf 1134993975837704220) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 7822284280641524072506) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 1062926485121531916) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261056277933621256) (lf 900806791724818462) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1564859) (lf 131955220398108) (lf 1564859) (lf 1564859)) (node (lf 9224371956932425629850) (lf 9371900864724097204300) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 114359947362352) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3195179) (lf 1044949469739221040) (lf 1105927)) (node (lf 1324114368157466630) (lf 131955087138892) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7969930299079227113608) (lf 8264916056523206393896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 93464058789930) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017453136398098442) (lf 3391835) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 9297933711458680799248) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 9371810775139363586092) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 8560036922513145774088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114909770817673) (lf 864780748316999696) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702322458773) (lf 864785690750451740) (lf 134702322458773) (lf 134702322458773)) (node (lf 778311) (lf 9371900854828492554298) (lf 778311) (lf 778311)) (node (lf 139104664576181) (lf 1044923084010487822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164980977407000588) (lf 1144003926154002462) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575585) (lf 7084306415907579953182) (lf 12953575585) (lf 12953575585)) (node (lf 16980353237) (lf 1144046261780856928) (lf 16980353237) (lf 16980353237)) (node (lf 2072769) (lf 936856485370658884) (lf 2072769) (lf 2072769)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 1071986461069115448) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 1144030864524427348) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 9297996775047603634216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 130856044576824) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 12819161231) (lf 1080969473349386256) (lf 12819161231) (lf 12819161231)) (node (lf 114912858316945) (lf 9372080991117006307372) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438291535) (lf 134149546344456) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 107214463729692) (lf 12013756563) (lf 12013756563)) (node (lf 3825639465) (lf 131953475354652) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 1080976073640476736) (lf 5973385289) (lf 5973385289)) (node (lf 16376463576) (lf 87970862727188) (lf 16376463576) (lf 16376463576))) (node (node (lf 8191075032088930599054) (lf 1008900885470511148) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 6862999530218191224862) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304993) (lf 14966423564) (lf 15101304993) (lf 15101304993)) (node (lf 3350935) (lf 11006312484) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 107763280150566) (lf 1597575)) (node (lf 1400995) (lf 954865386523361338) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 7822284265248361283614) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 14161281072) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3342661) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127554691580068) (lf 774698303697944592) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510062301325) (lf 9298113868637915480104) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855486620552901755048) (lf 6272523563778688778248) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13892706439) (lf 3342709) (lf 13892706439) (lf 13892706439)) (node (lf 11289920812058490978322) (lf 9372080975723843518480) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 696403) (lf 1080980470881746996) (lf 696403) (lf 696403)) (node (lf 16175194345) (lf 8781388846397831544844) (lf 16175194345) (lf 16175194345))) (node (node (lf 188423) (lf 138549404860444) (lf 188423) (lf 188423)) (node (lf 1564735) (lf 918844280247222300) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 1080977173688991816) (lf 1810635) (lf 1810635)) (node (lf 1711436586065690716) (lf 90170691289124) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 8707800044979138199594) (lf 4630683653)) (node (lf 125905692565637) (lf 1135012670153392192) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 9298113863140357341214) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 14966620196) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3293521) (lf 13624500363) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 8264852992934283558928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197523471) (lf 7527109346167288709164) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 882793497022201864) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605750796) (lf 3473791) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412517) (lf 837761893560287260) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 9371810782835944980538) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 107761535320076) (lf 2007157) (lf 2007157))) (node (node (lf 1946378251) (lf 927848736225869854) (lf 1946378251) (lf 1946378251)) (node (lf 17114325179) (lf 131955623100444) (lf 17114325179) (lf 17114325179)) (node (lf 8389402717) (lf 1135039061183922252) (lf 8389402717) (lf 8389402717)) (node (lf 1148555359906676926) (lf 1310776) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1543626759) (lf 3326251) (lf 104465550524466) (lf 1543626759)) (node (lf 11342766215) (lf 1008919579315667022) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443753096) (lf 6862999535715749363752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 1728560) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 3375457) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119165653132) (lf 9297969740255699828752) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535523123217) (lf 1080976072298299436) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127590605) (lf 74770549178376) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 936836693155233932) (lf 1008885487811190800) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1098977826827436180) (lf 954857684640038940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 1135039059975962682) (lf 974871) (lf 974871)) (node (lf 16980549813) (lf 93468018163726) (lf 16980549813) (lf 16980549813))) (node (node (lf 1279072873654419468) (lf 878304193193394216) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 614467) (lf 7822176178857304195102) (lf 614467) (lf 614467)) (node (lf 778319) (lf 116009215262728) (lf 778319) (lf 778319)) (node (lf 1974497) (lf 747687701855387684) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1140924421) (lf 3359035) (lf 134153170223166) (lf 1140924421)) (node (lf 57727112241161) (lf 1135030259721961507) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 7600923341861002149928) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353596925313064) (lf 14966882372) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 43432789794823) (lf 3342697) (lf 43432789794823) (lf 43432789794823)) (node (lf 104465014505614) (lf 1080973871395962896) (lf 104465014505614) (lf 104465014505614)) (node (lf 132505178595473) (lf 1080966177230372916) (lf 132505178595473) (lf 132505178595473)) (node (lf 1648386740300070990) (lf 639588116121894924) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1946329093) (lf 107215269134364) (lf 1946329093) (lf 1946329093)) (node (lf 34638576115755) (lf 900822184887795740) (lf 34638576115755) (lf 34638576115755)) (node (lf 729161) (lf 8265069192104676802624) (lf 729161) (lf 729161)) (node (lf 8389615675) (lf 936836693356052500) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140077751713934) (lf 1135014320024813612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 8264952079822667284510) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 950350790370050062) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227913) (lf 114360215797796) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 8560226089090658467876) (lf 90119)) (node (lf 123156108132496) (lf 954870335466537012) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412634141899923931268) (lf 7379535385880762466334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 950350790772703252) (lf 942183) (lf 942183))) (node (node (lf 4899282953) (lf 3375425) (lf 127557308317776) (lf 4899282953)) (node (lf 57728185999397) (lf 1144037463741677664) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 9371810772940340330536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 15839420524) (lf 15638257833) (lf 15638257833))) (node (node (lf 87420906365067) (lf 3342701) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605737) (lf 9298077826646756917264) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 7822284277342989189172) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735759) (lf 8707529812508821061644) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283283) (lf 112163272884252) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124557991190806554) (lf 131953878056988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843417) (lf 1080980471687053376) (lf 1843417) (lf 1843417)) (node (lf 16980598971) (lf 97866467393556) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 3391773) (lf 93462246850602) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 1135014320964337722) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874309) (lf 7600959365160463040542) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 1826976) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3391821) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 954842291477118992) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 1135039058768003112) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960523) (lf 720654014831771656) (lf 7449960523) (lf 7449960523))) (node (node (lf 26939175854093) (lf 3375485) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816485367955) (lf 864777994168942620) (lf 102816485367955) (lf 102816485367955)) (node (lf 1744981) (lf 9371954894725486215220) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 765688906225369100) (lf 16175177937) (lf 16175177937))) (node (node (lf 1237127) (lf 810737553727979550) (lf 1237127) (lf 1237127)) (node (lf 1432213954964701214) (lf 927853678659469340) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1826971) (lf 1144046260170244168) (lf 1826971) (lf 1826971)) (node (lf 16980549853) (lf 91270202916902) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 13153894448) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 954873085252239432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906181) (lf 1135039058096914462) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 91265035534374) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 3490133) (lf 24740957921293) (lf 24740957921293)) (node (lf 24741897609229) (lf 7600815242275805528080) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 7379562415175108132908) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429720636300764741676) (lf 738665108900970504) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114908697059469) (lf 107214866432035) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 954855485616750620) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 7822338323837052616762) (lf 729171) (lf 729171)) (node (lf 68727329169461) (lf 134149814779916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579283) (lf 1008895937332641822) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 1144037459110920220) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 1080987070099095636) (lf 8389369933) (lf 8389369933)) (node (lf 2089201) (lf 12751994942) (lf 2089201) (lf 2089201)))) (node (node (node (lf 11208302727) (lf 3326257) (lf 13153894456) (lf 11208302727)) (node (lf 15503515783) (lf 1008922871206674499) (lf 15503515783) (lf 15503515783)) (node (lf 5302214667) (lf 1080962877890134056) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 127558314950704) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 129753983254668) (lf 1080966174814453776) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750363153) (lf 9298113870836938735660) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 9127264264) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3422724115) (lf 1144021517400522768) (lf 3422724115) (lf 3422724115)) (node (lf 12752142502) (lf 837768490630152220) (lf 12752142502) (lf 12752142502)) (node (lf 1728711) (lf 8265042170506912530496) (lf 1728711) (lf 1728711)) (node (lf 134705544077493) (lf 9529917454) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399822) (lf 1008913530189774888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 6641602572536254922782) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 116007603994632) (lf 2089183) (lf 2089183)) (node (lf 3162371) (lf 93469494558756) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 11140464678) (lf 1138821)) (node (lf 123158188531856) (lf 1144013272338382900) (lf 123158188531856) (lf 123158188531856)) (node (lf 5302198343) (lf 8264979101420431556638) (lf 5302198343) (lf 5302198343)) (node (lf 106994141370981130044981282) (lf 950367283447365652) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 3522881) (lf 130857722298476) (lf 110512261111943)) (node (lf 57727649128457) (lf 139654084190334) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 7822338313941447966760) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 1062965523287736382) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956871) (lf 3285391) (lf 9731956871) (lf 9731956871)) (node (lf 11215908654132547092496) (lf 9298113855443775946768) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178546321) (lf 9371810779537410097204) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718439) (lf 1044923083876270092) (lf 17114718439) (lf 17114718439))) (node (node (lf 116560313360530) (lf 116553870237724) (lf 116560313360530) (lf 116560313360530)) (node (lf 138001260109995) (lf 918839882200645660) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 9298167925027583557696) (lf 761883) (lf 761883)) (node (lf 16846315707) (lf 107762072190996) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 1062942977796014122) (lf 1409359877)) (node (lf 99517413531813) (lf 918841539252813888) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485877828) (lf 9371846796239801221150) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 950350791846445092) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3408207) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 1143993478645252112) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 7084360466799689891884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 720657313366704136) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398543) (lf 3473789) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308920467) (lf 954849988058529820) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632852) (lf 7379562422871689527354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 9395634188) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261056275651919880) (lf 837756396606275614) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581247) (lf 1135019264605519900) (lf 1581247) (lf 1581247)) (node (lf 2056395) (lf 8265096220299510841420) (lf 2056395) (lf 2056395)) (node (lf 69827243663423) (lf 10737877040) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 15972810800) (lf 11074183301)) (node (lf 1324114368224616482) (lf 927853686511222860) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107132035209) (lf 6862963506918730334248) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 14161330214) (lf 16443613413) (lf 16443613413))) (node (node (lf 80999653353768227677749252) (lf 3490135) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 9371702673355143708688) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125265038) (lf 8265006130714777223212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639725) (lf 747672308155727880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88520417976457) (lf 878288798419763216) (lf 88520417976457) (lf 88520417976457)) (node (lf 99517816152213) (lf 1144006672784883740) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 8265096210403906191418) (lf 680007) (lf 680007)) (node (lf 16980549875) (lf 10738581518) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627467) (lf 131954482855966) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028272) (lf 6346436652957855711262) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 1144046260975550548) (lf 15101305037) (lf 15101305037)) (node (lf 17114603713) (lf 15839002732) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 15972810808) (lf 13355835527)) (node (lf 22542605918217) (lf 131955624009812) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 7822257249148155150376) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 116011227922488) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401546) (lf 3228003) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819193999) (lf 7600923328666862616592) (lf 12819193999) (lf 12819193999)) (node (lf 114912858317001) (lf 9371954890327439704108) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007367613317292) (lf 127552476479496) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 94568939094044) (lf 12013707411) (lf 12013707411)) (node (lf 104465551376534) (lf 927840484519739420) (lf 104465551376534) (lf 104465551376534)) (node (lf 999917878626533526) (lf 7600977398250670227520) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2007273) (lf 129751902421006) (lf 2007273) (lf 2007273))) (node (node (lf 88521357582479) (lf 900827139401121836) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 8264916051025648255006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1071972718918615048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260675) (lf 936838887815643172) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 11140530214) (lf 1138823)) (node (lf 417827) (lf 900827140340645946) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 7379562407478526738462) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 116009483894820) (lf 1876163) (lf 1876163))) (node (node (lf 110512261177481) (lf 3227973) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 1144052856904466556) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306155323589) (lf 1080977171541508136) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145129) (lf 5239505895649074839560) (lf 16175145129) (lf 16175145129))) (node (node (lf 13892722831) (lf 3178869) (lf 13892722831) (lf 13892722831)) (node (lf 11215908654132547092496) (lf 9371954874934276915216) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8855446076609906966672) (lf 1080976072835170356) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192107241) (lf 90169349013516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 16107462684) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 131954280759324) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 104576584825608356753915930) (lf 9372081002112122585152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727732084845) (lf 8707800032884510294036) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 129753781469226) (lf 2483134469)) (node (lf 125906229469349) (lf 1008913531800387648) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485861384) (lf 9298086841542593069086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 116009483042852) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3178833) (lf 10403045515) (lf 10403045515)) (node (lf 129205167038635) (lf 7084261372214724771856) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028331806735) (lf 9297969755648862617644) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 87970057420808) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579221) (lf 1144001175226662940) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 8265006138411358617658) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 97865930522636) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 900806791725080606) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 1135020364117164060) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 1080987069562224716) (lf 1810525) (lf 1810525)) (node (lf 14093884494345342271550) (lf 127554087092272) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 1062963868517138480) (lf 1006706695)) (node (lf 1384615) (lf 1135019269370642508) (lf 1384615) (lf 1384615)) (node (lf 8560226109437932765320) (lf 1080958479843557416) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 14161362986) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136196747268) (lf 3490139) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125925) (lf 7084360451406527102992) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 8265042159511796252716) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091597) (lf 8707610875103090622472) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 720655664502898824) (lf 878307490117713936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 99517749035156) (lf 900814488306286620) (lf 99517749035156) (lf 99517749035156)) (node (lf 778263) (lf 1080987068354265146) (lf 778263) (lf 778263)) (node (lf 134706483601589) (lf 1062937482520002574) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1279072873654468628) (lf 1144021518340046878) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953567392) (lf 7379454321087469649950) (lf 12953567392) (lf 12953567392)) (node (lf 16980353229) (lf 9372081019704308629600) (lf 16980353229) (lf 16980353229)) (node (lf 16980517089) (lf 1044949473497514064) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1122313) (lf 3522869) (lf 107764890763326) (lf 1122313)) (node (lf 57727649128487) (lf 1144030866671910996) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 9371783751342576058408) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760168) (lf 12751364158) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 43431850270727) (lf 3211625) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040583335) (lf 9298023783451228373008) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595529) (lf 7084387492795500675124) (lf 132505178595529) (lf 132505178595529)) (node (lf 1648386740300103782) (lf 8781713103371979554824) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7748434236364146507923) (lf 102265520603164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 1135006070465789980) (lf 4362543145) (lf 4362543145)) (node (lf 729173) (lf 9298077853035035983936) (lf 729173) (lf 729173)) (node (lf 2056315) (lf 87970862792724) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1008913530458210348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 7084360459103108497438) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 950340894765252622) (lf 15101272273) (lf 15101272273)) (node (lf 3547567) (lf 1044925280483213348) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 127554489745446) (lf 1204363)) (node (lf 1466531) (lf 954870335869190202) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 8265006123018195828766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 14161281080) (lf 1892547) (lf 1892547))) (node (node (lf 900812293645844612) (lf 3408201) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044928033423917192) (lf 810727101253779472) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323533) (lf 9371900844932887904296) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 630578717843881992) (lf 1925227) (lf 1925227))) (node (node (lf 13892837519) (lf 3252619) (lf 13892837519) (lf 13892837519)) (node (lf 11289920815357025861650) (lf 756691601501437980) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1745107) (lf 9298113875234985246772) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 747674507178983436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546515) (lf 138551552344092) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 1008916274136809500) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 9371900862525073948744) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 90170691354660) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 11945787440) (lf 4630814725)) (node (lf 125906229436549) (lf 1135014321366990912) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 9371900839435329765406) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 950363985986175012) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3342673) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 1080950781651435536) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 7822257251347178405932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 936836692550746120) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750792) (lf 3506559) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987412501) (lf 864783491727163420) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 7822320309438543102010) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 114358605185036) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3959660571) (lf 954849988058570782) (lf 3959660571) (lf 3959660571)) (node (lf 140200551866527) (lf 1135023662652096540) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321693) (lf 1144046260438679628) (lf 6510321693) (lf 6510321693)) (node (lf 2089213) (lf 104464342564920) (lf 2089213) (lf 2089213)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 129754318340146) (lf 2617368583)) (node (lf 15503532199) (lf 131955221356622) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 7084360464600666636328) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1826864) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3408225) (lf 112711552835723) (lf 112711552835723)) (node (lf 129753983303844) (lf 9371756716550672252944) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750412305) (lf 9371864818334892130348) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590573) (lf 9127198728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936836693155233928) (lf 1008913528579162128) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134152566636692) (lf 1008900880973791260) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038938879508502) (lf 1144046259230720058) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 8707628892800135020558) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 864783498371137576) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 8264898036627138740254) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 950349690455752712) (lf 1040479) (lf 1040479)) (node (lf 1974465) (lf 91270471270436) (lf 1974465) (lf 1974465)))) (node (node (node (lf 4899020805) (lf 3391803) (lf 114362363281476) (lf 4899020805)) (node (lf 31339370061861) (lf 1135030262339436640) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 7822284270745919422504) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 14161674320) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961376916589078724614) (lf 3178861) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130854635782310) (lf 9371846788543219826704) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085556937) (lf 9297996781644673400884) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090831) (lf 78074720927756) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3557007381) (lf 109955994902556) (lf 3557007381) (lf 3557007381)) (node (lf 32439015923739) (lf 918836583665713180) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272277) (lf 1080977173152120896) (lf 15101272277) (lf 15101272277)) (node (lf 8523833403) (lf 90169885884436) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910161) (lf 1144021519279570988) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111747289221) (lf 1080962877219045406) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 116008006647822) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155655) (lf 3293453) (lf 8707800041680603316260) (lf 155655)) (node (lf 123158188531870) (lf 1008905283517022260) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412670170696942895236) (lf 7527109338470707314718) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843843) (lf 116008409301012) (lf 843843) (lf 843843))) (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 129756331606096) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 138554572562556) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 7527172394363048755240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 15839518828) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956875) (lf 3162479) (lf 9731956875) (lf 9731956875)) (node (lf 26941055115281) (lf 1080977169930895376) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178579089) (lf 8265006135112823734324) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 87970325856268) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136283269) (lf 113262784528412) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 1135009369000722460) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777865) (lf 9298113881832055013440) (lf 1777865) (lf 1777865)) (node (lf 17114816755) (lf 9932570644) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 11408900138) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1144021520219095098) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 8265042151815214858270) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 116012436684880) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3457357) (lf 2885787659) (lf 2885787659)) (node (lf 10994520700901422022666) (lf 1008885487810871312) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898132676) (lf 1144046258022760488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 639585917098639368) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898509) (lf 3391869) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213615283) (lf 900806791724777500) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 1135039059573309492) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 93467883945996) (lf 16175145169) (lf 16175145169))) (node (node (lf 3825393673) (lf 878300893987373086) (lf 3825393673) (lf 3825393673)) (node (lf 12953575611) (lf 954875276826345500) (lf 12953575611) (lf 12953575611)) (node (lf 1728715) (lf 9372081006510169096264) (lf 1728715) (lf 1728715)) (node (lf 16980484317) (lf 11141382182) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 13959299120) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 1008916280780783688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 1144046257351671838) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 122606686961702) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143965709) (lf 3539285) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964965) (lf 8264898028930557345808) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 7527136367765052981292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873101) (lf 738665109437841416) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88520417992841) (lf 107212047613968) (lf 88520417992841) (lf 88520417992841)) (node (lf 11363446580124630417428) (lf 1008898681950502940) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 729159) (lf 1080976073237823546) (lf 729159) (lf 729159)) (node (lf 13724936101522781798452) (lf 8707800028486463782924) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671579275) (lf 1008893184392585246) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 138554572242972) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 9298167936022699835476) (lf 6241755165) (lf 6241755165)) (node (lf 2089185) (lf 13154648132) (lf 2089185) (lf 2089185)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 13959299128) (lf 13355786375)) (node (lf 1384489) (lf 1008922877850550356) (lf 1384489) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 9371756729744811786280) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 14161428530) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 3539297) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819194023) (lf 9297996761853464100880) (lf 12819194023) (lf 12819194023)) (node (lf 12396576851988690042896) (lf 9371900847131911159852) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8855504637150434525356) (lf 1044909887320424456) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1812127763) (lf 107212987154460) (lf 1812127763) (lf 1812127763)) (node (lf 12752142486) (lf 864790088797028380) (lf 12752142486) (lf 12752142486)) (node (lf 1728663) (lf 1080973874617188416) (lf 1728663) (lf 1728663)) (node (lf 9298262528114529304756) (lf 1062927584633225230) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777367054) (lf 1144021519011135528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 55530505183301) (lf 7084324430306089467934) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826975) (lf 14161084424) (lf 1826975) (lf 1826975)) (node (lf 3187075) (lf 8707628904894762926116) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 936839987327270950) (lf 1204357)) (node (lf 303139) (lf 1144021519816441908) (lf 303139) (lf 303139)) (node (lf 6912811079) (lf 1080966175753977886) (lf 6912811079) (lf 6912811079)) (node (lf 1892581) (lf 1044951121959649300) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454789) (lf 3547567) (lf 134156257230956) (lf 92918464454789)) (node (lf 57728185999369) (lf 139654083887171) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871749) (lf 8265060171711282511912) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241481) (lf 1071972722542493758) (lf 15638241481) (lf 15638241481))) (node (node (lf 113809185431687) (lf 3309935) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369129474381414440) (lf 9371900831738748370960) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 132506252353681) (lf 7527172400960118521908) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 6125057699778824273932) (lf 16040911055) (lf 16040911055))) (node (node (lf 954862087049461892) (lf 116561319460892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855786745484361882) (lf 927847081589604380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007691) (lf 9371954901322555981888) (lf 1007691) (lf 1007691)) (node (lf 16846250171) (lf 114359142055956) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 107763548586026) (lf 2483101701)) (node (lf 95119098552453) (lf 927848738507571264) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135164195684672269221896) (lf 7822338308443889827870) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 1004393987374891044) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3440975) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 6198817656675055681552) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 7527082324569524437036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 666607514862911496) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 3506557) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061900174174208146) (lf 1008893184392282140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134704738771141) (lf 7527136375461634375738) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 882782497342357516) (lf 7852679219) (lf 7852679219))) (node (node (lf 1261056277933637652) (lf 878304192522305566) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953575583) (lf 1144026463994478620) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 1080980472492359756) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 1310768) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 16375513136) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 954875276826345507) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906121) (lf 7084324435803647606824) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 950363986120392742) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 3539287) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 7084324422609508073488) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092016033906830) (lf 1080969475228434476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 747672308692598792) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 878300893047848976) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 810742494416699420) (lf 134702322573477) (lf 134702322573477)) (node (lf 974931) (lf 1080980471284400186) (lf 974931) (lf 974931)) (node (lf 16443662549) (lf 882793497424855054) (lf 16443662549) (lf 16443662549))) (node (node (lf 837756402512576650) (lf 1134996726899245086) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1441187619047669808) (lf 6641584558137745408030) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 9372081013107238862932) (lf 16980386013) (lf 16980386013)) (node (lf 2072817) (lf 15973220462) (lf 2072817) (lf 2072817)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 16375513144) (lf 11208417415)) (node (lf 57727112241189) (lf 1135023665269669972) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197963) (lf 8264979106917989695528) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 127557509644344) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 3309923) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583339) (lf 7822284257551779889168) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573325) (lf 1135039059036438572) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 107213926793244) (lf 10403111059) (lf 10403111059)) (node (lf 35737953542185) (lf 954862082686615580) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 7822338327135587500096) (lf 1777753) (lf 1777753)) (node (lf 2007257) (lf 8707745986390446866446) (lf 2007257) (lf 2007257))) (node (node (lf 105014166282383) (lf 927848737165393964) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115941660810297348) (lf 1080958479172468766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 122606285062156) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3285391) (lf 1044925280483147812) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 1044926379994841126) (lf 1204359)) (node (lf 1351843) (lf 918841538850160698) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 7527136360068471586846) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 116009618112550) (lf 1876131) (lf 1876131))) (node (node (lf 756683911430455428) (lf 3260741) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447385737) (lf 711647907975233552) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 8265096200508301541416) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789159081) (lf 720652915320127496) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671480971) (lf 3228021) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 1135039057157390352) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 9371864822732938641460) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194349) (lf 7674584201973245181964) (lf 16175194349) (lf 16175194349))) (node (node (lf 188435) (lf 16106676252) (lf 188435) (lf 188435)) (node (lf 1126002723126591642) (lf 1135012667535654940) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827037) (lf 1080976074177347656) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347548) (lf 8781713109969049321492) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 134151828045866) (lf 4630618117)) (node (lf 99517413499013) (lf 131954281570368) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 8265096195010743402526) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 122606552809508) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3211601) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 7379409277394614468624) (lf 12550758539) (lf 12550758539)) (node (lf 61028197556295) (lf 9371756731943835041836) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 87970057486344) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035244958226898321416) (lf 3408255) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864371) (lf 774711497837576220) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 1080969476167958586) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315699) (lf 9395699724) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080612379) (lf 900827138461597726) (lf 2080612379) (lf 2080612379)) (node (lf 17114325179) (lf 1144027563506122780) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 9298167931624653324364) (lf 6510321749) (lf 6510321749)) (node (lf 17114816703) (lf 11946688562) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 2617319431) (lf 3260715) (lf 1071986461069115440) (lf 2617319431)) (node (lf 11342766215) (lf 1144026468625399884) (lf 11342766215) (lf 11342766215)) (node (lf 8560262138234951729288) (lf 9297933724652820332584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 14966669354) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136398098436) (lf 3539291) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739125901) (lf 8264952072126085890064) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 7822338316140471222316) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091565) (lf 93467615510536) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674566190327676371080) (lf 927848735286345744) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134152566751396) (lf 918828887084204060) (lf 134152566751396) (lf 134152566751396)) (node (lf 974919) (lf 9298167921729048674362) (lf 974919) (lf 974919)) (node (lf 16980549861) (lf 90169483231246) (lf 16980549861) (lf 16980549861))) (node (node (lf 1279072873654468620) (lf 774711505823563816) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1597507) (lf 7527028273677414498334) (lf 1597507) (lf 1597507)) (node (lf 1135030266232471756) (lf 1144052859924365436) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980517057) (lf 1098992669026058320) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1140924423) (lf 3178809) (lf 114361960628286) (lf 1140924423)) (node (lf 31338833174537) (lf 131956429054048) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 7379562412976084877352) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282128667113555558440) (lf 14161526846) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789811215) (lf 3228009) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040386703) (lf 9371810759746200797200) (lf 16040386703) (lf 16040386703)) (node (lf 114912858284177) (lf 7822257255745224917044) (lf 114912858284177) (lf 114912858284177)) (node (lf 1648378493627318350) (lf 720654015100207116) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1220629) (lf 107214866432028) (lf 1220629) (lf 1220629)) (node (lf 1405158271937314856) (lf 1144013269854748700) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510288969) (lf 9371864829330008408128) (lf 6510288969) (lf 6510288969)) (node (lf 8523849851) (lf 10738630676) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104910) (lf 131954482970668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 7600869293167915466782) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709622460577) (lf 116009215311886) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 104464611000356) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3490073) (lf 129753513033766) (lf 1335435)) (node (lf 1351717) (lf 1008913531397734458) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1080969474288910366) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 14966587448) (lf 1892515) (lf 1892515))) (node (node (lf 900812294115631238) (lf 3424585) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1044928033423917192) (lf 837748699420655632) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629957) (lf 1080987067146305576) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 630578718380752904) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 774706000279355420) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 9371900851529957670964) (lf 1728707) (lf 1728707)) (node (lf 16175194321) (lf 91268860657676) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237139) (lf 139651063988252) (lf 1237139) (lf 1237139)) (node (lf 69823350956091) (lf 131954817695772) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 1080987069293789256) (lf 1810587) (lf 1810587)) (node (lf 16980599029) (lf 11007164452) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 458800) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 1080987066475216926) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 950367284521107492) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 9297870661063897497616) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 8264979109117012951084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 1044923083607834632) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 3539327) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339638464533) (lf 900812289282998300) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 8265042167208377647162) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415221) (lf 127552744914956) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2080595987) (lf 954849988058832926) (lf 2080595987) (lf 2080595987)) (node (lf 1564831) (lf 1144030862041055260) (lf 1564831) (lf 1564831)) (node (lf 6241820749) (lf 9372081008709192351820) (lf 6241820749) (lf 6241820749)) (node (lf 17114833137) (lf 107762877497400) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 130853829984306) (lf 4764852231)) (node (lf 1368199) (lf 1135020368882270286) (lf 1368199) (lf 1368199)) (node (lf 5302231115) (lf 7527082322370501181480) (lf 5302231115) (lf 5302231115)) (node (lf 7986864231) (lf 116011630624816) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 7084387473004291375120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 9298086849239174463532) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 1044909887320358920) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936836693155217544) (lf 131952335257616) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12819259559) (lf 131952938418204) (lf 12819259559) (lf 12819259559)) (node (lf 1777875) (lf 9372080998813587701818) (lf 1777875) (lf 1777875)) (node (lf 16443547829) (lf 9529851918) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636696870927) (lf 878307491728326696) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630403) (lf 1080956280149180446) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 950350789967396872) (lf 778271) (lf 778271)) (node (lf 1843393) (lf 7674593222366639472676) (lf 1843393) (lf 1843393)))) (node (node (node (lf 2751602697) (lf 3506491) (lf 127556503011396) (lf 2751602697)) (node (lf 26940786647049) (lf 1135030259721961539) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 8265006128515753967656) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 14966980688) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593089371192508422) (lf 3195245) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130853293572238) (lf 7600977371862391160848) (lf 130853293572238) (lf 130853293572238)) (node (lf 132505178579145) (lf 9371783757939645825076) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194347) (lf 7674485122781442850828) (lf 16175194347) (lf 16175194347))) (node (node (lf 5704491029) (lf 109955995164700) (lf 5704491029) (lf 5704491029)) (node (lf 11585104751532957909018) (lf 927843783054671900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564368585) (lf 9298086860234290741312) (lf 14564368585) (lf 14564368585)) (node (lf 17114833147) (lf 8707610881700160389140) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954577) (lf 864790095440904244) (lf 123705863954577) (lf 123705863954577)) (node (lf 125907840311429) (lf 9297969747952281223198) (lf 125907840311429) (lf 125907840311429)) (node (lf 876645) (lf 14161133582) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p37626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7c1c951bb91b624d441791b98332078a8c3c5dd230d468e49a88daa2f717748bd5199834607d28c3c5ef11b624d48bdc82f126645ea625c5dd2331275e4eb8c4d0efa177439d8b372372461c6278c4b18ae1f7c8d18c5298972cdc8dc89d7189a06f439d8c4aa373170c2e48c510eb2315a8c3cb3713ae31340de873b2372315c625c7590eb63144625851b0306461a8dccb3713ae31341cf81bd0e76458c493892f12522394443882b079607541b8817f18961d8462849d98b922762082c1c7020a07ca8d6d09d23170f2c47188e51115460e2db91ac93af460c5e689d718a21cec8c551b791b646d649a8932a307275c628851b0e76460c6298b370aea170c0bf852d118a239449791630fa2315a8c1c9d718a21cec8c18c4b23670ed48d8c1a3235f0c7c1b351ad8302431a8c1cb370306460a8bec3b50bce45f28d4c8db2139275e3ac8c570eee177439d89d7036a07245e68b370b92276462787df2352314a4ebc75918ae275c62987770bba1cec8d451ab857218b28d4c5bb2345275e3ac8c570ec2312c3ae873b166e1f7c4eb8c4ea2fb068c84f49d78b92458c495891f10e624bc472882b124e24a444389d693b30e848be49d793ae27640be837103aa0d241e581b7062e0e6c5e68393034643348d3c26106d946962c68798a3471e64493892911ba467a8d0c3ad06cd467e2bc85eea33b1ec44998935110a0f2a8cdc3a10bbe46662dd91632302249c2a4892911ba17ba8cbc3bf06cd46564948926a327177c1ce81c303c5464649588c30a59463e46288e5125e1e628c6c0c701023a5a8c5cb37231305fc2e1851b036e461e8ba85750a5946163cc90bd2139230e48f88c2a307170c863c51b0ae214b4863909ca30317743bb91630f62249c4948936a2ff2304494881aa2fb17743bb9163124e24a4418893722f7078c2ad87b0a2f3170c28d873b0aea05fc8bbc52d22eb230c48f882703a945ce3cc85ef217b42f449351718a3a1d74359862ca2df1cec3cc47578e9a1d5c316483791ca20da8b6d0bf03a945ae4948824a2d30f2c8b3c82f22cb24d444251638eee1e628b0c1d5105e457e49a882288e311c42d946ed8bc21bb2113c03d044d45762e883f30a792116043884512421fda8adc66f0ad9456602380eea2af0ac4316481f91ca207a8aac0b101cd454e41e892310be0c428a8c6450dcd453e35880b105ae0aea8a6c30d11fb23f441e424d8cc60932078c0b90b6503b6076800d01e1452e2c3856c86a308741a848538d4e4522127c05d041e214c12785fd0c06089489e914890a7083c42288471242248c41d8853044a17fc8a4435182da0d44870514981520aaa8a3c5cb0a7d45162c391438d321dca126c20f04d609328a0c3d909020fc289fc5b3212e1244077513da1d220ea44cc8d9113144ee884883aa273124c25285b2a26f104c22c513582da44ce0238188a2631054013512f87b2149c1f7512d814a0494066491b8afe15b235ac04f0d691fce3f9891aa257218447bc91d11ed44a635586e4a24f07340e5802690ef0ea41c747e78fce2112401c92310051f9e3f3887706ed1f963f28008a24b0844331824ca2470954150512183960e4a88fc6510dc9447602484a301dd446e87c831288130f742518408a2330f6431f852707e1445e2bf853ea22b127c24785b2904306c43fac7f51041444e2d684aca22321a448e8854a21f01b42b6491987ba1022486c6650d35225e44b890d1231443647e88fe8fd7029c15588550fd621a418d48518d46084c428510b900623f6491885e90a3029c24086c511fa1f9c42882aa920b1fcc482510992422112883c21700a2195c122510591fa1b12881c8450fce4406479867490931fac42448f18c1a1fcc47844c587be01b4262866b083943fe37190fd8d5a1abc2d950fb87920c3a87cc84512422172132c62d004e099401390f7834a0daa87ac85d062143ce423886b9246214a18cc16506311fbe3f7886a900343a440050f187ba014432b8404a1df0f740288657080d43b62c08540a1d7084412650e992422142433c92310cd001e10a8007063512c62b1836a895712c42cd84aaa1cf11b425650e59206201e46c8806a1c7201444ac91d1129438639a832e84a7084412950df842e014432b8242a1bb240441fc91d107d436e35d80bb057523b63f588ed0c19436632d86748ddb172c2be85fa8dd31ba430886eca1af084c02e824ea1ab24d4417445b80ae116a869c0bb0b6543462f085830a1617ea867c5e10a3a15f42b650b78bc642da222c445086e15b21cbc397219b1e3c3c6862ca19742840fd90c9838e009a22dc65d04a1115622d856108a91ad61ee85390ca61022359c6b50d6616ca863c8dd0cf724a446046798cf617f433c50c58b8614ac0e990c39186247c41350c18b7a074c2f690bf904a42f649488dc890b117c24245558ab615543d850bb8f0a42e61568394a16f104426650b58f0a1ea2859c469094d42c62f2878b0f7642be1788394a15b1e2c39b832ea15720bc49a8818a1531ec4853c83711ca24f2852c1bd06fd0e4635d85b2871f0e442d8838ea147196c35386f6a14306740e281fa8d971b2c36d862c8dbb1b3436e862ca13f07240fa509d8bb215c42db85eea13716e42718484a13316e42ec84e30bd715e42f55097815e02cc2d95095841e089a849c04701d1) (ReplayFast.packedGroup 6 0x4ac62428cc8a55f47740d552ad925220940ed49279252249c3cc51b98bbe46e28afc5c322bd4aae0bf8ce298b3136466a4731842e316229fc7bd2532275c29f87cf0e621f4467452a9a41206c2398ccc106ea1cc467852a782ee47b23c1c7830f0218b2952c59f0b621ea244fc91f113d4a8e28d817f23be430c2955263810a0dd493152a1a41606aa94fc57b03611cc61cf877d0e6215248ce528591ce477c416c88f1059498e2e1817f0356476c8ef4933877e068c2f3859f24c6165a471c11102b91fae49a85dd12661ec2398c1bd0b7a17643be839f0bde236c46e88e3126a24a4472887b12662094445837f07021ec43d991df03ae4a1410a81650e621a9c3f54869923a21a294ec7d119994a6e1b98caca5331f3c66752978b7a1df40de83a3230f461c94ac54b215315248545277a4ee2b3a8f8c5e7082213dc8f852938bce0f140fa529181c2009a933c51b0a55497e2f3839b022207e2920c083027d488e8b588868a7f1f4429f4cd98b86495a66ac40d086532de2e392408a7f497c0db89d724ce32dc1ba8199252220bc49a88191046488c2b7857b0aea3354670851d0eb2174c29d8cd90b8e14fa948c1b70bbe078c1d087bd19d9488e91181af19c249460bb8b378b022cda65bc9d724be499c92885df0f7a4a3c65b875b063e0dd40cc835902ee4832947c3a1250d49462bc836f0b7a06dc0cc9250a51b085c1ab46678cce15b2933d25f0bbe275c4f58ccd13d216f40cc8579233e4a1c46f839b123e20749338373195a1d6c8de831f039607341b3835706b20694924928b809a062a944c18303a949ce1ab927306b145de0c191768fe3002446c87f0a50f16f40db91bb8bbe46ea942c36f07954a0e322862ca50306640d7527f87420f2a93ec50d02b949ee03f81b08a7f174c0ea81770a7d49e628d81770a5949de66380ed018e138c785527591ba24a441281d6a4e70134121527182ee02fc0e948c591ca231240bc88f102d22ae49a88aaa37b1e148de4ad186162b420d9c03f01cd06ae0d9854b035549be2c9858b03a949b60d7926ba412222259bc51d166d14ee28e853aa2bb14748ae5269998e031c0ed5267835e06c40bb817d02fe02146568ccb198a445e28e85d30ec6445a84fc3b50346427a92fd25f0f9e2fba932c1b503a92cde3ac8b36a13f07242f3909f24c731440fd52618aea488a92fc1c90f0a0ee492ec395248e068c174836aa4b7238c472888b07a1496627a90b6a4af05fc0ea51698bbe45a28b3c39d03320f2c8b39192a4ab465444352538b9249460be91d1249f476c0d750b1876e07248589246a49b0e8c854c5dd215146762ee919ca4970bac1b24765a4920d643aac7550eca18b2924c187030a009a923c5e7034607240fd5245837a4742921c5d30f51490606381d2a47f11a42d9523d8b5e12ba8dbc5d90b761ddc8db523b9046075a91cc82b11ca24ba854d0a903c548de2ce859f072548d6086815ca2cb45941e652338e0e17943bf87baa33305dc0ea45978b3e165c8cc5231876e46ba917c77b231d21f6494887ca45b00fc075522b815a009a464c93511921572446c88f111948a649d88b1922622c2913c59103ad489604081b0a44705fc0d751b78f6246dc2f75213a19a484a910c31f06b1487e1a181aca43b14842d9521387660e4c1ca832b235547f6334869aa3eb13940408eeaa3a305f40ea517b8ab206b262ac0810359275e4eb87dd18a9457e0bf91de98b3192c1204c57836e1ddc1d181d522be45ea629c1d522be24ca627c1c5004d31362bb84e50bd92cde2e9853e93af275c8fe8c4f166e474462681bd23ea31642ee92132436315c629521b8b7a467a909c1a323ea31641cf877d2425485618b8366a3a3275c8e891fd98ae081a8e8c9d70bce068c1da81c903f6314462bc7db18a93146088820c979b2214445893511ca20bc47191d103c5275e6278b3723ea31642ee89d7242a315c3bb85c923fa2f341d081b722f624d441188db03aa05dc8cf817f18a631448a3c5850a3a451a8fecc4f23ea31642f381a323fa313490cc39f242f0efc7e25215989e2cdc8fa8c590bba1f4462985bd242a2f341d081b7237746ec8cf4839911e20e290acb370fa2314c2de8c4f23ea31642ee85e7034647f4626877d073e06f48cf921391b624d443d837f232f0c5c8cb52119f763f441a08f9ea41f173428285faa41b16f42bc919f035e482e46f9209923e2072903c3cb0efa070c4429205926a45ea901c929124e1e6a900c885111624d4472882f11c6078c2c685eea2d345a40f15165a2ca24ca48bc91d122d47fe2f391fd8772427a8f0c5dd0b7a47828d1d1a3105d47ee3c487870c5947e60238189003a03ba8fbc5210f0e1ce28fac7c518a943b628e90eca3e717943c583bd0f7547c608984c8a3df14742e8853ea3db147429f453b87e614ea8f5c6450dc947a605f81d6a3cf02fc0aa51e58a3a14ea8f1c8e511c54546355871522a147862bc918b0bdd477e0de81d4a3bb07548edd16b103547660db819922c2078a8ebd0ab035d02860cc9192813f027c00580a0a3ab20bc49a91d3910a0f328e8c54b0bdd473e385862ca39b1d3c3ae91cb8e161c3431651c9810210ba4ebc9d718a9471e3a8875f0c59275e4eb87c518b147160bf91778a3645da8e1c31f071d47067dd83c91f5d46fe3bd8798a37b)) (q (ReplayFast.packedGroup 6 0x38a475e9201013a010402292d91ef543068638cc50af6275c0428b53253233442e4852b2182134466784fb0a1e33246668207081a4b7446f889f241210bc1f1893323a1430694d8ccf13ae431c662808516a64a64668852b0f8a1f6c6698ccd040e1ddc90d84d909be236c46f8cc9198e46d490481130ba211a48e884cb09920ff4377841921814a6e66790c7198a275c94d8147259947462c091e523a214f2966c57b13ae02145a9929919a2172429585810f8a1f6c6698ccd0eee4b7446d88df236a227c90492cd086610bc1f19047051606ac0bb92d982fa1504967c76119594b362058557081a1ebc66486ef09994a6e0428eeaa477027402080450a81483602080450a7948060d280670ad947161fd91e4a18f46148635171851606542f550c7a18e2d4c2958581199e1a4c8e280750dda33342bc851d13ae486c46f920923b2331c8b884d51992104422890df241a10442f1923b1f4609f4900523b851606c40ca856ca41b3ed47cd8285240306c40ca92c0a2e34714048807513ae3f547d9828105163e840d5824321be19548b851d98b02457429d91d182ee1d8494d81aaa38b1bb466689d708aa4b341f98cc9198e135475e92d91fa9431e86391858a1a333a8b8c1770a814526209862ca18f2d4c94c8cd10b9214ac2c08ccf0fb61f143498ccd040e334c90d877711b6237445591b5114a465486381470116024486086ef0e52450635f879aa18327a44f587b30736430288ed2471971432e39d86bf0f2d431e22c8455259a102c1f183f31992331c22f84d5090612f435f86ef0e5143160cf8026a183068c4884c578f2648ea626c74f22e12f362ed92ce95a316ec8c249358b92315a494c5d92419248e2ec92009243177c8ec491f8b86471248ec5d91799244e16c911c9223179c86549078a36431247fc5d9218123ee2db90c691df17248e8485185922142475c30515a123a62ec8c4c844f190c11348e584224522447c63b22810c6610a831888b709ec22d41e58bbe0792125c211049517c62ec85f0863b085418e431b842a0c6a155c21305550a9e10982a68553084c15443ed87b20fb21f7c3d907dd0fae1ec83ea87e30f641f84225841e0892115c20f045512fe2ed84be8a5b146c29645298a3614a23d8c5dd0f6107862ef81e083cf177c0f347b38bba1eca3d7c5dd0f5d130e2ed84c2897b176c25e44c18bb61302114c20f0451088e107822290eb223c43a48cf91ca233a450c8e5114120ae472882a8fd324743f447fb923a1fea468c92311a11fb649187ec9127248c449483d924620f246cc92311fd229e48988a6902b244c40a48a3923e228a439c91f10e5232e49488ca914b24a44524871925221c2466c935119921ee49a887a9107220c48848d7910623ea45ec8831179226e441889a9177236445d481191b220423fec8d90ff91836490860c88cf248423347e592421f9246ac921120d202e490880a8c1b23a430648d391de1832468c8eb0c19165646b8594919f23542ca48cd91a21652465c8d30b291576467855c9147232c2ae48a1919a1572233c8a108cd1fb6451846680131fb400447e98fd20022926c77d0386493296fc65d04a3084412841e38bbe078a96ec5790bdb17642f6453b8afe174429d47b58bba1ed2907c5e1241d446601d911890a7084c42950e1843a4382856c21d2159091e10b8246848b085c122440187ba1002203c3dd080d1ce6290873882eb148c0ba4241842e0902121c217048508fe10b823e8bf717842fd45438a3a150a29ec51d0a79150628e854088e70f84239440387ba100a96dc0af212510161ee84048993178c264441d87be107215dc21b0575132e2f184ca898f178c26344cd8bc61332267c5e3099d1eee2f287ba865f087419741f98bce07e20f9c5e703e507d62f381f483ef179c0fb453f8b0614fa923c3b5248d453e10d914ea1b7086c86d50a18bce428296cc673050e115486f8fa0a5af161c3498772a5ab068c1df81fb8bce07ea969c3230c594b46209856ca59f07842c884bea59b104427b8458a597117c24152c9802e063a2f5c5790bb206c490585eaa58f15e4410909ca58b11a425648219042239a961c03f012d4ac626884ff09ea4ac4663525f8efa1ec40d1925ea583178c208856ca4771eac3bb87e30f321a4c40e51cf86860d147f9519f90fa20c2082c5e70209464621f856c91830ed40d18366905f1d148c8452ba57a14aa412c82f126a48ea29fc5e10b9a13f42fd452b8a56332c28d853f19a217244f489eb199a17642b8817f25821a4c341868f233e2374494882511824afc2968cb90e761d148668cad063e1f8c2f283b723ee473c3dd52c182fe15c42ec85870a3617248cf88dd12522304296881d8e761dca295cccb0a3614fc66885c913ae33142b9852b0ac61614666817f010a17648cf88dd11be24a448f88251182207429681ad0e8a06646568be7257e32e41da91aea57f17248ef452b999614ac95ec7db199d45de3a29176a57724bc454c8e51151464628d85c923212316462892e8a5733146668ccf02fe17642b9851b0a7e33442e4919f11ba24a441288c10a5a14ac39d83e307ca331c3b987210e4e12ac05f81daa57306dc0ea52b78c961a6a95ac7770b921e62959c6730ee545ce2ec9172a3231e640c19190a437176490d51778b9245da2f7c5d90bdd) (q (ReplayFast.packedGroup 6 0x6dc46d90d503c11c162dd85790e0a03cc0898be7033206dc0d690ab03c11c1626586ef0e0a334c3bb85ef11b6237c8da92090f5e156c0d648cf82fe332c2e88dee919319ec46e85ee917f499c33d850f91ba17b20d3c8cf127904160d3850f02091cb646e916b257e32e48be92ed17cd10860ce802682171ddc3d84105999a15e40d388bf027e27a44f584210846237c904810b00ea02240478149035a06540cc8be7020a313c0f9410b999a10845a985bd0af2108c46f889f11ba45ac45f89e913d61cb466588c9032a06645f3917d23b2041465c810b257e49146688cad24922cda464cccd08421cb46658b530af2069c21188df241223748ca916b117e04fc0d688c917ce23fc7d09185198a3ee429c8ccf0d2a3f5e7e384291f953ee62c08fb919a2174c8f2804f080a1a4494e4fb9a57e32e47dc8fc18d2a1dca7dcc1c90f26144408981f7077a1f8a7d0c8bf166e4c1a47fc5bd11fe1cec3ac8cd11e1b49bc3cc48ff8ba216048f2849702220552464cb530846236c86a8579117e06dc0f088ff01e6479a396c13f0af2069c21188dd0cf62d4c2de852d0e76499c8a28cc507ca3c3466344238af217c2210cccd02ee15e40d3813f16a64b840bf817d11be332c656889f0b0237bc3b085d10a82333c1f186950a1a13ec66290f119920a8c2068075085d103e4958798834f4af420788bf1ef610846658ccd0af204fc4f489eb16a616f497088dd11be45ac90481a71d7a06b4044819503322f9c8be8105197249249228cac834f333445f8fc10842332c2078f7b16a64b8446f889f11b643542c08579027e01d40d3930517ce1cb42e9875923ca108c7eb804f195a062419b816d1f711cb645f8ccd0af2103c7e08b53034e4b8446d90d500ea4c145f388dd22d64c1a211c5810ec2450c66291e507c6108c959842c884733143b08581084644747ea86912559103e09f88bf1f8206a40bb8ebd012a33140478421199633342bc82670b022cdc66885bb0bda237c44f8b531bde05f42e88cad0ec215041f190f1080a10bc21a8fa10c5e103c112884311ae19d2210cccd08424c0c2db85790bb222fc09f89e913d63af42f68f7b0112023c46d88df236a48240d681950ab606645f3917d020a32e4013816b24be07d41e18cd288434c0c66685b70a3615e42ec8fc1117e04fc03a81a70bda236c46e90d522d619ec296926707c618fc2958cc5084223243968b53260a2f9c9838793027e099c8be8cb9248a1d1c1bb87f310f14c1e66892bf22fa32e2982c1b711fe078405f80f302ad4c0e0bf8b52a29b453484a530188be12fa97fc591097d4bf631b90949f8322fc7e052fb873607ea97cc54321e20d72469c7f111a54b661cd83a325b14bde3248404a5b34b6465c52f58b9246fa979c147011e2442978c25506054bbe12a836aa1ef096c87b52ed836e17248b652e9a5d206c2975c0510cae091a974d20911be17c2973c45f09794b961a6829306d14b8e8b588eea5c316f496e52d984aa4b3e18f8364a59b051c26452ada3ca47b40c38404a3b304fc2ac92471972491495f8cad19a21d842e99145198a16049238cb9248a32b43b091e523a31dcc1f18673085922fe95e8ccd027e333c34a8b53117e17a410391d925ba23748b5858123a2431e8638caca53b16043b9529b8eb21dca8ecc5c90b7a4a7466845038a0603428e8d245197245c60889246a23b102c2068cc9022611a426450c78ec21dca6f7c58102ee05f496791ec917f22fc5a98ccb02fe15d409f8def199a07fc5f387d10f8e06dc0cc8cd119a606b48bb8935103232b465c90d5063e078c1cd90c184aa0d926f7cb53199605fc2e185e925ba081c46e916b0222491c65c92bf2532334245fcb531996170c2ba80751bde331c45f90c10bda3334287c50f199d43066638ccb02fe170c2ba813f11ba19ec933852d07ca1cec8a28cc4917f2d4c0bf85c30aea04fc8609267117e231c33d90d5105a23742f68ccd03fe2f9c0db819903c2074c07980bf02b143061f183e50a5633126f7cdef1e1b141c6674e19891616ca6f7cdef257a33326f7cb53199605fc2ba85e9040e37bc05f814311fe06f488e4def80ea17a4103811102b114ae34c84548a071fa4402413f96a614ac2c08e19159e430409f84d10dda3334272927709ba33141f98ccf19921a4c21ec41108a104fe86089d71c322b3c03f8b53253233442e4852b0a3a16048638ccf027e331404f843d198e03b40638e96887b15ec2e8850309e2333466492dd081a237c44f9209085e0f8c8e8413f959e01fc284869309fe333466380ed25ba031c4738e971e1a37bc40b843d027e45c42b650c7a182275c70c8acf00fe2d4c94c8cd10b9214ac3768ebd199a027c96e927724164762860ce19257a083270cc9d716a614ac8638cc5010a4a6c268929919a21724667850f199a4b7446f92090af613ec664840d113e10bc1f191d10866141c663845f11b6176c86087c519a61ddc4998be7036e066446685eb0516386294dd0c113ae431c662808516a64a6466885c90a5616043768ccd2536136426f8cc9198e174423492cd0952474429e80bf103605dc95652cda1822d4c29586ed199a431c662929b09b2332426f8cc708d2275c04290df07fa4b3404e806100ce1322966ceb31d6e09f475a529ba1822d4c29589d7218e3314042851d0b02) (ReplayFast.packedGroup 6 0x4b229dcc04d276f195412351d78332475c8dc4879810221e29dac58b0bdd112e2df852c8877112c21d856ca7634ec47e853b387ca499a462c8c522c54ec67db833b1f3d42e61d490b8a75f0ab416d42b5856a18b2435c86b10bd4eb60de85c903ad4e9e77b8ea5025e3d2a95cc5bd257133860828ce1274d4eae0be8928a75306f40eb53a78fba338a665c6d5199548de1d3831f246d338608287df19c14e969049260a74747740d653a1905621fa9cfc07f0355064e2ea86d5094d06360c9800f03194e6e0bf8928a6f301fc95753698b0e1a4c2284ce1820a1f4c0828ce126f24e6c1e9817f26d14e762838158a6d3170c3ee8ce919de42743bb88dd105e45ac33d8cb3257e14b4660873b26d14e6e3ee87c919e14e66497882b11dd4d9603f9364a72f233441153958fbe04129c9c04901cd4e4605b8026a71f0474267538d875e46c29c5c777105d4e261d39368a23f1ac488f516d82fe170c8b65387926a32fa9b4d369063e1dcc1b2835906ae0134325829304854e1695f9383a17e486a9c0c17f26ff170c90d88dd22d64ae28b6d16d24354df690481aca6f70f842d95379820a4dde3ee8b5ea6eb16dc2f653738e8a46fa9b8c3a7063e0e3c1b28367056e0ae4130825f033e009c8e38359009a0d5a9b7c25521ee0d941948026a6db097c013536b84aa4d9a9b4c563074e46ba9b3c37313ad46f60e491bca6cb09544eb528b863e46f41ac835702d64a2a9b1c1c307461df48c353618ca24d7e0248246a6bb095414d535b8c9a4d66355862c8a5303dc29484c0a6af0ae41ca535581ee04e29a9c0f703c14d4644a83eca5b3070c96c4ce18aea15e4670534f9136210a9a6c64f08094d2e0db81e2a69310742b6534781ee23429a2c77b1199233e41190d51156233c0f05343a5724d0685f85eea67f478c2f7533d81ee3d4299dc0ad01cd4cde3c587ba853f095414f52b18822131a94cc8dd1e1b45ac8ca8f0c8b1f163c243527788be2332934c5af0959479e0258653080d441607b81e4a18f103497348bf8b6e15c426f83e5117d043e08780269193232429650b3880e193c2564cd383f6334608b8119004d333e0798ccd89e211a47d04ccb89e242ca664c60d2209249e3bb8926998f1a844664cc584ae01ca65cd1a30bd932b6195873897cf04740fd4b538d2218b2567c6571231238645888e0919f156425f472d89aa4b9a294c59103c110d6208851486ef1aac3734105999e1f6c94c810519a104fe47988d50de904165a98105159e3334667857919924b8446f920911ba45ac8f38435198a020409f92bf19a606b209fcb5306ee332c2c08ccf027e1a540be90c6886b2d4c0828acf199a333c66492e111ba22948b585bd0a5210d4934452986ee332c2c08ccf16a633342de91e7020a2b3c0bb88cf02fa331c93b8cad018e1d8495883e30a8110d65a98ccd25c20ddc66591e70afe45740bb872c86ef4a645a9817f199a16f42bc8cd1199e332497088dd22d619ec95f93330a5a32e4656843503922f9c2948376886b04145679337198a02041bb843517cd4ce62d687a8a5b30e8c8dc51f1809610128bdc8c50f2d33262688105159e139427184dd198a331c664841108d2447638484c699a7066465c917d17cd21e60cc80f7035a48248f8452b815a03aa21ad1e7027e1cec34a917b0ee50dde0cc83310b8204fc1338741266e33143ed87c5199a334c2f685eb11be0ddc44f920910f24b6421a88d7236e1dac33a45298b8204145678081198a4cdc09f8105159e0204662869700ea1f6c2c38ccd0bda236c46e88ab0cf614a429583e309ea13fc22b8cc9198e03dc88e5337827e1cec8a25335913e10ba8bdc563266910d621a84330a4e45ea99ac3bf03e94cce2e081810e8a14b2998c75923c94cbe0bb853ca65b15640d8532b84ba19c2994c04501314c9e2bf875d07f24792992c0bf095d4c8e1e187baa64303cc0fd531f8d321a44202531d80c2026298dc0992633005c0c45317916220d298ac7830b654c4e24e80eaa4f31cec93c5311808a00fc255530f808e039a8bfd17f03554c36235862ca6170efc977530986461ce2983c58f0f5d4c160f193038b261ec295ec2b70729479e95e91e6a6030e342d952ed839207ea953c0410131497e00e8188a3e320cc4578bcca3cf041410651d98e764a9a8c2c4110991447620584112239450e23684a891a3103425f481d8cea234447a452b8b0e14ac1f1881d0a5144769808cc8a18b01142014fb98c9a1b926f7c46b0b6527ae04a869702be057422a804b13d302b407748ff834a4312382c93d106e079a082d2bd02091bf608a84ca820b0414268813f199a1bf466384df09aa331466480950e0a1d5608a815c8e0b041466686fd198e137c66284d1027e0254667869708aa1354664820723e2044c2378159009603ba37ecccf199a04142688def198a136466484691f722d4c47f80750dfa334436a85d5095a05047d046fd8b7a11a42bc89e913d61c142f7817702fe05f446d8ccb195a435488e84c90996158420b86fd0eaa47ba88ec0f302262f9c855c199036e078247fc5bd0af20574079811317ce066447f4fb9820a33346f78cc509b233242348ccf09a2081c0898fa18e12132a6f7c13f199e333408284d1012a1a5c22a83e307e6332c2db8579213a237433d930324cd313e2de88ff8bde)))) (q (q (ReplayFast.packedGroup 6 0x4372a34c27528d14f2605b93c8a9df1d1456854638582518aa3ec34328f94ef615f93bc88cf0f6c23347ed87b61fb24ecc1b713b14cce32994ee9da702c4769529383464a4a8dec3b52379089e2ba9332841f083c113488f806e223aa79c57d29e54ee61a993b8a3ef0c9c8fb5519862e0e0c15282e0a6ff060c9bf55178eee0e848c3550386fe21fc43e8837126e540a9fcc4cd099610649fc491b8a3a246aa8ac4d9081a12f220ec06708721072417d1770b2620baa89c1c90bce1e142ea85b2a8bf117ca2f5511a0d6423c1a08ffeaa1f0ea41ea550daa162a228c7c745231d542e52986c113ed54262be85cb23c9541e3c885b2aa0b1df43bb8a249d9701d40aa4ec39d863b2aa81c1c32a030e8ca7fc7b129fb156c0f141938a0e064a1c3c3870b6544161d19104a9f713c40c94f3989a24da40c98f2b9e56135426f8a429e57293426c8a4083270f741f081929e4b3cac79c82c31e494da61ee83df26d153e60de891ea9ef160429e54f5a5c242fc922506d83460daa82fd05f20da0ccc800517b8b8245ec296443d89ea10f2a79c5cb0a7953c612a83b306d553be29c840696a71a145a9491f8aea247aa76d2dd23460792a75c58b0b2646eaa6dce5d29b6395a204c04b0c9e1022a74c7030dfe18b2a73c49521e1539612a8368a9c71af4316546780ba519a22dc21108b553860328096a9bf053c07354dd84360aec3118026a9b70afc71d54d9802203baa6bce871cba0b3471d54d58b724d8aa69c3c7293150ce0249432a9a3192c0248242a99f053410454a7a94e2152a66cdf31c760b2c72e54cb8ff62152a64c1c32371531e34a87e2a98b192c14b94c38086090aa60c6190dcd51ce1609472a97f19b438954bd855e009aa5dd45b06014db6226809a9cb30d341b44e4b80ca018417f4e47855e4db2129c84904a538de41f8869045638ce300831a9c5f38bc72c8e3304d6391a717ce371c5e09f47254e3784e209a471b48518c762142a5cc6a3055552de0308096a96b19143b954b3883e11d428854b1883e1442a57c255053152b612c829aa95716ec9b154998bc2179ca4c54a98b6e4d8a642c3a31909529e42490eaa94b4a1c1cd8366a947015ca4654a181520aaaa4fc6a705554fa631b865b27d20892a4ec65b0ced526e09080e8a933081c712549780ba5232a4ac065004d524e02e824aa9230e8463a548f80ba0942a46c66304a1522e054946ca9131b3c3165487815a047a96fc05d25bd52160db85bd03a54dd62b89374a4eb49d496e54838bc2179c10254818ff62182a3fc061023d51ae054946b061951f619f9002a8f7161c04e547986ae14e41aa5477806e0fb487180cea8eb00bc84a50dd8c7a51c486e86c4a8e7029ca365471806a4252a37c44321e151b6353831128d721ac155546980ba51a2885c31122160342a34c65d28cf0c4487c8250a8cb17f430186c4a8c7029c155546182fa0dcc494545f881a136425f545d823a491aa0ec03f02825072a2dc6ab0dc54cc62c085d3266151663808417098d515e2e8846909e21b441fd84a6a62b175498a5455889219240228406a8a7161c3b9535589ae4d52a28c57709b217b2a27c16b016a009aa26c577281d512e2bb85f0a893151c2ac85ed2346078a49dc93b127a22c48f184bd0a8e17b2a23c5bd288b462c2f754439e5a3fac168904a8d231a443b95429808a192422484049dcf1ac432882d50dcd3b4e169804901dd3b2e7698ff51fc209dc7654ed39dce09ac1418ed29dcf3b9c13690169d9b174c2ea89189d873b341408275051a3b0a766d429050e09bc7665429a8523b12a20d0331ffa0afc824543f9ffa3cfc1659048a87b010404e542da87a50b479382c71e2950b6164942ca87b3d047ff82c5206950ee0fd8204a873003400e818aa86f002c00b818aa86b008400980eea86719441215431902e239aa17cffb1e7a0b2c823542d85a23f92a15d16b03a1143e8b5850ea85309ec7ec5427a7064912a12d09727ea039a0edc651048107662e380cb03b107460e8858d03b5508e2c485eca84316e42f6541f8096507605680e8a8370ba414e5419816203a2a0bc04d0a85505602680510a79504e1cd9286a8230ab41c794052811503e2dd85eca81b15f42e59407a3ca501c8f6540b83920812a04d1ed23ca05b4a03c04f031150162ce859f0729500e15682dca80347bc37453ff8a1a1a5c22c53fd8a1a43c29fdc56b034213249fcc46f004d4fde26684cb0ad616bc0fd515d8afe45729fac047009614f29f9c645053943269f081f903ee068486453f1820e043401353ef811e022401353eda5d60a729f5c5790bdd4fa633b93e791ae210a9f2c1c903ed4f0e04a93c2a7c7468c96e519fa33e0dfa9f0c1c5033a07d247dc74511f523262db88c8a7bf0ab417053dd833224a29edc677010e23e63fe88f893d714344f553d991ba486a927d24f24894f5e01f80e8a7ab13549e9c45f09814f460658f02a44f489c24353cf855a0e3a210c1a10841209607980bf104a07829e6c1b723714f2e06385c703ad21e62068878a31f463c29653c985760bc49e3c7890f7548be2ba85c10e8a48bc99953c58d821e6a9e1c6970a1a11529e0c6d705c94eee9dd93c32782409a9e1c2bf05963c9a9e0c2c51e594eee7f593bb1fc94efe15f82cd20694ef6163904aa7770b0478a52c98016) (q (ReplayFast.packedGroup 6 0x48fab48c3fd0a794ac623492b0a5d3139404092e8ad1f013414c568d893a124c263568584c20c0a294d6850a515a2e33b83ed112623d2294c4dd0a515a1e07b9686ad1323fc1b556878a525a162ac84c2abcf020c219413d810204f2a11c83521aa22c446d9423097d515ea2b95e6a43b18b4866921ca90b22ac46d92dc82eb0ca40ba533589b24cd4a2853418b7a4d04a42568384921bbc17f5681882e15b29a1c5bd26854dfe6848b9526fe361295ed127257a009a8d3c3b3234d59fe0bf852cacfb02fc0e8567b82fe4ae2b3cc0bf2ca559de0088023031159d68f685430afe43c2b39d209250159c626c8d7cacdf193c48c566d805e18f4114566ba33a5946b2883caacd301340c85333809e4cca925c3b7063e492a87cc31121f2092ab33c883109d52461ce9490accb1034a2588db11561cb2b31c6ef2ae30eccab85661a67e222ab2fc39d07422e22b2ed3090d961ea28d1c39d23465322b2dc4d91765596644383d0a4fb03cc93e5657855a0bea8ccd19923d9595610e821906d9594e0aa815f01e6134425f5651910e45ac937564fa31617c2b26c3a12c89586618f9618ac971cec8a35649836e05f48eb5647846e0b6ab22c3b31f89590e13994a2ab5b0694ad650398116069481c5641843a086c1c752438ec6490ab1fc177257d58f636c82e4ac771034269842eac73193c32691e4ac6f011c0c55635916620e40f0524ba4960e3a99bc4a9095a193c372524ba4964cdab19c5c90d82588491c879aac631cec2a0562fa7064eb26a5c6190dc935066a084d91a9558b631286e4a04b1afc79282c9059e40928c7c5c1231d58ae28083f3095146ee2dd91baaa8f16ecaa3562980c2009a911c3cd2446075ab13cbbd17420f945d650b3a16612a2b12c0410315245628286ec8c1b183448a56218b8e5882b11cca5060a33bab10c0cb03ad587e18b837ea33f141c255416382c605948cf55418c6e08aa475c8eb2a822b22b0ec3090799586e06281d6ac330ecc9e75617812a057a8ead1d503c5431e26990c6a33f467c8c95615a3965772b09c25507820daa898c3f30afe44c40458452ac232124a46560f87e61152aa1c77b2a861e62b06d18b2c110fee1fd9508a66b4cd446f560b8c5a1b1c23582b90d7958262dd85eeac0f1c1caee5605855a561ab01c7112bb9444618d91110555163e36080c90b1e57bab00c47903ad57fe91c81d6919f03dc22f88cf03ad57f615682deabf70ab4a0255a5876e5692869d0d30b6557e61d992f0abef0c2c64f55f585a6043aaf9c3b7266d57c63278400abdf17149e255ed90922012af2d0f12bca1012869c78b21a657ae1ca84738d7611caaf4c4d70909579e86685b2a5770a941c04489a57612229a3c4e108be4d1a898c3df2261579632782dcabc70954a9b55e18c9e191422855df91120f3aaeec3c10f75576e3848728abb3232c41855d7825e06b28c7c181231d558e2e29562abab116c02b8844aba70954a9855d1860a0f42901c5c50d820f2c8b488870b26480aae7c7f11099106e20d8670ab9b13dc85b55cb812a1162ae4c45f115623342a692e6ab8f571c69a83a11ab1571e1ce83a31b1d1186230946cab8b0124abb55c39fe6416419c8f86ab43183cad055078c4e188c1f09506ab83133c38f84c8959f014456755bf809a0912adec095054156ee1098215070956e6116835cab6f05b419755b58d620aeaad9c21704360b6a132c21d06520992ad8c22d05b556be11682e4a5ef110497b55ad84be0db2ad5c16d072556a60b68366ab4f194412255a58e224cdaad1c6b10dc5568630c86e2ab3f158c1b3559d8e661e42acdc415011a115aaccc0f7097d565e23b88ccab2b0954ac9c36506d6067c197559184be0daaac7c6532b1b012c48c558b83324d4aac4c77b0eee3572ac3c25505f5561630986210dc54d162ef9344ab07105422c558180ea0572abfc4d5284155f63288246821f02c407541098212043a159c2b3072955ee35f82e0aaf3097415055778caa0912abac73b2ae70c5c1ac5571855a0c0237ec4fb0e121bf2ab7c5e30822246aab6c2552ad70ab417e55698e121332ab3d0bd237d547e27a951eaacb104c33855638ef64f12ab0c23705c9557e364862caabb0eb41ea4e478606391c180555b845a4d72aacc6c10192121a958c4f5256110d622b843508a9555e0f080f3099d5556032809aaaa7132c26784110a314f1ea2d93c70dc5434e2f2878b21a60e5297cd1ed0afe4be2aa8c4e32841553e10b835495f7137c57d554d84be01caaa5d4eb0f6155262dc93eaaa8f4a0490593eaaa8b158ca78524d83324932aa1d255079941de7e285f920ed5506475830913ad54fe98b84beaa7b54e47e6458f8b16163aa9dcfaf0bf2411aa9cc5f9210d54de1d992ceaa6b09541169531089a4d72a99c25511fe0abc17d5531845a0a62a97d079206a0dec82e552d87be147c2b6552b81b2037c0135039821a097ca925029a0520b3c1609038a05341441649028998b1054662475589f61d52a94c21d04320da2a93d045209e149c7c15525882a01ca5f9c3a1073e2fca2dfc51b0b7e232aa91c98b131e009a958c70925614d160e19344939f273c4e88026aa430ee49f2518589ee4612a8fc709216d54760d183bf03f1546e27c85fb0ac2158c26485af03e54ece2df93b2a7d30a049f450dd85a2) (ReplayFast.packedGroup 6 0x41bc7c35059a0b20cdc1a08ff0a0b33fcc19d9058a0df473c83742b3804e449c15952898b864a22a81c5d50dc242d2a10c62d219a1d44913c3270e7122a62e480c7243e24bc41588a9244d155e45591b525ce155c3d74b0b8af246da577c7670ee51fce3f98aef0fba2c2a9c2c3ad21814cfe2bb84df2ac642f4a1051978efa070c1d19502a14b05f49c24b0f8b925be2586c77b21492c260e4974c8fe72c2c3e787f295c309549ae96bf05412ae60d19196954b59841e647498a924cfa306c3710c1a1d223f9d74b0fe62c3c5868b09154a2ae4ba79422954b2a943f98b0f2e962c240d183c72dca0834570486f8e764ad23f9c7c516151906949833d8b62581a0b1c77b073a070c4ec89350b92540c98b8163067a1904397892510de487c3f986390e915d4e1168b5305355d461b89168ae9f06dc5524ae1a3fe2b826f7cdef0c595d361dc90baae971f6c58553b581e65472981c885276a24748da854926054a5694a931711b5593e1b885792c9d063e0b4818ea49f05f41b8924eae9345acb1046d18da218b299ac577081a4cd2ba3c0dd01ca009aba2c1a318a15d0e26a94212dee236a628c1f518a207ea8e0d1c11f895d061d482baa9c7147c29085a70b52538ab9fcf771fa20d0c7dd48978c7e225aa50c6a329415cf623d842707d95cee2208400ae730af437348978a4e44bc44b874aae6f12d427357359f8a0dec7d557338c321a6aac6c6492b195cc616a94c4ae5f3e7c7d782691f4d5cb60938f068c831cbc18d43458c820d1401c8228ae5700341578242ae5318dc1145727909e216cb92c251000a0aaab91c1a30f7616c40fd572187422482912c57b24495c6e0e281f2a7670474106951ca2ff06048bf822689f313e49d94435ae3610d428c571f8042004c075571d8ca647c2b8dc5870b0a1462b8cc16b039d5c5e2e385c91b6d5bf68b588dd25b953b688382450c96115aa18c1b729d943460ff90d0827750c409d516fa2de451a7ced6fd1f39569ead382e1047d5c5685f92beae27010cb88c64b0489143e2e280c70a1e4eb2adfc3532b7d5c3e02a802b0246021ab86c63508b60fb4449884687df190c41e889307de08a2b85c4dd2a355b3e9249146a887510cb6750d3877a07243c585e521a510ce2a58559086542be0e4878b215e47ca830c27121d5400e35c82ba9c534184801833320dd389e7138e290b65366e26e8d9aae13236c43d921506fd1fae3bb83a1036e47541e6855b0fd5130645591b509815c1e1d087770f665c1685391b8ae071704b75564b8b9245ac8ca92bf2c9646fab80c823124a4afc97a964b82ee592ab7fd4f70ecd51c614094709feb02940684fe99fd23fd413a8fda9f3b3e6c7ce828b1f45510eb7f944305963d02b7fc2d1059a3cb2b67cfff2d9e510ab7ed6fd050209f47e156fd9f6a0a147d656fba2b64d22b7cc17d12415bde2ed85b924ed4c1e0b58188898714742908766827b139409e44b78a9a12dc46544c1898613042ab9306adcb486c473888d11ba45ac46d91b510f616f42bc877d073e06f43d98381288e0f340eb837528e54ece08993b303fe166c2cf84c90ad607cab1ac7092d39162626e963511b65b942c443ef83020fbab7ac621065d46062a49180ade70e84b78c37107955bbe0bf91d6addb16f42f756eb82fe2482b74c1c3073a0792b43c3a12d0d555e0ca856b2aad5b9e8fd9614adc31a3c34191faa52b070c3be92950be15a1e8da90d52dc158d645590d52d0d162696e85f10b1258d2a8dc5bb25b9545e1d092ff89ba151e97f88db0a8d47163ae8581238933160468cc4a8930dc48b353b383fe546a2b9c57327654dbe1d9936ea84b1474a1254238b76545a9fdc19d27f5366e2728d9aa20b0e8c0e180f709ba4414a249422aacf16ecab39608adb71d6429d5697869e1cd43b355998eda448aa80c5bb2d2d49ee1b9927aa62f070c8da90d50efa54022a3c0f709ba5b6c2f8858d0b12151c0f293172b3158d62a59634adcb163496e563581ee58d4260452981ee1374b6d92dd0736236c3dd90d511561bbc29456e38d121dca902c3a124095b860f281e70b261552b6fc4e528955b761b783d0adb7137496e92ff11b55b66393872109555b5e341841308a15b5638784ceada7137407b857711d2103446d942311562f323f5c7eb11091ed686a91b50f661ed42c994fcada319543b353b5874222144458923236a478c9da8554ad9f0b3c78a56cd809a091ab65d20b03595b2635886e4ad8f19343b356c58d7e4f7ab61cb530ee55b061f083dd095d09961958264a43f1ddc3cd4f61a43e06c277fceff025e3d82b5fc043276d5af6388969ca3fb192c14991fc8e8f18343a356bb8d2a448ab5cc7770f655ade15b80bcad6b206490490d511be5ad2b38d6711acd20de8f188372d6b4fac2c691b898af161c62b56b38d2a55143b956b18b0247bab57c69308a9551e2bc9546a5ff22ac86a80f703ce07942ac92fead5b06640f356ab8af25822b54c3c12caa5852b52c56b06d51a2e34596a4abeb0124afa56a790ca0c42b52c67f0c595a8e23680bca6f7147c9bd56a18b76458ab4fc25f2a6d553e10e954ead3b0454279969b88d2132a99cc4ab095a14e499c56998ef616ecb049697a17a1e6ab4ac3090616275ab49c4ff0e515166af18c8ca8af14742f1846909e25164a2b523f8bc6))) (q (ReplayFast.packedGroup 6 0x1f243ef8a612956296a474d3ab12ae4c8450c89ef14b2261c2e1801300364dac2c2858702fe296c5218099010213944748eeb11ba145c8b587d7257e297a9d5c1fd2f494c864c389ef14b2004c012818b26421f7c52d53218aea05fc4648a4d8e7648824f7c3dd2662160452f93210ec2261ca8487c923ca150452d8a610b3a167c2e881770eee293490d88dd22d6465495f93c5143242e44f7532187ba4cc452f858100260094990818929e54dae2f381a32a594c8652d85bb14060f740098025130e0624b18904098b315dc62c4881836a4c8237dc7e911011be637c86030df54d9604292aea53305440765273ae9223728b2c6d32abd410690d817d25313a5e32a969699e71a8ca314cef892e03a238ac2dd0e2a3b0a675c1251d2d339646e916b2759337eb0485490215330e946927291e3084433188f0996b478c90d4bf182fa49aa5b0d201241a025a569c11d199927ee13590408f031d4c3c04747acfe5e6431f874693f31df48b247658eca33bc675476596c233945f88ad30eca330c2de93630f9233ca3b2cad319ca2fc45b0921b11ba45ac4fd89f90eca32d40be92b895a72d846728bf1250e066490d88db21aa041494791932fe633cc66186ef0e225fa466f93ab0b122b4a672cce519860ed48be81a316c216f42bc91b3196a05f4bf681fd06d64d949b592a0a6cb4d9456957eda36632d4082837121625fb2672c1a30bce2d8490d88dd22d616f49228cb522be477c67281770a3a1d842c085412f0a0d742b687732feb10dc87857f3873a0e8466195f319e55f76bee9098afe3031c84c90bf03a15b7618596dca3531ed48d4476587520f1c18f950f071e0d9467082b9056e097c1308764afdf17bc2a59192afdb33cc6778ceb0af20f1c5b0928f2f522fc484f8cc299df1f6c67757eb8ec2451ab11c11d2a394eaebf5976517e24eac65a97ed19e61f24af981050e0e578cb118facafdb5d945f883a12a1e04129d5c19927555fae8b88bf103325fac65a93aba7562d82bf5cbf10bd25fac67983a1020a33843b09388afd71f2410357e986ea0dc44eb95e319695f9e38897a6a2cb45943d957e58fb62d7a985c1a326155f8e1b88181250131562bd8c54afc350549db57df8432085c14d57dda17e4f2a1c8c3910731332e2ea8ccaafb75f6c7f682711fbd5f6e135827d201d3b3e8ed81ac9d8f3b6c76782691d8d46ae8d58300afb30ae41cc55df86e23dd298dc041263548960569092a02f577c912500ba02e0a0480557d784ee3b42beac50109594a7e042929e8807013c20156ef836e15d4b7754578ba2515a9bdc021004a073c9bd56eb8b865baabe9c1b70332494a8ebc1b723ad5f468b5915eaf9f191438a86e4af9b0154214808711f219e2be5c49725ed44fe025913eaf9319248f8474b8f261d2abe3cfab05863eba897c03b225d440e32e805d22050fbe1f788f4af8b01149a657c39606032c55442c59f560b147cf57c18c421d9abdfd7bb2f7b3ebc78482c11f555eee15e80ecaf73107c04c57b791ee2152b7dc25f2df55ed60ff97a4af67334448857b186e24eaabd7d0df0a815eb60ff917c8f6b0e843da52758b7a06f40629274af5724dc418877d0aaa464ab84c1bd2e115ea61cf9446a69f4d3c107541780a2505abd3d2930b624c8abd2c1112a395e8e2e1817f073a2482bd0c08109b604e2bcfc4210ad9474e1d0931723a547560e191d4af3b1df43d9555988be5562bcdc1b723aa0f342ad8885110e46d48b5926f0f611e063c09308a78b17249e2413b8b7a0314184813aaf3305fc9335797a706477abcac5bd23bd4b9e0fe9764a45348a4973579383fa0f52bc8d6210b2657babc7c4810f355e369c192b8af1705dcbc2530187164c02bc4c22d275d59fe2e1967e881f230c2c9840eaf0f05f41b8978703a2209c8b59209110e06ac09a83d0af0f04cc098926b87a249ac0d540c1818603043f2889107e15e163b096b0af07026477557818b8605fc0e9577f8b8e031caf453978bba170c28d81bd22be1df49cb528582fe16f42bc92850bd95df692491ecaef7174c2d95779836e508a91cd23925695dde2e483a1036e1facb3089d92eda04941a1916103c95dd686a934aaee7208c8b591b511ba1ec42a485eeaee31afc90f576f8dde1ecabb6c1b70742075c41190d5236a4d2cbb5c55b021549061839240aed313647d9413b82764b72467c1b7018e135c4675767825e0f42bb2c1112a41577e90495deaec7070c1ce91baaec3070c8dd562b91ba19ec11352c18b0e4b02898d75f0b5e167c280915d2c5605ac98380db22624922bafc5af0b3e14041fb80e10951507e24b941eab7f1954adf838f280a0d3c39a91072dfd5d7632a95beaeb7087410c8364ae4b07243c583bd0729435e33186a72e49239688490e921ae180c4725103a2060942bacc6450dc55d5e2e883f3094d5d561e2811d0f7616b42d884cf0ad607eaa63d4c70ee55d3e66882ed27c14a8695085ee81e3436c35880f10575462e8c5921aae9b048c0d650e3843a086c1cc48eb91d60414640830715e53c1e78381231d69035687180d4ae9710a4a3b4d4b8c1e352ab5fc21904360bfab30c3a1036e1ddc8ce95638ab645a29dfc667088a4ef62c08406a297452c34d4fe59fca4efc9de90269fcb3fac7ff82c31fc9473e0e381f284ef0a0c13b8fdca0df) (q (ReplayFast.packedGroup 6 0x1f4c090801300364dac2c3809914922a4207ac7d313a1030642887c3139e291c26e8a2f141e1df409083dd07ae008400d85bb26c627c408f82051282259c52e92dd11ba45ac8ca81d7257e4bd43cd8f4d1f8e05fc0bc863901ea03024f8ca470f86273c26e85e7145e283c50081210026006c9b583af034654b42c38367013227c44c0808115233bac3ee851693e316ec96e88dd232a45ac46d887b0efa06f493a81d7257e1e6c05f817f0d7e54644f84a018f86273c5238163145e283c5488a3d0b764d8c5004a91948e058c2bc89cf0f8628bc50783dd266228c42db9105140326c49b58587145228044bd4851948e1f0c4e784dd0b72058c4288a2f141e15e488289b108ea0484009801b26d64c2c2c3809713be144c03f8eea90a3291c3e18a2f139e283c2dc845f09ba1df42ed87dd0af24b7446e8a9110a216fc0de89989523143c4cc4a4981022922523ca2f0f86273c50789e5148e2a42758c7610a75291e51789cf26d626440908013004a006c2c0858714ce062c04c8a4702fe02047584a91945e058c51a8f391391283e54284dd133e06f42de8a0e939f28bc3e189cf13ca44444b28a85133e06f45488a0fa5c253d446e8a0f22d607541ee817702fe4c8453a4a9189b2292c2b78a90a2231f2488851bb89b226042b78998948b29b42b78a44a223273c0b18a3f02c628bc51a87c312f627945008a290b0e486c46e916b232a44443de8a3ca2230f7495f92f502ee05fc39d8541146128061ee84d923ba4b84a7a93310b0223745008a3d22d61d848dd49cf945e058c3e19111139e26c42f38a3503464daca968587145213648ee897aa50b236cabf51dda50a28c24e7c163222228bc4e78a34a22344443ee8961275627328ddd63f0a81273e1d181c30af246ec8dc90d511b642742f889cf10a1444651789e51e731f749b18a789c5304bca394cb9a0b238a2530ccb9269527964f289910b92170c4b54a5f87ba29149988a4893cb16ec4f24a5d838606f44b34a2f945e058c3ef858526d626c252cc1ff241d28be0b187c3145e1f443ef8a3d0bb6070c22f8a5d10624b6452c4a5d8ef616fc5018a30945f058c3e88a2e94b31f1c51f4a2f945e1f7c5164a2f83ba17841bc851f004a00842e681cf145d290e3e387db152128be3e3950693cb16f42db8a5a939f1f0c26c84d11e724da4524485187ba29b49988a8882c727940b187c28adf14349b44463881a136462c81b1085e18d41ba881c82c7118c1ce856f2f464a1c0b1896b140629c43e78a6c82c75e8c5218163140629d22b7c463133215bc3ed8a428adf1f3c4ce44638ade118c4ce87cf1331118e428856f037a118c50c877d130e25ac2bc97a9243616f41b888dd22d6477c0eb8179139d28661ee8a7526622a524e7c8e7111a236c8da887b037a0e7c1bf83810f661ec41e680a70d4e1da4160911092d70f7452e446387ae457c8b588dd243625ac3be846292d7261c54244638bb6457c41185c30a3606f4466846322d6221c41388c3236a21ec2ba839f0f6656ec3d883cb0de61da43a348518ade0f741eb8013004a008400d894112ce27544e781bd0efa0e7c99889c10aea170c48f915f272e208c413916b08c621ec8da88c3110e0dfc3d983cb0e5e1bcc3a3c3710e8d15be428856f12ce28644e088dd1406486c4e4456f8ef6179c4c381a326d654b42b78a67131e29d4b04839f077e5c22428c85112ce267c4c3839f132246b41ba930b12d521463bd85c10aea146c31383790c461e4c3c885db037a457c9518823105245ac416887b236a233440a888711ba24c422f846524361e6c5178987150a0e7c3d9936b07020f2c1e684b90b0e0b0c1ba885128da5e845234a2f93722724a6985cd26f527964f28a2f12ce1ef44e88a1911ba486c3e389c894330f748b5919522be4afc97a8a19138128be1ee839d14b21f1c5178a5b250e2976540933114cd296e1ee8013004a008400d952326622672517c0a121aa236cbd18a2e94b31f1c521c1c3073a46ec0508831232a45ac1ee899122be4afc97a8a67143305dc39d90ec93cb28644c389e51486457c8b588dd213a1ef45404a438f7a26724f2c987143215d4521915f22d623749b596090b0e291c985926313c9290e3e28998945f42744c84a19a9561f145364a0387ba004c01294f32a1227be3b081889377477494049878b0a4daa4abc575231d1f0e3e187db14b91f0e52d857912ae297cb0488dd22d6557c501963114b21f0c4dd91b3148628623e1c9ef14c21f0c517898714b558c64f78a610f8628bc52d96311376261e9478986ac631f0c51794d3034654b62c0952caabf27bc530895714be1f0c5178a5b0af25824473888d11ba19ec11396f314b226eca55c58126d5255e4f78a610f8628bc52d898724364a3c46e89bb22d6255c84f8a1892af0f748af895693df296c4f794ab0f7a297aa55c9bb130e15e4b0488dd22d60f740db92b911de05dc0bf8a0314b24c862c087610a8127be52d89ef14321f0c0e483bd2e8927be2bc89ef13761ef452f960911ba45ac9b5858114b2290e8af898693df1f0c517839d250e261a4abd33114b11f0e3e987c291d30a5cb8947c393de29643e18a0314be1f7c52d8571105e261a3e1d321143223a44dd87c312ae297a3e1c8e91376261c9908a1913de29642e187c30fbe29849b18a5a92af) (ReplayFast.packedGroup 6 0x4654a2f80f32ae2268c3e789d10eee57ba07cc7c3018203d40c9856f1e56151c42887dd128a1f142b785790332254407c83d70be2236c07d968687af295c525957f081a236c86a88ab179a03ee07995f881f3066407c8a571496279c2dc808506ea17aa07cc1990af20f5c37986f1074253ac2f88923106e5ad446d88dd11be24f4b439205114a227caa580f301f603e425d84b90b1a06fc3b4896713c627844a1848308c601f446983e70859259e1ba81b1079e0214182957113d925460cc85790026185400d8a29145a10342dc957f11b6237c86a88ab113e2f3407995f92ae2277c04e8243010a33542f5894785160a1476249458ade285c50a8a130aee55fc46d88df236a227c90487c5144e1bcc37883a10aee25141eb81992a961da42318075010a5aec4ed492d836e23ba428c56f0f8a24b43ee89471482292c51485b910a24b724a3d66512a2233c516492d8ade24b22a3c56f1e561f0c3778547125b26e4b3289b68a8f15bc2a38a410dde3cac4a88967119f512c428c7b511b5151e2b78f2b0f861f7437796650ade151c292885114be28a4bbc870714952146b3289808a8f1bbc2b7854710a222ac46d957f26ea15dc52248518dde15bc8638a450e0e46a45254547945228c486388e126e90eae2bb90c711564a120c9c0f501821f0c010801b128e064c08f83ab10a2151c3e286ef0f8613742c489b913a227543bb893a8a8f151c4e88a550b72233c4ce45478a8e25442dd84dd2a362374452892c92a31f1452b492daab224b43e28a26925b1f14ab889fc8a8f16ec49684dd12a2151ca8d839b07422374452899f140a0c0415687dd14252816aac87dd0209267e26e85470742259e3ee8a2c92a3188c30a89b9135e55c4b8f89a30dd61b040648f00925b137407b89b9135e27443e285b913aa1ddc49d86ef2ae2268caac88a7125a57ba49dc5b908be24ec2ab87af11b615242f648518f9e0eae1d585e90a2a006c010811f0f86251c2f489cd14a6082451743ab8bd2145400d8021023e1f0c4a380c10c4618743e98a210f921c4c1d580f713990eae30a86230dc613747b895712a19064e07a819312a2259c4288a890f0a07241d5925c90a325443eb885092ef0834a90496781ea259c4a84483903a18d4318848292e718d440e49518182064c51287cf0bd203041ee801307be006c28a8972832717a406083dd00260f7c00d81930a2a25444b9ca4d142a161c22984510d32025a4a8c5e9032614543e18947002600840748a530f26185431186e309ba26640638f4727be542a0c9c7930f8603044a3819310a31f0c4a384dd0bd2004c313861500364dac8d985810b0e1d9c28980992d66214477541938b76285c0c988dd22d622948ca897707ba031cbbf93cb03a2164c0bb87990e76149c8768a1c928f25843ee895512a2251c4a64951818225444b3c5e9129f08348be40f592ce03d44a7897312aa25344b089478f8a2594947894692e703d43ee8960929f267c07a83e10a3e544c4b185792c12237433d91b3129e089c4f787f292cf25cc07a8013003602644cf89670f8613742f4917d041a4c2c4288a9092e729d44b3c0f50bd21f0c4f289ef12ce28144e6857909ba17a44f285ed11b643540cc9353036e26624b3c57909ba17b446d90d5002600940c585e9040a006c04c896703324d4cb6981b71301259e4db8967138202044b9499f81ea03043e18951133e293450a857914ea26bc07b8199189e25da53ac58726d529362f480c10f86107c28b841f12a21374009801b01025e0a4cfc0f50182281450a899f12ed064e26e83dd2e16064a502c4ff26d1267e4a885e90026009400d841f0fba27bc04c820d0102062c50e897382fe3ab20c9d375144a4cc450e40f581ea03043e18013004a25dc4f7818b143a05fc510856f0a0e285426c8f8e82af0e6c9a540f581ea17a48b889ef02ae081c4b9921b11ba45ac3ee819292e745c42f48157040e1f744cc4927844e25ca0abc9ef0bd203d44f2815709a2141c96e88dd22d626640c9c1b71e7229b20abca0513de03d43e181931332486c46e88df22d648240ab8a6c8327004c01289ef031617a44f283dd0042006c0c98a4d2376267ca91899d25ba3dec7e988dd0a4e249a526d21b11ba237c8b5920902ae29d4947950f1461055e2b881b703325e040bf8c4f035a02fc079807502ad03d68b887c3002600944b380f513de27040c5817f139a15bc28389b709b23dea07ad1710bd2081c8b889670026009407a89ef0af227040c5882f02fe232452689a6940b45c43e289cd0f8a1ef42f489e50f160eecaf989ef23ba495c4c7921b217e281292bc9ef23ba427446e916b0bd227945028998a3bb26749c08a7093df0f7400980250b0217448f289ef222128160db83dd0c46185495c81d702ee02fc8888a05063e586496786e505d65b042cf8398940b05fc4778a04a2231744a7b5105a5c6237279cc5bd24ad2976bd382f703f129260bb873b1401291e05f978093e3174c1ee8013004a27c429e4a2f89ae4cf2507d38322bd28062e492bf105a24c48df49f1a3ca1d8c0c441798dde05e4a2f49cf89fe1b64bab491583fe24524a0d4f3277254220bcc0f302c70f0cb9140c182c603040bc87c514712146040807f13c105e63e480c18f8628bc4e78a0f148e13742bc85f111b64c5c0608a0101ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9448580291e66415c82a8f63014a049c25a805b20a2510ca6290df1dc2099c14980551d46404a02dc71b0e421c9c792890b00520af41f196d900b65314a21405b9e66415423e8f6320ae12d409381591dc22bfc21390b715f100a64858727208e242c3908f251ebe242c38d904d057a094c02d8f1d05ce3c8c1638f130c96531414990df04863a747978029025622e202dc4b50d3e19cc1cd82bd05920b4423f80a5024e017c407880d1026250c46c87ed117a220c49b893909d2139c45086f70df2227c2ec85fd0c0e1824330865f0d8616ec3bb81a71146232c02d81670fd200dc0158430834f39141738e5280bf049c052847f096a03fc080800100aa017c02d8de1034e242448788031176033c27488a12dda5dd446d41a78bbe11fc34f86f70df217f432f855d114222d445b84671006236406786c30b9206dc0858777034d2286274857709cd15762ef855d114220e449e93049bc338c4a628de092871a7c406881311b2220c37b86f90bfa197c08586c292171c6c39087271e4a0af474d82e71d563d041668e9912863be478d8f0f04a71a7c25a805d0cc61bdc129890a9d331c9c79e8efd0e363d0c09694c50c961a7c77a826721be090c0148e9904e609c474f4e999d323c8445cc47b11713bd625a8f1f1db3198ca4b8ed5acce1bda755ce9b05ce1c6c39087271e4a0af416582cf1d563f8c7ac90072012017433180a5024e12d407f8253101d3aae17387270e421c6c32594c51d5601341219087203e3bbc8468f6d04ce04b402b8ed9292d3aaea62864b05ce1c9c390871b1e0a090c1338eab1dea3b547ca81a920e13bd67b381a91e913b5676a907303523e5a76ac055014a04bc25a80ff101e2124b218f7f03524062755ceeb1dea3b54755812d014a3c4602e84b51d473a8ca4b4f058e4e53140ac82e70e421c6c02896d91dde3c14144827320313c160289087025e2b0c84890211ede590c02b8ed9814a12d4751c84d102203fa561c42708fa2b0c34b8af89d371c6c39087271e4a0af417f8f110c965314149815921be090cb6c804d1e2e3a6c16782c1205240ec76c8f5d08fa04b41448ac29d373a6c0d48ea31e093c961768f199e323c947a08ea385863c9a74dce9b05863a8a792cf19059e0b0481a4f19a0963cb416490269e2f409479282c120593c4678882cb059e0b047f34f119e223c6415f8f289e230b0c1668f109e0315d48bd4d9789ca365a756d68711b50d06837947d1efa0d047c94e479ace138457943898d4e528c87982aa870f0e241c348b994be109c44a88b92e6d32b60b6818a98af54042f84bcd87424c0a44bc03b112d154e2e196f8896f154c25b4a91877a42ba542c0312e19143e271850e94eb0e7494a4a6d8af64ba207ac57101e9299e2e4921e897715ec25d4a618aea5e6252fc63b2e792966165947087e3190c1f84a578586528252ac2d5223d294e35597ce949b0514a0f4a458aea59fa521c63f225d29062de9716945f0f04ad64a2785b250ca239c0bb08e528962e891c4942f53ec0604a158fba315a505c5d52cb92816b5f8e4693fb174c99c49fb8bb657224fbc0e32c7927b62e0937293cf02549ff49e5811248d21f8c03d07e1278e2de8a6093c30e748ea49df818e17148b59195279607442c9817722dd276e0db961a93a30bec12f952a935f1b744d1c26106d5267e01f933a930f1e346564967807e02c4a6f49518c7a42524a2c5d12d21250e7f682cf1e2d09be4a1826f1fda09d4802426f84de09a48294943a046403c1408fde84f325144a18fe904e209e47f74945928a402c13e8285202125167ed8fd905163f824a1c26904de27ea464c6112f8121e626a8b0690a315042eb43f7895a145c1fb84ae8f872124125472da12a17f4a47461d82220c0a2f6c28b0ce917ae2de94308b7f1c44baa456f90464a222a3c5bd208112ee26d8878890749ccabf40e98026006c04c802101d228b44bd8955231a28a21f3c34d069e150a0f2c1890a8503d60bf88c8818303040f280f50fb627320f2c1e501ea0f9c3ed8a3887cf1f7c07a41e583ca290c07a41e581ea07943ed87d11511079607a83a10fb6280c4cc970314d905e60db81e481eb03d40bc83e71509118e0be95de87cf1f1453c4193840e3f320bcc0f502f2064c51a41dfa2d64a220bcc0f5018227244c889e507420f7453c87cf15022764b81873b1242299c0bb90ec818303d40bc89870182287c0ef83d7878e253a07cc0f907a1077e4c380f5146a03d40c9c7dd14f105e6060819302f21f6cbb28a20832707fc0bcc0f5018245c450f40fb8b0a296207cd3a5111103d607a819301f203ec0ef917101821f0c513817914ea28520bcc57909aa16e42f688db115605e4b3241df8f8603d40c980f901f603040ef83d70b7228842b78a1528a223741e3845f0bd2176c9b583bf2e8a1f3c2c081b52a0a16fc50e43d78182284c3ee8a2083bf064c8b880f881f703048b88a1681f303d407c8a5301f203ec3e189cd018228843de8a8909aa16e496e88dd22d6236c45590d52be61bbc9e9872d0ab20f5c0ef89992c4223bc4fb961914150f5e9a5899881f71f0c4e680c10c4618743898a2109aa16e496e88db11ba43548b58199133206dc0f080f32ae258844fb40f9832603d406087c30ade151c07c89b9135e26dc3e2857713aa55fc46d88dd1156) (ReplayFast.packedGroup 6 0x21b2153ce110902383210fc05b043e3952127c2cb1c71087e2b382eb05de0daa02dc21f043a016c1be866d1cd2093c1ae860b05820cc471c86031d09093e02d837d0cda0a9c10f821d054a02fc290851f069e093c31f437d817e0a9c10f821d00b60a942af8609069e18fc1be82e08c7f38242af82c10ee6147438e92ab16bd182605f82c1054a0d7416d876d053609e44eb46038c7e44f467945ed8d5619343d186e4871300d40198e0286fb119c3b942f98a3a15942af82f8854f0a9c70442f9acde57c40228458854f016c16080a7054a02fc2d3859900660a9c17084ad1cfa3a1409986a308fe034466d88090e36241474086310d890a9e73e821f00b602fc16082a50a3a04cc15382f905b61c5c95542f9843a119c74086ab0a42147c328837d0c5a39a43198659051619d446b96a6854f04cc10e84670d5600cc16080a70662148428f80cd100a20fc47b8e812a8238e4328837d0c5a39a431986590bd9087e10f8e6680b7087c733860305f20d3c16080a7054a14747268e891d1639a413882a707123a046f3805b28aa39e2301c2f90582029c19886031c8638d4716949f04e2198ca534603858200d4301883b0c7e1d2c11146038582029c88490e9293e39cc728827d28c6180c87542f9843e399c19882f906fa0b040538e891cd238e4a4f913d0c7d0df61a78e8a85f3086415285210a3e147417c837b1d0219a4149864b00b6538c3168e79159e1b3c86f437b8e760d7217cc73b0abe4aca153c6331d1239a4a4f97b7054d0aae32d86330bd90a9e32d85ec849f08e49ac82e0843f093c1be821f062e0b0405383311c0e0d6c31f883b221243a4a4f8e130f86381410c866d0c1652e4708424f86fa00d416080a706620594127949f1c6e2152127c2ab06fa0a9c3048e7306f6093c73682f91bf9093e127874b84d23922127c2c10662093c724460990020aae1be821f054e0dec18b82c1014e0cc4290851f04fa18fc1ad883b108620f488490e911ae217ca4f8609043252e4155869d0bfe180c3a582f51d26193431686690cea3a423a5c2191d1e3a34336860b8a42147c9ad4609814e0b04a4f82ab0c0641847288e4f0c12049417c8dfa8c130b04188437d866239a43048e0302ca0df4716884b0fde0c6c305860528c643cc830437d8c12380c734831706b60a9c1bd8e3d05ea390c1be81a91bb90df601982c1014e527c42c88071c2a086439d837b1c7a0df415280bf0b56169c28f851d0a46019417980bd1bf2009c092912d008a034471f847d1c82054c48f87f28c130a9c1bd860911761d2a42bc1ef040d212e42588570f87418430194628c1339a416080a7293e215442486091c9a09c48924609814e0b04a4f88590dde0a9c1bd831711da08e411b88f10cd2029c160949f21d2217415280bf06b23a04170828b0c121f0c7119473078e1eac0998e7d0f4617e439287e291e3085c05382a5042602fc2d585a70a42147c28e85230c5a538c367966f1c1239dc73c803302ca0f643f88053126e009a476c8ed0582275c14582891d0253146f348ed84ce0a447148de6917739dc17a8e8890030a9c1bd8e6d05ea39ca3e1c6a7293e196c42d88830de91d2e18b83198ace0da2153c2c1014e0cc470483190fde215c153463f806a09f4111460985160c3a02dc74b07c602fc3258e550b4e14742cc82c100b612bc304863f1bd612043e1824319ae01342938dd88f8702fc170463f817e395416082e1017e16641f185a7095e147412189d7009a0a2470384e91ce1182602d8e5505821d2c01b80a71bce04bc3048e71090233cc40080d08c131d2c6f381a91caa192c1498de704ce18fc1ec82170a42147c47686650c5a1a74726805728c61f0c42a405b9caa0b043a5863f07b2029c10b84670c12099c14988bb11da05dc0d4805b1bda198ca53949e91db0a4c1338e550582029c74486a7293e216c4768dd91bbe0d34478872f1bc523b616080a70712393245dcde51ce60e2472446099cd21d2c45d8609069a3822304c74b042e119c72a88bb058223b46f3812f13ae00dc05383311d122424733949f071211f439788551c9a39f443487fb0cd2001c304841f010d23b61448de6917705dc02fc05f1cd11d2e31f8e55014e0cc410b94c5052e0af445d846711da149c485847508fa3a2473e949f089a1c8c30488552b42245c3a5490b814e446444890e9293e3a22476c8bb0c7e0f64485847d298a0af414b8e55014e084c48786a7293e21547048e7d069a113473386090e5e1964476493785e602f2487c21708ce3a22485c8bb298a0a5c01b8e55014e242610b8467057a18fc1ec864b0426148428f8e091d120d343538e6705561cbc42a889511da0fb432c841f22ca1a6a45dd4c5057a39542b389091c120d3445d49099d0a149c053888f112243a4a5c48bb86d2192c10b85670cd2538c45cc2f506cd22de17a94e2916b11d456748a3a212590a450c50102b1203628e85650abe115c22c8497159d1fb628e85232cd11fa620f90ee8d8719543b94661808a59ba32fc41f013d182632287230d351576215867888cf199423344e98a4e120466b44e788522a12233c5210a3e19149ac42c980aa04a404342c78abe1dca129c51d0a4658920d3c03f0a3e148c056962882cf1474291818a80bf38240d48de680b7377c0d48e0480531c9c390871b057a)) (q (ReplayFast.packedGroup 6 0x68c52e836a9c1f3eec7db8333066e0cd47e88f9f2eba3dda706cfbb1f3e0cfc7bb4e0b817e381e497882b03a1381618f95ac9c0717442c091e49bfb066490d8c4f2682237c091937c999316142fd46a18c723322153c3a102161da43b5854f0eee17742e481b713b21fac153976d106246544658a670d4218e4167847919910a9e0db82a699bb33cc66e4dfb818a4902663c5bd2c36587409d81b51bf51de63bc8cc70f3537ee07992fa9bf3237484c4df58f160e62281d415047d01e60e881d5035600ac0dd81b900fe01e42814ded879a37ae442888b1bd346d48f18cde9bcb063465683569bc7425c8ac4de183460efc6694ddf8b923c326eec57b113e4824996842e9bb30d3cabb4cf399e604b409a8ea499e73ad40958f4a99bb3ecc75e812f1e1532ee31b8287212932d630794c0990f367c1f28dc497d317542564aff8b0215b257cc5d125892a162c3845288b7015c22d842b005a2112435c2c30252295c4358310928716f4b7e81d082e31f240b84939996a24ba49bc87b0705245e0de85c92bfe4bd2487c3412b6e32e2484c57d280d2406b9a8fb68f87086410d82fc8f0f002c98c474982fa0dcc9bc463daeba1f0a0b8c7c702e2243c3c3863d031a34140bf89011eed18f648781711a0e1e1c3a4863d037a2422487c7c70f0e1d2431e8171214a1f146c5490b801a497a31ec1710f1618f43e48cf48c7b05c43a487870c7a1f240db878b11de45ac46e87c7243634d2484c5810fd24f6231ec7c90c7a05c43c587c71a6918f60b8878b0f9218f460149018b62081c1e197448f0f05c43e489010f161d245bc87c7172615e44bd89790f0e1e243ba859d2ace463c39d8b910b021dcc8f2940916a6441c82c4903830223ea480c1710f922d9a478c085258d23b60c08b908e931dfc3a481710f922e5a46cc6490c8e47923a4c74902e21dfc3c588d90b7a1f24a138d3891b31f240b8877f0f8e363245dc25d23f5212e0de85c713f6208c92248078b7a509a3dbc00f01351d263bf81710f92342a0b8c7490f8e0e6c0b8878b078e1e1cac98807040e3eec12a87b7073a0dd45e747b786ea316a3a4c7b71f8a1f1c3db83c70b625d14103413f8c621a7c09f867482e31e2c425878711b2087485695b7004a05c43c387890f1616a42f287b70e92564c7c58343067e41ec7fb876f0caa22ea46cc84b0f6e1d2482d833506663e2c7fb804d031205a41b348bba2b618b245ad2bf27422c32447c62d04c2564a425c84b10db0dc47dd484b900e0f1c404c7c7040d201e3e3839b0b620f1cba24805a20e4792400c1bd27324bd23f4c5c90eea16748b5919503aa47643cc47c3a20e1954b7f47498f6e418a32cc65127e518f62f481a3078616c462846098ca219341a0451f90f62212274c1a3022207ea1c4d6fb06d50a9e1d0824fa9fa042a115c77d073e0f2c8ce87491115087e0f7814b0411016e2b383668067087c130803309d2016c72a86b10436148428f862d0c9a0d7210fce4d054e0cc411580330712093c30482231076442410f912521d6197474842a780b6395401984e9054e19a432c833104560e241278609044620ec88490eb1c9913a61158609043e13a474287c30c7a1f962408e788f87147431e847508fe1f0c73e463da1ba1a7c74444e99d0a08ac1278033017e0b9419883890c12088c41e885f1086241410f805b1caa1d2c198863d13ae14747448e811bfe1a7c27493e921ba39e420f8475218a506a3e1c6492e751d2e09283108c1300cc71c424f8066093a301c05d2b9d00ce10f805b1caa159430180330e961824345474b8066180c115821f00b639542b286090e9500ce301822b043e016c72a803313ae0b543a5c51d1d0a3a24740869f0cb618c433a88f511b213a436288b51cf100ce2b282bd0d16437c7048e810ca2182c73c8033048619c402182e91bce37fc09797cc8d170b3c7424609a656182a301c0bf0b32180c2d3863f095e08ac28e8609052e3a147048e7909023234293876d1d15182605f86030c7e087c7428de71c123a2473c82cf025e00ac31d848109d224044818895100e223c0bf80d68c0708ac02d8e55043602fc2d385210a3e1664358860b05aa5cc430186810d161c8c86f84a91bce39e473e842708fa321a301c05b1caa3b9c23a8a550c1619a4b98822b043e14743d18e4d1bce38247448e8b025e00acb218057108e213444987fd2232180a115c22b04e239a2115c22b1c9913a634f84810d890a9e10d85210a3e1822115c22b1c7209f4734422b8456099c02d8e55043602fc2d3851d0b320a9c30587c30e960abcb9590df0caa12bc7428e8b1cf20b3c27447c39bce0a24734474b8a3e148c02194948c7f169c28e8599159e43bc22084ac8c17086c290851f0d62194431642a78cd20a9c144828d1cdd0a9e33482a71bd20a2c6f242a78c1e099c02d8e550436147c291804300ca52f4121422b8662016c72a822b043e099c1538dd90512381a153c21b017e16ac2d485a70a3e148c2b385990086019401382e905ce0adc157972b0f7607ec70590df0ca2384415384af059e32ec5f483a319b908ae10d85210a3e14741c48e0305960a0413f8e0f1bb20ba433494551bea383405281250c8608ac420880701a20a9c304c6b12505181e13a92de8423017410891090fca181ca474603810e1fa473c437d900e) (q (ReplayFast.packedGroup 6 0xdac1b381d704be098418b8323017e009c1c186d1095e0a941ff86bc9937201c2bc898b1a0a31841ba97a8991b30bc61e8c1b137e26f43e7839f0c1a30ea617d21b11b6435494b80a11b112f6e03c898f8fba1f245ed87d314a21f4c2de921b11ba45ac3f98b6f075a17a437881a306ce0c5c671921b11b621ec46e85bd1b9606f44c7838297b74eac61c92971b992dbe0de961a94a31df43bd8dce931f0a9436d498b900e347a0e6c0db08da073408396b68da31b1c368492d81ca5582361c64b0d85248e26780c08db745ac8ca81d70f3602fcabd43f781ca591a03cc13b00f22e041d285e9213e2e041d28b9107ee2ef459686db177e1f145dd46db931a26241d0860c87ef0e944c5898f0bd21ef436d8b6f213e2efc5c88579165a06641d0892307ed1b6e3c285d5063e1d6c85a950314160d5c36d8e8c87ef5bc45c843a58fba2eea03cc079143a0fdc6998a1b0af217a409d83a51aa25824473888d125a068c1df974526160dac0e281c718da097c013837507a20c141858d4f197a1fcc28388890db24c42496c3f700f234cc605928f1aa61f146a743a58f9e353a03cc3f70bd2427c1fb8c2f0b7a17a409d820700f20c7c1d2892d243623748b587e30f1657cc1db92cf2b3e5d6c336870b0e220bac0608df5238e167c0da85af23ee1dcc0eb96150c8a1924992492d8f8a486c6c48c3d11ce4a1c446839b259e0954b0c8c9d0df6339a1d2c5e90f561f8c90d88e7111a23748ca83a5251e30ec95a873b2d6658645ed8beb0df70dd4ae843a5a43623748ca916b0af216f42f48d8718361ddc0cc81b7189e03ccb0c8ccd020a35e44ed8a150f36075c3f98d63059e141cbb440798bd20fdc1038c2f0af2063403c8a51076e1f1490d88dd22d624b468d921b11be482446e916b0af216f40be83711ef207440d792a1250207541d2802b032e066c4df89bd03761bea496cd871a0a24b460d4a519b1230f468f8dcf06e25f4a03cc5790b7a486c46e88df11ce45ac8ca9209111a29449478c3b137e26f45fc8a6702fa0dc447783d103a24a840dd802b059e04bc03c910a985f17a409d909f0baa30bc18f87810eb63a4485a950325160d5c36d839b1d1a4a1c4e086ca985f17a410387bd031a30bc6c484631a3d30be528928f174f118c5fc4a51a436237c90485791a0a306c0be8199189e4d046fe81ad01e602fc76587f287ef0fdc30446398d9e0ac417046098fba353a1fbc7d3027629449c6818d034607248be924703fa5174060811702321fcc1d38367261659541b58329004e0ba413086390af2582446e916b01820e9c2f487dd280a0e5490985ad1a3605f430481d1017e0fda31cc5790b7a347464d817d06e618e2528c13b14a217a41d3975b063e0d941c7950f2c320ae413082eb040a4e24b4e80c1238d294652787dd1a35293e3ee8e451871234e6e78c3d125a347a444c111273a1ed606d92908e87125c17246f1840a0f52260c0c503a104ee3788d6f098236cc09d8db10f9e36ba378c7dd1b5d18e603f92a089831f146d741c1a14e0a9a09dc13b1e56351209dc1c1027636b20e0cc8d185e0e845d39661161e18e20dfc19907421ddcb79873f0e860dc44428887111246748b490d50f6a465490485490ed606fc0e096ad243e3d84940869f00aa00b4469413b827630bcbbc8ba6827716ec1df81a31e5635148b8945d25da1fcc6d480f309ba5c2c46d88dd0982465437886f32d42487c527813b174d293e5278a5119ae1a84b0c873f1a213cae1cf8a51149e18346d687db1b5d32366468ba68c730dd4a2c8d108c1b1ddc2dd8579189658248db88db11ba239c3b4876b236a465444687b3243e0f2c31c869f0c19323664697b50fe532363bb8f2b1a8a0e7c9858c8d1e5f0c2c1ba807f079a4674444855b0a924aa2795c3bf1e561bbc797830b06123234ab68cd69e573cac797d30b23663234688837517e301fc5f84f2b9e561fcc185930b19193cae79597b51b593cae5d387772436236c8da87b3073e45c46a24f29a69e0fc243bc21b043a21da793c0492e2123b60be88ec9e4b137ca254f2382ba00fc0ad4f219cda4fbc0ae4f1b87723c6a78ec11309f60efc78dc70927ed3c5e2bc92a09e1f09d47874f1380ae19749ed4f0fa2364b7a786c5610ce139b61f08e6c9e0b0b0481948139d260bf2407c81110c517fe4078813107e220c11485fd8bfa17fc37b4ef99f3e3eac15f8fae9deb0f7c1f084c701813b8681f8f37059e41aa755c32522413a961ef83e1018213ec88e4e498162392274fc0b105751d4e3c283270ea61ce274dcff320560afc81f4e6d87be39b40604e99a23644922a1c90b003a00342e994070a8615fc9a64e938e120304a744e918022008c0c5954e9d1f007ca6c4e8d99860d64119825d0316067c1b44e73a09e3d1416090369caf40fc7c18335207937ce72e8e57058237ca738c51d2ef539be196836c9cdb13ec2644e5381625372728ccd12191393e88494a29c9300fc07745438ba6150a722c17d2f19390e1d196ea9c83095414c8e41029a00fc8aa4e4185320bec0a6899e9c7f05a4ad44e3d803a003c0734e378332518271ad317104538c60208188926f24dc41146bd8c5a53a435e4e2d8caa4d7a714c2930e613856021823e9c272cbc9858b469c2304d40948efe82df005c0b7934893c706642bc89e294bb) (ReplayFast.packedGroup 6 0x38d40618c6481f3170c0bf9721236603e203dcabd23662b6203bc5c316322a3c545817f0aea1fc46948745044e0dc48bb88c7118645fc2c98875105a01dc495807f00f60d2c0e888410f3a03144a847f18aea05fc2e191b3063e311c0db970303aa0e6c41390c124123f6a0dcc5c30371103e06e80e50842334a0dcc91f081e2912061c37500fe49aa03bc7f5105a07540e881bb0372030c3f8819b00ee06b2296d15f073e1df4bb944f9988e4e046e94215918a3e4c27c82150a5a06f48af839f0efa4e5c48f8823104e45ac1ed887b236a230c443838106fe56ec6e1c6a90e5e15d42e187b107961d1e3b587468a5b05fc4628f9309f208542e197b52e42304210ac7770bba170c28d817f0aea14b439e8dc3037a457c1cf93972546208c8b5882d116a0f6c43d91b5110e24c410a838102160f34533877905861dac23b86a09b87170c0bf97212f6a303a27ccf93118a315c27c8d5f2f465ed462444f99f2616144628c570b86146c6ae9589037a5e8c8af8575188e208c41692a309f207fc4988dc3241e1e6c2ed95971b7940161df86bc9fef0f1c7f7cf391fdb06d47f4c3bf2e893f9e6af8a0f1ba93f8e6ae8a0f1ba53f7e6ac8da324c6328a7e9c5c30e8a46049c548c59fbe3e4cbd68c571fa623147f0c3a12dd523164628f929fa7170c624817f0aea3dbc69581b72bc632a47e981d49edf06dc2ba8f6e8ae745d42b94fdf9f263f7c7f088c5af5a15d407c8db28a5b231429640f98766578cb0c91af17be2fbc0ca8375060a03e27f0c3a12e053f7e7c997ad18ae170c623817f0aea06dc0ea882f104e34a490495e31fb74a041ba8ca69fb30ecc8e04fd3904e0dd4b394f97a0d60f2483c4f958766430419594f1033e5d6c87b82552bc6173428281cd0f6a4dbc9f782a105322d4c11792eb08d612a27c9cc571efd3e2e1ba8be09eff0f1c3f14f7b83920ee46284f7382e2581a28fc51f07993dc636f94889edf5f8c8ed92889ecf0d9c18b88b49ec7193c22a4f6186e2496a7aec3c711d63eba7acc3c320d93d261e297e727c20304728448d891a126c2d94f4785ba3c9c1704f3385ba57141704c578f8a315a795c575123e29140de867b181a304446e96089d2308740088023042e062c1ad4e8d8e2203048e54e35861632944178c649b5b0a0c7f54d418bca1c2c17b91cb238e07ec3b985ab0d1e5bea47dc18311f5315e3e38c571a8236b471a921b27022374be88c0e9c6b30fcbd18d549b5b35043de817f0aea170caf987111b5a486c9c088dd188a2af48b5882f03a22ff4062961917dd36b661f8dc1162206dc0cc916126a535061e38a5d841a0f1452e4c879a82355262bc7c718ae36b245dc75f0ea2472c3dd88bb0605315e1e187bd18ae45c46438e8d243638d446e97d11ab53a362ba81a32caa170c6e88d5514f21dec8af92a3105a0f8c498836b0f361afc08884e904be24442cf85af01c212ba71ac5c32436237433d8a6107c646548b5817f0786068c9378f3903a21e6c0da80bf0d7e4a4c0fd814b095537f66378d3f06ea4d92643cdb5141e351a62bc17f0aea0f0c3de81a30b8642c4643921b11ba45ac33d915f14c2356c62b847d03a1321e0bf85750f7a59542e185251ba2355453c882f14024a8c690873b190e161c1b3877306461a3cb7096149b5b1f1c1e3820702fe14946d68df5831a3dda6d9cc45105e2ff26d6cdad02fe170c61f921b11ba45ac8af81d5181e36c60da8daf876e57cc18f92cf05d637d26d6d3810f8e5e8c0cc81b702fe0f1c2e182071b5e35541db81d5259e209c12a92091b5a327a6d7c525031a5bac0cc81b702fe170c0ea8827241249841e48f729b5b0dd49304c57a4de07442408c569b53044c9234d8986e259226b7d61917d534760d184e9022240e4baf8910996358646734c8daebe449a5fcd41905b929c686697d90c5929be71a93ac949f48545864815906a205409c40798fbe01e24c7c1b7037a302a03cc7dd00f22eea469c373273d0e96aa9851480f31f4c03c83a511a604ec646917d03fa1fcc92380f309c6031c84c88e7102e04e403f87dd034653c464c43938b5a16bc1c948d3874a32344698a7114de30ec9b88e451a39234e64687c9243623748b5898f11a61ddc03c813b0c120e942e38a4f19622fe415681b70db5263e03c813b191a486c46e8609074a0f1cb0c8ce12a1d18268ca916b2f210e961d28609131e32326a2d5872182574c157832127dd34460de962099c716b42d790b899af41ac1668ff280f31f7c03c4ccd86b249c4170407988ea01e4646c7dd1b8926361d883d493130a94abd407980f20ffc5dd87c5131226343ee8b91177e323464dc39f0c1932363e78bbc8a3f147c1bf4c2f818a0c24911491d8b3a16b425445eb837a16f41ce891d079a2f6c0eb8133024a17aa5edc82322d6435446e97ee95a70bc40ac43ff80f216f42f48bdb100e486c46e916b07fe2b4c1e08c2f2e8a0f042d887bb0e1a1c2c2df80c1034659540de81d502ee346c8e38a5d06d64c240f5825f2c2a244411e835c985f01e45ed83ff2436236c86a8d85014230e2569c3ff00f22f6c90d8c2f1872068c1df8d850d7a37321ffc7c500f22f6c1ff813a8d7b1df41cf970887ff486c46e916b11b621ec0de85bd0bd232341df8ad303464c2cba280c12caa167c2d785b1038a071c64d87cf14a2)))) (q (q (ReplayFast.packedGroup 6 0x45ac0d183c306ce0c841918f592caa29041e381111fd216fc130825f02c606d40e380c1004e1c2c74681d5238e08f40bb835c935b01dc6e246f381f601dc37984750f8a26b439e49bba2ba292429d49ad822258d473685810a3a179c1df81a32caa34741c449a98d26583a4d0c085266906862e88111039a0ee473692ed2142068447d8027241a222247dc21904360bea379c0770de623ec3c984750f7a1cf450c8b3726620ff40bb89730b7a486c46e916b23be35724b9c3c715063fa4983891f8346231a47dc5d508ea179c3de81c90f0a1cf428e87592662445485a48c5918a05f467f91bf1a5523168b591df1bbe357a45fc73b2d6122d628096d68de71bcc7bf48019ab237544008d248de704441e290a12d7a03041e386f308ea01dc1ff8dc48de7160451285d11fd2068c0b196550b625aa437991cd261206248f647eba1fa1b9239ec3ff1b911bce1fe91cd1c0515ce2e1857283730f8c0dc417987425db43f58125038205e2350c77712ad176e06093f08a5b0b0c90f44f98bb649da0dcc45d094d03e607c835680ef01dc3e781b91fc206e4350807709f2315c9c088b4837301dc27c86a10a5a1f6c2ba817f0b863cac0dc873b213a4b5c46e916b22be30145e8808506ea4a82296c57502fe315c03b84f90d4223142e182670d2a1f6c795873b25ae1dcc2b194e5062e14b484e88db11ba237c455916b0cf6465444f915f24ce26b44d48c11180a0f8c39e921f117e07540e886bf180e164405f84ab233e13c45598c090102545434f86f28a5b31042968c0c918b304c624915f0aea45ac46e9609116b1f6c46246a180ee1f3c03b84f918ae22d448f89731fc2427446f920902fe03d439d92d70d423e2c6158be1010a06aa350c5c3213a237433d8a6107b203d40bf919522d6236c8da857111f61ddc90f873d03a21afc24080bf13760e6c8f08ded236e1ecc1ba82cf0ed61a7c4d086a0937703d439d92d70b86427446e867b14c20f8c0bf88df24120f1c2f4820713860dd45eb919f1375270e0bf852527363dd40ca91af031926ee5e78aaf17aa46bc0ca8c5492e7315c03b84f9116a247c3ed81b907425c0cb778375194106e61e382070a4a31045ee817f03720dd47ba873b286e4b5c613943d12a3021475b491f8fb6247c9c08c4917c623ec1ba8c012736462c0ca839b235d247e2e18ca318860dd40db817f0aea26ea45ac0770a4a1a54b5983b326ba3a5c860487f9d260f849c780c08fe3032c580475385a23c22379cc590de625cc99a46bd8b5607ea27cc0770fb601dc3e784f8887b1a4c2c3843c8d5302fc8cf44f989f2427446e916b1fed13e662b8077185e13e43548d5714fe29ec3f846a98b8605fc0dc873b25ae068c1e38fe9077e4c2c0da8367062e37f4296c39f116913e67f383c70aea13e4b0488dd22d63fba27ccd59037a247c39d92d726163f7a10ac3c71fd1060e3a9875b0baa42d436586850ee501de03b87d10305077e67d8c7106e20c2c5f841838d7a048462b85c3078e083410a852d09f231940ef8ab90bd61df41cf9773030514b6292818d078e14b461783bf1fd206d4547839f02fe3de2296c3c71ba63f8c6948f7b06e206549cd42158d7a01dc3c98c570b86149410a84f912a22ae429686a8842b04841e3820d042a21fc7f141838b86303c0c18bfc83bf0f1c61f8d552b8e34840db81df2f551af662b807713f21e4c4e18c651612170c1e383bf03463fa498581b515162a3c1cf86bd213a34840bf857506ea493c2ad966a98cb14940c683c7185e081c0bf8f76985f0f1c84f49c398ae01dc4fc8793138621fc584cab92dca1aa255ccd552702303a43fc3c7077e068c7f48367036a0c5c547877d073e0dfc43f882b22bd2a3e8b68d54951731c4b728c9e93f32c646e98fe3270245c4623451f837a1df41cf851e938f477c60949c38a4a25461d983da842b0484a9091ff03922c241dc811d0ac6030410a8f5c8307060c8ef48c7877e0d9c1b5832104be5eca397c3bf03461cbc7f4474786ea3eb2397c9af25491aa62ba817f18ae170c4629721181a271c4e181bd22be4e5c1cf877d123e208c413916b10f646d4461888706fe0e043d883cb0e5e1aa43a348c598865e8c6ac4875846e0d723fac2a506011fc60de915f272e0e7c3be891f1046209c8b5887b236a230c44383811b860dfa352c3a12f3508563c290e30eb6489c10a43db8eb64a2a10ac3950ee60ae45a94077842a0f6c58b807718ae356c6eb839f2f46457c622916b110e4c2c1e6830b19490f6e62b80772b1208542e1851b0fe206f43fa85dd073e21d461788c5061627e41e692232a86221444380c70e7a21ec8da88cd232a56ec08583db0d4a299c3b586a0918b315c10a80770fe21fd41cf85c310ea06f461788c52f460e7c7e98bfd17de2f7c0bf857522be574c411882700ea46d4904976b035923160d183bf02fe3d9a43ac39f02fe5e8c45a8ab915791fd658c817f2f46311c98580c3194d1fc62e18d5d15ca05fcb908c0f261631c4061c30b01851e760d681312f0107d60d181f48867227c21943f5895612b41fa930c81f349e41aa407b8616319203bc21518ae01dc6eb807b1a4e3dbc62281a329e2349c1b88575162e329471a8bf080f705fc2e191b32e42311203bc0770eee170c0bf85752e42255c03d80f91b66068ca78857502fe) (q (ReplayFast.packedGroup 6 0xd0c629421580ee077c03d8463042914462088a8488c730e468d83d783325ec210ac07700f6077c68c83c7040e063423141df80f601dc0ef83d7042a144461d854d1aa1144628897790f8a354c2a6c39d250d14464de89bf1816326c3e28c3c87af085461b8dc71a9a0e745318a65279a20e449f82a707131f146e442158f8a08541c48c3b251e373a1c4c3ff07125de490d88dd0c1232c21c4c3ff243623743048d6e842b30dc6e38a6514c637240db82a707425c120efc07700f6077c4d68c392436236c86a80a11a9d077e1e387e300ee01ec6e283ff08ea0c7c1e395f3076e48c410392cf2eb60694336878b0e161c4417582f701820e648e3912723ee077c2888f2283bf161c74887730d1e472a03dc2150fa201dc2a6821507120f5c03d87db0f8e280c0ef83bf0a3e375c6ad839f0b2d1cbe28e8b608b2f41dcbc38d2683bf1f1c5018b1b15ce1df41cf930b0a3e2b2c56d837502fa25ca03dc21507ae01dc2a683890b2e1f6c3e38a0307124c2c28f83bf0e5e077c1cf964b110e41dc1e6978700f51cbe2e48d5d037a34a43a48ca68b2f08543ed82150f8e15340d183bf16322b941cf970110f6293a28fc1a3077e59543b0891f030e451a1ebc2150fb601dc2a687f3042a0e241eb81a326160efc1b383171a9e147c64c43d780ee08543e38dcc87130f5c0d183b52caa280c2e5851d039216142f3945d07124c9c9689212871314742c2838887af1f6c3f983d70bf245f21ebd1b3031a346c0be83712f0e3e221bfc3b517ae0e2210ac54d00ee08541eb8597078e1cf41bf85bd0fe60ffc84c8a150b7a0ffc063909911ba45ac9d48a1b143a239c44684e3078e1d6c0d18781198e1cbc65e437f86fe0f1c106898b0b02174c3ac9407077e4f824c5cd4d1a3206341cf817d077e3de21bfc79312d62c041bf459787ae08542a68077151e262c2c083c7041a068c1df93e10b2e2942547c98b0f560f1c3b085810a3a179c0d183bf27660dacb7d92d70fc529762c087612ef9262e1e387f306fe0ffc7f697dc8a3f0c2c28f445d80fe0dd40d8443183920ee460442158a9a01dc1eb8431042a117239ecb372662013c1ee8b01156511763f987bd0e7a37246a981bd2fb910c62a683d718aa29744c58951078e08347bf8431159a11744038d2a88bb2b340de8bf1151e174471085810bce1dec2de85d92436231446d88dd0e7623348b58a7b08b92b362de8cff128715e490d978702fa0dc4473894325422234bb344318346179ca968bf10b7a10c4a949785030e231a4a8c3c7041a2ba44038add15721d8456687e325ae0dd457e809f12a1262e1eb8c5514ba37542e4854d162a16041e3820d13161d1e1e38ab919460c2c3a34c5587ae153403b87f314ba1cf46e48dcf1aa6031c2718ce52a3529761e3854d14b930268718cd287af15341eb4c078a3a28942e890cd1bdd2fc606385c70b024264bf888dd02ee45ac4529195279616442c9909b07c6150439d87610f3205f469549a989fe26a23f4c4d5290a4f5222ec51d0b2211743f485b297af48fcb4090cc8a9b5ed42a64933873e16f43be977323bd153603b854d22e224ca5eacfe914f7167c0da9198926724cc53d821597aa2cdc998804f260e08525eac58113e22c0699887590ba6160428e85e703461dcc33395290c9211143c18a0b255929ee4998b0114f52c261b8837518c52c0649985810a3a1eac1e387610ee61f8c96b871b0e4e068c2f38111077e0c0c9fb96fa95731d8453fc581298d29ceb2889729433032c70395ee942b239c44688dd22d628541e5837106ea4c2c6304a15878e0e7c67b89c39fd205f493249339266486c473888d11ba46548b588df07fe16f48b881a313860f2c1ba9005261631b24e1c1a3078e0e6c1cf836b04aa3fa46368d4f036a0dd40eb87cf1aa2487c50a847f090234f40428ddc92e746741e5855b0a9249b2499d17106ff35340de839f0efa068c1df930b06ce325c18b837506fe21f453f48758ec24ab446c87728de71474b1c90fe8a9b5ed43798077138615344b98875166e4cc402787590b0214742f381a30f9e1dcc33384450c924c7c34d487594e61cf42de87931432486c46e916b22e2354c49991df1a221d6c0bb8ce7034621d446349738f2628646e48b372662013c4b94ab3a60e3fa22a6c9c300ee15348b8893314f70f1c53d48c5a43623748ca88c494f7068c2c08111077e3fa4850859f14a3501c87083669317068c1e38d251ab24914400837122d61cec44383cb073631442cf81c5280d24ce6e4898b1aa5153637989c3148229ec03b91710a9a1d842c083c70ee64b5c3448933255910c63b085810a3a179c6dc8d49243615e446e88df22d6227c0d191df0ada1dcc96b8177081619cc34a8d990a82324c1f180850861153639e8dcf1b92354c2ec81bd14a258cc90d857919ce236c46e88df034621ec8b59195113e4eb48ef92f50f3602fc0bb873b0d7e11fc240847925ae54644668d9d06ce0d6c2a6839b045a10b42179447051e3272547cd17100e352253dcf7f13871ef43e283c7138629ec1e181710f76068cb2a85e72a5a16040888fe9239a42842cf940694ff221c1e54a7b8b0204441e285bf0182068cb2a81631eb20d9c38683231a81292626480c093f30c14304965893871bcc03b91711386371468d88071a9d270e4d6921b11ba) (ReplayFast.packedGroup 6 0xe6c1cc81d107a20db417480bf025e055455e4179813e30fc0db87bd1ba605e46904183832e060c04f87bd0b2d065e04f83c7040e15320c1c09f1a3230dc0db87bd1b9205e61d08754818706dcab1966a813f534c3ad809f0f7a05e428e85810ba62cdc998877313e223640bb81870306065c0cd81bb251e030a0ddc5bd17b6477a061c0c318e9066e2de819b12662f441ba8579254224a40428195088a30120cdc5bd2f2e304a0cbc75b063e065c6614183966e061c0bb85810eb61dcc2e988d913e24cc43c0931f0d0a060cbc6875b0b0227c459b81770a3a16f4a69819b126626ac90d862d11ba11ac8b58a7b2629060e3ad831f251a060a0cdc5bd2436274c46e818322d6271a0bcc09f0f7a30e4947928707360e741ed8d5281870dd49ee409f8f260f1c4b587bd1b8a081c04f80c302f1065e3ad831f216a540c1ab86cd269a085c341942081872cdc0bb80c307421a94afb96451f760dd454540c38186328a0bcc3c7040e2f74061c3751f75027e3ad85810ee6174c46c868526622cdc0c3931f14ee1e0c505400980f601dc0ef891f013e030c0bc87c50012065c50a87c50bd65de456681bb054e066c63341bb878e0a9c50683b305bd065e03b807b03be247c004809f018605e40cb8bff0b7a15e41b8817d25425fc403a8081186626a4615419780f601dc0ef891f013e002406181790f8a065c0dd82a78b7a250a0ddcbcf03370dd4185925b2435065e1e38a7f0e7624e45804009813e030c3e283d7013e030c0bc87c51562252c4a48abf0b7a0f1c2bc921b100e4104bd8837102fa2374473873b0e7e066c0cb92a122d621c44468a7f11de07441e88aaf037600ac13f8009068e1fbc18e41798186027c39e40c3813e05e406187c5054e0d6c6918dd507425be41b8817d0713162c4b9435b86b617240db898b1a4a1d24651435b878e29fc39d89d915062b2c400839b05bd0a9e58a895912b62b5c1538b12818705e404f8abb0f8a31046218777138a2fec1e3837102fa25cc1cd839f181a0b7c0618bdc85bf29fc34a825515c21d3c3ae8e932ad505e604f87f3186e371c68c97770711027e1e3820902f21d1c16f85810ec21dcc96b87c50d2a1c9c04f835b11524a3c0cc8ca91b4e0dd453648a9a51e2c6a1adc7610b0206dc2de97792436236c46e90d522d64ae40eb8177017e5e142a090f121560d6c079831f19ba254216fc1b705bd1d1e0bc83c704121f143a3876115724b5c04f8a511152269c5f08f8b00fe3ada4d3c5810ec21dcc38d87271dea19f496b88c50b021d842de921b11ba45ac53d89a723ea26cc4da8c9b1809269e3b08987131f0c7ca9b83b3043229c2454c09f155e287455b47478fe60ffc61d8c3d09c622a436082df17d658644c74179878e08244d383c70f8a05e46e38b131baa1d8455c83a125ae32846d0819906ea0c2c80b41798f8a27440bc83c7157217243a397212cc25db40bb8375018e5e1464741798b92299453181791b9127461e387f3162a2ae4b308375158d269e1e38c370ec21f1496b8a7f013e293a1ebc3d7134d0b7e16f87f2934f2b74bbc8ada85bf5f741ff41df80f6077c48f8a8505bd269606085e32a5923162c0875d2dc5156674991aa85bf1f141e3820705be1564462928f118a06642bc85bd036e5bb462797b111ba237c0798c6722d648241ba81d7036202fc76548c5918a262e1d093cd1066482458496611a4605f4b7c8d89035629042bd807513523682462c1b71a4a3754651817d06e2172447792af104601d404290d51b4649f48554559878e29fc39d8559251e16f47ec88c48ab306dc2ac89d90742348c3aac1992ea115667ec880085bf1f141e3820715fa286c2de898b05be2ffc7c58579243605f4bd892a111b623742ac8075115645ac3aa81d503a22a3c61a42df8b020b7c1ba8371179d0b7e90d88dd232a299c35f87770b7a1e6439d88e7111a45ac46d88ab0af20f4416f817d2f6223bc95081d10ab2164403a80bf02be594c27d850d184a02145ec42dfa3c20e6c2de921b11ba45ac53d89a7134a2f3c5f9830517ca0ab458c817723da15042ce910707320b7c19480df27e2274258cd21b11ba45ac46d88ab0af216f495081d503a224a403a8591017e15643aa965317ed262e2de8c0118922f8c2bc817d06e2582495088dd00ea02148b58c2d03a214344c54a1b97f605f41b88bdd078e081c50d876d1eea5d747ce4a1b97f60dc41e382071435234626988d09437160496b8e1f1436293a57ec7c5078e081c0908a7f0e762bf458089392dca3f64608493992725a82580c5bd180241046244afd878e081c5fd8c4102fa28047ec8c0c959734945878dd4951f1644b3c4a8580f6077c48f87c50b020f1ca6987610ee629fc96b82070d121c9c50d815d02be03cc05f8a8f02ee2a14855942b10612a161e3820725ae2a145274a8f8ec21604bc291f10a812a169c181d094a32f8c50e8c2c949f309c5ee8a1d810a0dd475b4a1b8a3a480491d44898d82032cb1993c50b22122250ad28f03325ec469549bf87825774bad8e8c937b201c5fe49ad8e9e1d7410a498b817e057a48fc07b078e081c3f183c12381118e8fb82159d1a57ca0efc07b00ee077c10a84630e7b0f1c10387c50a9a165e94783d71a3d15360c68ba688c734645318a651b8e30dc1c482a78b9206dcb3089d9054e))) (q (ReplayFast.packedGroup 6 0x2622425c7dd187d18763ee8ce889f313e41d797930fba2c4227cc3af0fba068c1b3817d09f20dcc9858c9e8a8b1744a0444f99f0e05b47c3903f031238c40238ee5025e3cda1dac7dd1ba5044e0048105076a30740898009125635c46838d8d1b1e1ddc4ab8d8302fa17240d1956f1af6187457891711a6a06f450092bf0e76208c53f84f918fe15442a2837324a518760048d8d0b920484063820d03a245f44118d35037a388427c4113801224ac6b88d07113a2bc40048d651b1a363c3bb89571b06160428e884b1a6a491c089861c909700246c68d8f0eee255c6c1817d0b9206f4500873b14fe31fc1b993648c3b068c2f380091aca35ecb7d84d322e234d442586ef077e1872495c0091b1e1f8c0048d071b1a1ddc4ab8d83144a160451a8a33125614ec1f9869309fe273c3a7845108d64522495c0091a0e36343bb89571b06227457885070ba21b6407184ad0b5e3fa244ec0091aca341c0be81210102083444e43b580120ed43ed8c1e876b00241da89149247002448ac7db1a110ed61da891512462362494c0091b09248e3bb895700121f6c6c243b5876a245600487db1b21227675c931b1eed0ed646c889d00121f6cbda8af2832f002448a8953144a068c50185cb0a3a05f42c2819715da248c56f8a010e76501c0e283bf17cd065e00481a30a3a05f42f084b32df60ed40cb8ade913b068c867877702fa1f6c1bf8121081617240048d7313be031c44e81d1105220b445389310f321ceca8483e32bd235f42088d671c8e15ec8e449238b0a17840e48bd6876b068c1da836a832f280439d819686ff068c501851d0b0a17840048a3706fe26ec968853b1a6e1d3c0e48c0686ff002451b81210b92280c2e5817d0b0a359c040837f1a6e06f450092af0e760cdc8a3940926363b8a48fc575105d236600487db1b250dfe51281a30b9614742c285e103920dfa460c32b1181234679b903f05963fca454c19d038a31423f7c22d0fdd1b761d982ad279e42ec19586dd1e664a9243fcedd02463d7a439c6d92d251bd633182512cce1bd2438c2bd057e0b047cf93611e111fc606287f0903f03b42e8942490374d341724801a3de43c22b9c17f0ae51fbe6f295b88f1b09644094749abc65864b4a4349869220d23a3c2b507291cfe26a893a8e7b012c67746f39dea4fe2061c0db01851b3608e8f1a8d4b0bb49e4407b87be01ea313c02f197517b63c692268bd705044cf44e9877e13a22cbc7170bd915662e18a608a9b00c452f44718c6e2962222c079172110c602597ca87f7183c9df43f9ac824af21f7c03907dd0f6e1d197aa87af086cba743998b92276a1c8d3a71e0e04a4675436d9d265a142ac435ba19a53a4b05434b896a3b620ddc5cb1212072c0cf81ba869322c404f4347a5d625020efc421086107060c389448377172c2be851d0bc20feca0481ba830709540e0936e82af261c10a40c38a0e439a04fc45f11a101ee30a862710fd01de1ef83e11245002600487db00f6002403b81df01861cec3b08759013e06dc1d089d9068d027e3e380c30eb21d8439d81df036e0f1c6eb8a8d1a52172458788ef02fa0dc41ce882722d64abc6ae8873110e027c1a58ca704fe0f42061c1df0f8e1f448a39509009e05dc50181b70b9616140ab83a103062a1c0618179068f1d5469341798ee623640bc40c387424f3441c893f10664824418887d22d606640db8d5b0d4a030c93781d1249a0e041ba87b30a92575ca3941838742060a0abd1472a12013c0bb8a03036e172c28e85850bc2375c54685c903aa24844118827073a43549048d5d02ae2424a048d29260e05a41b881bb25020fe42bd8da483834834a0a82988377261c1d991a70381060e2e48920813f0ecc3a787611406172c2c285e104aa43dc0c194f3068e027c0dd97e10535027e342809f263d0d1e12a85cb0b0a48340288298830753c40cf82550ec2172c2c28189241a5a3a0abc9870a3a1dcc46c834702ae1a6c866862d088a06940c188fe82af199c334819502ae4b3a1a3d31f0d0a0c7c4c3809f063b069412d836885bf0eccbad8178854f435405041df83be1f4462241df8b921f1c62381df0e761d848b18bfd125e24ac498837102fa207c439888d14e606ac1a4834b07a20e6c18b827f21822f7a0efc7c7188e1e4c4e689cb0b9616142f091472a1205dc02781df17fa2424a04930706e205a4a728a7317be441c1cd839f06da303c1308987180e30c437989f917de0ab41cc90cd07f230a404281ab103657f48b5967c83bf451ca84804f02ee17244e689cb0b9616143e38773188e23643bb8179181e06f4b80964b073e4afc43d91b5110e206c0858a73105a0e041e6855b0a920dd449881ad17be1e6c03a8255058654c45f741c1a19a0e4431641bb84aa0a841d994f126de54cc083931d0406110c376419b84c20d920cbc5cb228e2424a04816906d1060e893847082f3261c1d995371c0a0984893898e813f449c603407780121f4403b807b001230e43e3809f1b9606dc5358a691b9a07048dc409f87423732004c0090f9e002403d8077013e060c0bc83c7040e065c59b967726620f74027890b11fe1d642e98581281252920cbcb372cee4cc41ee804f121623fc98387590ba61604a0485bd0f7a05dc6238bfd126615e490d8371181e4a8446e88e714e61e1403a916b111a) (q (ReplayFast.packedGroup 6 0x19dc46b972692b704a41884959814a049c4a240d5806e03541f649538292026a4a8c665052e4ada4a4cafb16052516212847d0c6a51da499c63109025d2a495c64f23e11b8e37197591ec5248e0648baa922b2a640408b3e819b029409180cc921319a495b4513883e144a3f8c5752fc51d4e04a93c30d2e4fb20dfc1bf22c64954b7946dba21243d2348c635293903ae15e80ea8cdb00fca5b444b830215d42254613acbe2de41d18b988b2b4c7417f456f8b8a487a2a9c3a3074234e2281c1c32bb1032e06280cb160913e630986210dc90f4e35c87908373146c2ac81b90b290dfe15e90b50f52400c7f2434783124c1cad542d1af8e3f32162c1130fa21f4c27c41a19f5e3c241658f9e832f3f343a98f9e8227044c0cb81a1001206ee4998d0683430684089819702fa0b140c6807903760af448f8f771baa29f454081fd1f0e3e0c6208373231215bc650873b1aae55141a089870d221dcc9af8b531e060ae41608f80858b0d1c0d087dd0226065c15e82c507a61ba48fc8fcd1e120dfc16843d38fba0af451296cd1f3e3ebc15f82cd1f565b247e642c5868e16040d087dd02260af41e986e923f20b14361944287a706ec0d083d3068e59dc3c387dd022627bc51282c51c7e1ed21a3c1a10fba05f408982bd1f060d1c3748f91059a0b3c1618f7d1e063b4c7c0437f8d8236d21a3c17d03423ddc7c383731f0606ec0fe85810226065c15e8a252d622514123873b0eda3df44a982cb0546053478142d1819636da0ddc1a10226065c0dd80790fba247c6e841bb834205f4089819703760af4485930f0fba0b143ae8a250dd21fc477094431e8a013419b818902da3cd2162c2bd2d9a510cb6493ba83770af47c181bb01da1fc478141bb857a44449758f7d12b20b2c2518f028343002408981971b1e36343bb817d034228646b841a18226065c0048d8d1b1e1ddc4ab8d830b020af42e881a1183a081c0db892b0e7629fca04850327610686089819702fa00246c687e31b1e1ddc4ab8d83058a06ec2c081a1001236346c7877712ae360c2e8811302fa06ec2c0940702d613a20d0c0090e7628040d08d34858b0b141bf8f7c858b160415e800925d644442a08d711c5a4f420ddc2bd00122bc410680c51eee252478441978fbe248c3ef8009032e1f6c4c48d90832f1f7c15e834702fa00243ed81970dd2154c8fc9442832f1f6c0cb82c5057a0d1c2e585e10012289428282d10db606ec3368d90837759dc4858a2514060af41a385cb0a3a1784a84890902d61faca21913f1fca06ec801466d82fa1cec3368e0b25691b6e501817d00123df41108f8706661b6c6108c83232e3e5469c46db82fa3df43bb837f92a23e0a168c0091b250b1615e834702fa1b6c10186ed12d6242c98782bd1f3e3c2416882c51f9a1ac47dc9210832f5ed40be87db00121b6c4ad8d9100120dfc0cb89bb15bd19b628e873b0a7224ac48a84aa8aa70af433685529313002448f8d8492d753cc24a895892b71f6c0e482bd068e172c28e85e10db628943f5895912164c3ca2149599efa3e441668f8292a732845ee8ca3036e24aa4a8c5c9059a0b2c703879a9293242c987492ba47223ba48ac1b50fd51ebe7ff833320b91b6e15e80090fb61b6a1ccd23907311b6e07683b50dd23d04336cd910d8235ca2a9c6e91f210ed600480c501962baa089c1130306002430e8104830700249ca4113822606dc2ef87af076a060c3ef855319f249343be92d9262e153c4188823124a1f4c69185c9275a24d495a879b119611e439d892a8aa7060c08987af076a1f7c5038a09036e07741d482ad071e1f4c3ee83290656543c69182050b921ddc36d8831215603ccab882fb0cda097ca9593df05b619447b8945a83070ed43d78113033206dc3ef8949030601e42a992890ade0e6c411882721aa4824855926101e60dcc3e98d572c0a32820c1c94902261ebc1da87df02fa1f4c0c18d570746465c4a8831706e64e1465041838fa629f42c0852512d607741d3950f040a0ab448a838f280a041c0a19409030656fc9d7494ba2c242aa4a4c1130f5e0ed43ef817d036e247c58788ef126a01e41cd882d12624ad439d858128221f746aa4915855a595c1c794052b0e097c19494092b7e54ac9d743b58f5e1f7c1da48d9a8122524a0347af8226077400488d9122a081c683817d1bea044c46c89150012341c3d78d8d03ba081c2e9858126621d64a049407033e539488393b08f5f06640db80090f261ddc48f8b0f11de360cae38823105a43548da893121564ad4079873b14fe31fc1b992530a92598c3d74915801224544a589530fa206640db80091b0e154c944856f0736208c4138d3921aa482415690ab24c203cc1b995871905254e0be8199036e00243bb891f161e23bc49a839b104634cc86a91b5055a42ac07995872ae231f437783730f5e1524929494b80121f6c3e8894b1b2125460cc81b71242475c2c590a89297172c2c281b7161e23bc1cd882d12624ad439d8909281225260cf83668dbb0ab41d996572b0e098436e48d9801223646c74943966e34124a0c7d30ec915be0db93170add24ee98b97008227044c3e981130fa213e249cc1c51fd113e63e780091b15044e08987df09f224ce3ee8d208e8f43343a3492b9a26212e0bb817f2d6201e227cc1130fbe13e4425489d817e) (ReplayFast.packedGroup 6 0x15e42de8b6f0eca143c95f884b19b50dee3e993ab162e31c42bc960911ba45ac4b0895f034646cc9858ae5118e4afc628837b02ee01e411b90df21d92ffe2e48bfe922b048448a416f8b4a05ba09fc65b027d32f652493fa9563051455840cd805603324c7c28d131d2cb6318949c916b161c45a492b80f22cb2336c1410cd923ee251892a80f718ac03d436d91f60db245dc8fb1175222603d8888935f5d6c4d743f5ad820fd265dd529118d2b0e04492f2826304c45614a0580ee2812658c3bf1a3932a613d8f1282df148c0b74ca7875a56523f4c5b90fd121d62c0887488b709ec22d4ca184ea440a64ec5c92c35326e2f696c2992f04740608cd0992708dc1ae804705b51e3e3c79356990b4eecada944286f730b4ab3817706f52c363bb81bd190a2c32647c17702fe0d743b08078990b458c90f8381062e1cec35f82a5199931c639d876101ea01e2636c1d11096351a5e6c3a1179930ee2de8c3a9847344460a458b8742162a5dacbb52e862eb2530c73b0ec253e46c34a358db2038c2838a60932326440048a34966b2cd40048c2298cf128489f4c6580122e22354c17f0ab207441f186a89613068c1df8b091fd1207634f881c98c713746b64c61924a37a44974c59983a00245974c578b3e48f25e6c3cd0b1722145e690d5236a16342c594fe98ab36540048bca98a700245984c518ae205fc6164c3daa52269452e4c3b836e4fac46e916b19b24ae40bb978507fd30e69b18b30986f1cec3b094f900f130d60de877b0af258ccab38c2d1b7a30ce39d884a985b5c54b044c2baec62e12614c3051691118e10a875108c5309e5c2967b181d30962dd91728d1f0f04bad868e97ab46cc69b49bf8b022f52347c68f2dc226fa608d21b11ba45ac6088d8498431d8494e4c1598220ffa4dfc9bf0ea24c22608c1bd1e7130362c091d11c05163e84c90bd2132138c46e88a50b1d302e28d85c1119530263048df8980b16ec85e93ea980302fc9c181d6886719cc219494b836e252a5ffc77b037a2332476c177166e23b25fdd30b1671245603f891497ef1ddc3be8b8697e7070c5bc4bf180120c325f5cbb5001235fa5f3cd9100122f1a5f2cc2100122cca490c5c91c860e8c03c978b124128ae0db819914552c062e08b0097c746fc69b4bdfaa5252545064bdd98721a845fe4bdb8efa0e02055c0ab28d91c3e387932a97b3018c03390ce97af0dd45824bd18aea05fc0d64a2b8aea33640bf8ece930728ac0048982965b306c0048b2c964700245914a9f95be002454f4a97956a002454b4b27982a00245934bcf8aea05fc76792be974f06dc60142879d6a3ed41438f9a97232f4c6428c688aa736542a98c2096c30bc49f24b19af6a307a58ad3e11ca12c3e3e88d9096130d9c0da961e8eab1d545984b05a6162d223aac3a1037e16343aa49e1833227820dcc827105a230c498914103712c0e18489e08a5b14b41c04b018b8a04ea57fc12d02663a5257ec1311df512262e4848895f70b5486f4abd833215e46274a5994b22af257cc009173d2b5e3078ad695d721e45884ae19dca2b7613e8ec895af18643754acd830a445a565c4d709c635ea563c00915812afeaa791c6957b4214775842920f92aee1608f3c833b0674b8d4a4987be0f845244ab9816248b255bce391cb60b2c6f84ab185b202b498940338066396a527cf031e76149c7a249f193e23b747968131208d10d624e8434939b2734824903f051e3b724dac9b5149e3b72557c293089a010caaa4a8f84123f324efc00b002a039a43fc9df10fd2a3634f86f495173db41618f5a950f05349eb4a85a236590a541c0b105a64e4a540c6350ce929f631d847b0d89293e5279046939f273c7d74a73883e1462538caa900122bca536c0432aed29ae0a68fcc94d30af40734a6780ae27e23b1d1070ec62b3a532c5810b0e43ba531c59d222529862cf926894bf32040048b4884ef362c0048bc083ef08340fb426d8c962432135c26b2fae4052135c26b04da09dc7f9426b9d9209ac7724a5994b241fc2158ee894b310942138eec866b29647f883351ef92966199833f1f090a0e1418ffd1d920a3c7f9428394b20a0c1428eec94b341a41438ee494a3147457f4933814a048c499487f90fe3cb2527c12b1ebd28568788af921dd27c650a89f0943b179cbcf4a1b884207ea50cc32306d1285609a812f1e7926d64da8eeb025a3aa24e7c9cf1e99283647f8368819f029406740d78092014425740d381a6000c06b4a09816e047c034910e94074b24a3d49f98056021a019c0331be127c675081331dd5277e4ef8ea1024a3aa24efc129025e3bf24edc69f069501a6034811e93b304d47e449d39d1639e42938e0893a343a486b49cf82523ae24e6c9cd1dda0a2483449cd851a0a2c77249cb859a42224e3d3e7041d271620f8404931f10a44c749bb883e109cbe49080936b04d40948f6a9367198c76a94a291fb086c8669002912705447e643ed91fa256a067c02b0246033a128c055025603fa000c65d0cee23cc47a91091126094400083ec819f525caf680ce9357010c0328291012d254e0308952935304b4a338311221a519214ac065052a262a4d3cb5709aa2d624cfc44121e11c6638c8376931f00c431a88f9859223e4a4e498b807e053c9b64949929226262718d9690f321e4581496b8cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e49438199100e0e6c6278d2b01e626f24b0c119182622fc624494392864a5c41983b10ba227bc4b08ae7144615e494381990736313c07989bd19fa2364a30874f194e31ca4deca250b021d84bc281c11842351429d8185121a28124b0c943252e06dc4b0878091b3160446c49618b7a250c0db8777230e0e6c1d889ef106628942c081190bd21d84bc281c10a760e0c0c286f127e228146108d451219250e4a18119181d250e08c8c45117f15e46168c332acd20ce4198d5d106633c44198c351bad20ce41988bf252e06dc3c0c78119f5234e882921a917f0464607843510670ec4bc28177106611d461d48338232303c9c1979490370b94170823922ad1ede00b87b68f7f459411c82371d2618b450282b110260b8412f922a8f3b0d7486582dc8b2305fc418883322d648243ce454591be482446e916b11b643540db817f033242acba69780876301e49c087dd0fa60ec43e48119188e2f746224487808601041ae43b18b7a01e42b8909d11ba19ec24383b10a1f0ea4967961923860984175938905d20ae403b91c6890f087410b80f887631f741d84435823226f2207d1c705620b6a1d8c079141e01e484e88dd22d604646134383843a4a320e9cbf905c904de1d88b14823317a440d8119041a45f409b817d0012486c40388df15be4824469930b18d104de0e9813702e20464004921b11ba46548b588db10f6206c56a85e9041a16f40d183c3264645f40fc82f119ea2dbc082840f0f7e342cb9a8382881f04640e989c2826f046400481d31a1a046400481d310362b542f4820d22fa002467a81bd243623748b585bd1286002467a921b11ba46548b585790b7a342c8b18c2d0a1e26fc60a41198fa61f7490d88df241204dc0be811910362c5c469930b194904de08c81d30fba349a08cc7dd026e046448f80790a8e1cec0e988be823304dc2a281d31426491c1d881a306d60ba498589a306ce08741948c9706565174060811922fa072490d88dd0cf622948b5881b03a616f42f4807912c203d42ac87470e760f8c3c7823b05b60b7405f840f25861afcbac84352f02514c8fa85911b36121c6874a1383460ec44d18367043a517406081c9117e1d74909454583a615142a3891f0e7601e445fd24703460ec41b3858128120dac17494048a8b206c0e98ad8826f206c0e9813714261f7490d88df2412349c0be880711a64c2c63941378fba486c46f9209144204dc0be88070a8e247c46997f10e7601e40e985810762068c98583670a8a31aa09bca210af2074c09b8c2d19f504de985921b11ba46542bc81d302ee05fc03c813718b6143c97a88bf18bd04de0d183b106ce0c5c90d88dd232a45ac46d887b0af216f403f8137148e0e0c67d4a479956143c97a88bf195d288640d81d315b2201c57245938b263272509cae7100e2b6a4d7c73b1849206e8b8881b14264eac2f480090f7a486c40388dd1a7245ac4d749fb89aa27ea509d3ab03a6206c3e289c3801234224dfc73b02ee5ac4681481b83464eac2f48f7b243623748b593ab0b7a17a44e1881b03a64eac90d88dd22d6002467a81bd0b7a250e4a181d490374eac90d88dd22d617a4004881b100e34e44d7cfed11dd206e9d581d31036486c46e916b0af216f42f480091a1633d43bb8c2518a21cec4df8d04928700240bb817f1285206e004881a8a2313dc288481b9a1a201c69d4781a43623748b5880711de356a0e9ca2103a51aa60a3820c87cf43c440d41d38d520f9c3e7875b0f02074c2f480091472068c1df8fe9135e4a92354c6a9243623748b583e703a617a400481a32a5229ec50983bf1fd2268c65d89a50b3e06d40e39165001608dc61e82e5148e34ca53dc1a32a52486c46e916b07ce074c2f48009037a29ec51e83bf1fd2268c65d89a50b3e071c8b2800b046e29741728a471b0d29ee0de921b11ba465446d887b0af216f43bd962f25ea30b405f873b0f3605dc35f8a61aa320d62354c1d30bce00240d18a610d5234da530c0091b211aa690d88dd232a15e400492f5185a304439d81770b023084528854106ba5e14bfa43e78d521f141f346a98d5228860e481d30bd23fa2354c3e70012074c0828a211a761f3c90d88dd232a19ec8b583e70012074c08285bd0bd234e4304921f22c634bc35f873b0d5226fc69946a982fe1aa40e880c5153d288690d88dd22d6074c2de85e918463fa43b08a2087cf4c2c1f3800903a604142f48fe9036a16f48b6921b11ba45ac0ea962102ee2cdc1ff43e7877e074c00483e70b7a17a47f491b1036a34e490d916d11ba361c530916b1443160453d43e78bd200240e9810524362374304919522d616f47f491b10b3e06d45f1916d03aa1cec1f383fe934b0c8c1b34961801201e4670817f09810f9e0bb835d06b2437c1f34881aeb60d741ac82370642325c502413791ce205c46e916b018a32741838881026d074e3ee81d292bf45ac43e9195161922760bb9572870706f49d6877b0f3622741c1437ba3e62d84b9241d38fa60dec638921b11ba45ac2bc83b1034646cc1b3975b13460dac191895f12c2074c51088c7046e324c1ae82e9008e07ec17281b51ee232dc6a341d3834616f40de8c2d196e074c5448dbb017e231c7b8956092c30ec4bad81a302fe323c03c8237134a231a4afd21b11ba45ac4af8d5b198203146048c6c92bf) (ReplayFast.packedGroup 6 0x45caae820104ca266c5998bad0af216e4aa488dd11be19ec904850f16ea18f403c81810896499c940873b2c4e0dcc8a28b4a84cb1e0408b955d040218f403c909d11ba19ec1138b728337045caae8201111e374408b955d04ca2624447895d0f92038cad98639075a26f40cd8a7b2ba60f7c1f080c102a64b320cdc1170402172407195b300f205fc4508777033606f449a92bf186e2724411882d10f624c43cd86bf125a252c530419b80f20eb408b80e30c7256cc1008a1f116a08dc4a58915069e066c8e3494b995a50e447f91a0922b08dc1d6811701c618e4ad98359148e0c8413085db14460b5417d48b5943e31bc2ba80e32b660b9435f86df22f61cec1ab835d064632b448a8487009e098445a82791a7e243404283032d3a3b1c0a58c872fb522860bf85c91886328c515894b00ea021407988a11b45223e4c48265111e10d24c4c1172aba08045e08265022e038cad9955d04021f244ae8797133a28842c0978503820eb44c449bd8b025e144f781c1131326f40c293f092bb0994447c11701c656cc2874265822e557410087c904ca283c5e087c9022e55741008265141e038c31c895d13de1744512888e92bb270c03c426584ca1f241628265124f045caae8201131109963e4811701c65574100826516e22f145e189270c7a01e2493c7772d8a27b2132c1172aba080431e811712ba038c03c909d11ba19ec31c83a9039a4ebc9e78927133a0992493c92704c9257608b80e32aba25744f785d1144a1f245728639111f0eb4447874f11b12b9e1f988b492bb045caae820100f21f245728a0f12ba270e4e18a2095cb045c071863907524ebc1568ce3220e5014254814b09e6595ca5f830095c7089c5bb4ae18ec2380a56dc00f004a05b450645db822a176a4e1c5b71385288603c85b7086a2e1c51093631795270e4e1962b27d525764ae82c5170648bc5b84ad9971248bc5bb49898c7a0ec24a4c98912922c4255fc6852af1045e3e98116952716a42d186670f050996118822f04c926264c48d9f09c236d2544c6992ab529eebad825521820c8cba9488faeb6223a53cc337237d291e1ae835904724b4a511c92d05c2281415782eb2d1127b63a281811e011f362f487cd022526fe3ee8bc692bb0b145e149378c361a1457741178fbe045a281c5df0a065322460c08d2b05045e08b83ad26161bc23cec35d02da0d5a3cbc5bb081f2f2459893631709045e3ee87df022e103c45f8119193d103e5a481178fbe045a1a8d57525e9045e08b88bf02320ebc0d187dd2eb60dac3e489a304be1e7416283511ba61e5c03f8a79118e08dc2078ae08f2f0ebc0d18367062e5d6c08c8b1312ba2b8c3bb88c7186e06f411b8c93191e0a9449b92be86a322fc0d183af022e04643e4879d058a0dac460807f06a21e5c50f4351822e22fc4608119075e1f74bad81a313461e743e482c5134a01fc1b5825f06ce231c11b8c8f081e3b6c7628eaf050a0d440238edf1926206c1588f712eb1103e11b92c3081e121a48acf711259230608c87c90f3a0b141d781a306d65d6c4ae8ae3118e40fc3cb82371b591e763e48119137d1e5e61b8edd090e5382371c58725a10e9603f8ee4822f1f7c3ee8bc71782557410281a3234223041908a23022e2fdc1d6836b2eb616ec55496ab11ba46541d282e9192e324c11b83510f390e962dd81a3134a0dac4d1975b03f616bc4cc88c713da1afc7b8879712c21cec649848705d60ac41d286e3122a3baa4f6c1a3118e08dc17282dd125a4b6c1588abf06b923065e08a23022e557410281a323420eb41b5825f0b76230417496ab11ba4654bb882e11e8e4b0c4e648c1834607ec850859f21c2236403c909d11ba19ec8ca88c113da2dca460c22716c9045e1d6955d040a068c8d089a32eb6502c92388c123660ab4a2e83290f1e045c64b80c10c5a08ec16e82db1ee21934849834116e5288e3e487dd1791270e4e18b64944331041d88b329427060478b4a0f886a0b124e1cb7726c62c824b0c4e317550a1e14389611d660a347d14743892a1d0a4dfd38d0589267e02083468567008400a800d003a0aca4b0c287050209fc75f463d8752543c1568205280a0e3c2c094090e9e1d743b6863d2b0e051c891463d855a5014799863d275e038c0a194ba90670d7441983588567590415948218af2066441093ea928715e40cc96cb27d520061a688010a8120ce1a697ae8f030e9cb20850e86fb3fd41be831a886b1f243ee843512c206dc3c08833086a25841d88c21036e04642de85e90af2486c0cc88dd189e45ac079955d128608124b0c1190fba303a21ac833086a258494b8dbf037a267cbee8b1a933f258421a8833252e06f41d885bd0af2486c403819911ba34ac627916b184203cc4a14961886a1f7408c8c4492871d842c081d503ae05dc64780bf0a82267ca148158886b10d441987dd252e250c4038d28886b20cc3ee843512870ec43b0877b037a16042de8c210af2486cb178c2d11b6237405f8177191e21ec8ca854106b2192c3cd90f100a21afc8a29519048520ce08c88330bd2048445fc2052ab920ce3e487dd1065212e16790469067250c41983b112c206dc45f8d5f15d2038c2bc81992436234c62788df19fe03cc90487610a76380c4258d43035a01d4042815918ea1254ad748bf876227bc45f8b1b1526)) (q (ReplayFast.packedGroup 6 0x4dc5f681fd0ec24e2465f8935113a465a0fec1830ab60d9c004810507620b143e98765026e2fb4676888f03fa390c65f41378ab6060c1d88367058a04dc8d98384826f156c1d88367058a04dc0048105075e068c1b58c3704ca323c53290df05261dca132c3670ab606f42e483b1058a04dc1f181d5104e230c2ac8265111d07f644781830ab60ec46768367001204149c68ce103f904de09b83b186ce00243e48104826f0d9c004813719c20d9c0048105030604dc1d88ced111e26340fec367001204144a0818317da0d9c004810503fa543c1c241fd9c860d9a09bc1830b024cc40fe855b19da16243b0854123ca05dc0c3876503060d9c0048105026e2fb449a9237070904de0c189f313ea0d9c0048137020907f61b38009020a08041b38009020a18740fe93310eca16040c18ced17da16243b0854123ca48dc0bb93868c3b060c1b38009020a081408c861c8b13044c1b3418383060d9a2adc367001222d21c2c7930012041421a8cbe86cf0d9c9bb8105070a2c7c1d08b63073a2d44af9839b0f8e081c1de886d169d0e162c491710b124ddc082836716a20e7c5b181111142058a1b3c367070a1f7c1b3438584022d721b3c3672fca2d721b3c10506ce156c5a884d116be1fd42bc85bb0ef6582446d88dd11ce46d48ca888d0f360f2c35f837513ae0e1434a8b632ede1ca23fac7cf0ec9156e1b38105125a1d941c28b630ab62d644d3857909b22d543bb858912de25b4b0488db236a1ecc25a8cb12d0e2c7a2adc38516c604141b3858916be156c6d48b1e8ab724b43b287770af2582446d91b50f661bbc473888d21aa46dc2ad84d112de25b4a1181e70fea5bcc0da80f3111e2d3ca2b92590996166c43a47f589a216248d496870dde03ccae6969b16aa137c5ab436786ce0e145b143bda3860bac96743858f8a2d7a1b3c8bf077a2c7c2bc85f111b621ec8da83670f661ddc3be8765237a2d421b3c58902221bbc0d183bf22e213a45a881b50efa0d9c18b87f507090ef645f83310bd204140ee8a7516a2081c1de83b313ae0dd47de48bf820a593c5a74589afca2d7445a83c7117e2d4448a97e5041216245b1964d163d24b63e78b5e917f16245b18915163e5f945ae8a9b03864d8c53a94230b7216dc27288be8b13245458f97e516ba16243e495a5020a1ef45a897630ec92456bf28b5d116a5f941e393b30b135f945ae8589116b0804082458995362d745ac84dd122a239c44688b516c6162458f892d16a20e7c9859695079924b65ac8a9b16ba16246178b1e924f1ddca774915a6ea546cb6f9099117f223c3b28b552db62d5a45ac3c716b22a6c5ae8589163e228410697a691431c1c5af45898b12545c97f86ef16c60e74af98b5083f308340fc41df856e077a1ded5e3169d0dee1de837a911f01e4082800916b5111e21c84470ad920066b8800917511e5e0048ba48f0328dc00489948e8b27fc00489708e7f136c6b346f193ba00244b442b584360ad231ecbd300122c721d3c26106d10e8e749867086e701d44a14221966249345c242018fa6088421a8201137d08863e982212bc61f741b9822104020e8c5e3811725d60ec42c086c32d9a091c2a0808f2b310dce3ee83a704425d6c1d1820106e62674a7894af033e023c9f785db056e561a1b9c3a30442080408b87650762543c2c083a7022e53c4a57935d1c82067c047876d28860624a0042218fba1e0408b820104420904361858107622f1a110c11704020e8c9738bc70eca349c1108e4517c1088611083731fe50e8e3e987dd074608045e343a3874e04642f486f084030e8c9d587c90fba080431e85bb0762103a31ec7dd074e5d6c287873e874708041d8811726ee1f243ee874503460ebc9778201076201e41d18aa90e8a18f42b88999170a2d24ab3830700fe1cec0d18cbb090e3b7231ecad9213a42f431e43a38e8a080403c83b1271a427446e919507462dca3a2c5e9117d1cfe1008079213a23748ca867b076218f457143a38e8a0e8a31ed6a10e8a2dca2a3c7770e7d112e7d6828d1d6d0eb666b903e8753510c8aa8fe486870d3c40041e5a82e0792100c7dd0b021e4c08b82010f920d0c08c83af03460dac5af8b73179215e43bb89af0ee6236471485d117561b041d443438f2608043e48343086a0e9c08b83ad17fa2fbc90d854711ba1cec30488d90ba230c21d6c2010f920d0c08b81b7075a234c65943ad836e08043e485bb2436234c46e8d2922d6465430481d5256a30cc68a43a9822e1ba4a88434386861cec2dd93eb11ba46541d1d6a117910d0e59883ad040223642e8859f0b3a16043b9975b022e1e5c4c385810f1e0e8c5a983428747004c1ee83470a810d0e3c986e90e622dcc1a0817723f2551ca2193668403045c10082658b024dac0d1876107064c2c4638187106508062dd87810f921e4c21a840e833715e42dd894310420d0c61241178fba045a0c0c2c516e1045e3e981172756099408b955d040237441d482650336045caae820103021f245078c3f1482374c6aa83a325b2257c41843a98f02060413287c905890c963a7898684cb06041d88581086a066c08b82650ec20e0c1d482ad279e57ec649832525f247942ed834d2bca0c04a01932728b509960c089270869060608b955d04022f040cd81810f921e5c5c38b33179653545d641818336) (q (ReplayFast.packedGroup 6 0x11823e9c7d117ce00243e9452d8fa22f9c004852d0fa7172c5dd80ab124114b600487d117ce11d44908009015621d45dd44898f9209dc6c98b95058a2c3c3bb8b950a5a36142e587612a120f8c4d88d7310ea434460f848912761f4a4dbd6191a6d26c62968d852fd6061c3b085cb172a1e042c280fb183e24ec0bc8d368a5b1e4c5ca87810b0a05fc4d881ff183e24d42968d371ae60c7c2e6850507665864b4f91c3072646bc15c819f0f6a4cda4d8d20f1ae62c64296cb9502fe1ddc0db89352c661f4a055c5c10efa0e7c0e180a122ce2784418837510fa465429680aa81c7038c082481b903604124d7c2c517292486bda8b30922f364c0048bc88fa7269c69b47c98fbe09de13b8921275609dc5e081170fa6143c3e482c51242068c6aa81051ba229dc58880c5122e1cec463930b090e327c183807f1db924863e48bc10a1e35540de8277022e04143e98dd10ef658cc6da8c3f1ba62484162450f84ee2f0453b87c90a1e0b123e4c7c904ed1f4e3e98276934f5864082499d87660fe41d995909333473c01349958012427484c96df17762eac4c8d6db173d26363ec8772857f395472d82bf1c71149e7399527149e0b047c08527205d262688489d0930f08b41aa4985aa4e293c1678f912102149c8474981a10e3fec166904692f73f347cf82cd1f5d25d635b862283fb1f841b54013802607f20c1c0130305077e00981de92e3004c54942b580260ad240dc013103525be009974692db004cb7347bf80261efa463c013118d1a3e009868e92d3004c64d496580262f7a4b1c013162923f600988fc92bf004c506495d802628724aac01314351b7600986dc8e8f004c3a342df80260b7a1b6c01306d905e6009817886b7004c1ad494d80265eca4a5c0131ee125060098f948a3f004c28f492d802632ea491c01314b924560098c069223004c64648bb802622ea47fc01319611ed600987b48da3004c36848f180262b0a461c0131bc122fe0099164916b004c9f7410980260422450c0132399227600991308843004c21043d780260f5a447c0132ea50fe600983f890f3004cb67487780264872438c0131415205600995328feb004ca9547e1802623fa3ecc01316a51f5e009944e8f9b004c893478380261e0a3b2c013238d1d5e00987568e8b004c92446e78026313236bc01323f51b2e00990cc8c5b004c488439780260e5a315c0130d95188e009862c804f004c01346178c2e58b230ecffd139641222adc2e50ab50ab615681048c2b305c0048b288baf107c34d458bace2362a2c4c13328e5140e5df919b1255135e189912b0cf110f61748154886b14dc2eb43e5af86031449143e187c22bac26b84dd1b690f866e0887909c636aa1efc6d702090f762bc837128890b76004897483b7427490587f081d303a410b821d03b61d14b3b95c283b703a43a29677042e087419a413d8436085cad993bb020904e616e8fe5020903b634a829a81d303a408b81050c4a086c10b86171fca1f7437240e981d2045c082821b042e3f9410b821d0f4632e2074c0e9022e0414312821b042e185c3e986e51fc903a63eb87e112e2281c43b8434818303045b940e781ee2054ac540c18012342403b8d210fb21f3203dc5872bc101de03b82011a1101de0048b72804b004c10d93908043076c11f80490ab1006e23a80c90d821ba40768f40802701ec311861501d2045c03b86e7286a03040748117004201ec311861500ee1b9ca1a85590026009400d94dd0486578c12340c1822e156a03bc077018213cc3158013004a039a074c0e900f600244cc40e980f628e2073c5db149101ee752807780ee01ec073899080f71f6c2c440778b12039c09e80e912aa01dc03d894c81d3162403d8589087a039c09c8a2909ca02042f4801300360264060820b1d7a13c407441398af20f9409e960900ee239c40b8589087a039c03d80c107c20f7cae080f30bd2004c00d809907ba082c4db808109ca140c8fa81391d7626e439284811d8104f61f280e70b1616ec2c4843d01820f841ef8a4b12ca28fc04084e5289a236c47390d5102e5704079813d00f6275441083c92d59162e3e2858887cb0f942c487cf0b121f1454a43e58b1203041ee861d00120f94665899c87cb187400483e50a4a296a1f2c58907ca1f3c4b143e58c3a00244c2858b0b120f9403d89c087cb17a4009801b0b1210f404c80e707ba1d9404083e51d7601ec10547658c3a00242c48981087b03041ee843c8c3b162c2c480e700f626c22c5c5790b12039c1ee807712aa28f49988a17146228b4aa8854512f501de2bc83a1106e53ac49e87b30dde3bd403b84d101e63ab42f8458981ce26640048a38840b0bc42ac40e7822e004c00d80250042039ca6e820528ba0302073c7dd0c46185408b8589022e004c01080e70ab1081608b80130042039c10285590fba045c31186150b131f4c3724205822e0084311974107aa1f7c102455ba88604122accf1905c30b8408243379f760cdc7e84503818213c43848ef487635f1c7e68fab10e23eba171c2e3285a04121d7c46b21fa129a1c2c3b323850d9e28696ae84cb162c93f41fd863e0d5c1d982df2b3e1b0a0c1c3b31346484a09bc37511e102ae3bb83a10b82146c0e183db23a6140cb83887d01562f6a082c367001204140c1855b076233b416287d30eca) (ReplayFast.packedGroup 6 0x2e5408c82770a3e006a03bc9170f02002407c8a71015606e403b83a5170a1df42bc8109030a17bc46d88df11ce46d4904888d0aaa1ecc0d78bc707ee58320d7c6ef001215e40dc875b160a0dd41e781af060a05dc1df8880830b534c00485b70b7616e45dd8bc7175628943b085810a3a068c61089710cce21c2084c0090efa06e45988c3914ea20dcbb085b70b72134449e8bc717762eac3d98581166e0704b6d86ef030a2e7c26c8bb302125a6a1d2c0f9015617a43f1891701f229c40dc807707131d6c1c0c31f06b20d5c0268012837300241cf83a1170a45c4598407781f202ac03b8009132e264c48b81b9178e249c30641b9922e03e405583a500ee00248d68bbb166e05dc1c483dc81f303e41c081b9074b0dc403b41b9922e0e9448b80f903720e041fb83cb0e920f321fbc00917ad0f2e0048b851662103c53a85b70b7613944b08bbb13222f1a1d2c00907360e7c1d08b8523622cc21c0c0f9122e17a4090800907020e7c1d08b85129e2cc21c0c3cb03730024442888b236a478c4ca8cdf178d03e607c82770bc215f42e581b9001204847dd8203261604845a4872f074906e60dc8371018106e60dc800904ee03e41c083710a3e2dca1c0c009122e09dc07c87d1178e2e141cf87770b9615f40908b3123a60f6c0e1830b061221f41c08b49054a095410183712e0e17ec5b986ef0dca21d440a83f70b2903e613b800901f21f445e342bd857a3a7a082c9870209285e15e91288c2f0af430b4021857a0082507c2bd1ca5283615e8c84856b0ad408243a9857a0ea2505d3cf020925be4b7810483a7074c0824833857a20ca3a1c74302090ace15981048f7f1efc0824117822e04121f3c3e70209281e15e8ad6940b324c0824a01857a319a295c2bd0a552206440810493ff28d408249f7857a352a0d9c2bd036527d615e8e4893bf0af44ef49f3857a2ae24f7c2bd298527b615e915089f30af427c4753857a1d4a4f5c2bd2d9927a615e930e8e330af438c48fd857a23f240fc2bd103d1b7636e81048fdf1fbc08247478e8e0412439c87302092786adc810493bb5e2408249d7ab6204124a5c94b02091fae15e87ea93ab0af44f449d1857a385231cc6390209272e15e8e8e87ef0fdc08249c9857a32d24e1c2bd1bc5270615e8e2c937f0af49c945eb857a17aa4dec2bd1c7903c615e80f093730af48f54597857a165a475c2bd11d526de15e95b492cf0af44b347158e2a041245fc8bf02091cc615e873093630af494c4377857a0dda4abc2bd14a5250615e913e92770af49754935857a4d7a447c88f020924a615e9002924355ac082490793ee0412465c2bd276d20b615e8fb8904f55c40824815aba604123fad5e502091f4eaad81048f330af4abe410f857a043a3aaca0502091bae40a81048dd31fd408246e5aa6a0412370c2bd29891b7e15e94d08db30af499d46a5857a1a92369c2bd27711b3e9e081048d930af44f545dd857a45622e1c2bd21bd163615e90da8adf1b3c08242d985b20412117c22f020908de11b8104848f0af412342d385a6041216bc2d702090396072810485ab0b5408242b185620412157c2af0209037606e8104845b08b40824241857a0902121c2bd048508fe15e823e8a5b1b24082451b8db2041225dc2bd0dd1122615e86ea81df0af407742bb857a0aea172c2e5020911de36f8104846308c408244338da6041211dc23b020908e611c810485b70b6c0824317857a1b9206cc0d90209037e06f810481f3002407d89170eee255c06080f9170a06e63a495e314be0dd481f40f981f61ddc4ab80c10b8200241cf8f2f169203e49858b3081f315d40cc83db232e2c0c33d8317020a08b407c401b84ee006c3e480fb01562e5418e81b902250d4649a9317232e05dc49283508373245c5f38777172a170c2e685dd02fe10cc23b8d37037a06e495f4477824217345f38433199246cc1014433972a05fc26884ef09fa35f46b384bb183e2f54040817f14024afc5e7873b104e1614219877288c31b84082431d8fa209da00dc7c904ee006c3e88be680371f2407d80ab122e2c0400d831d00122cc4004877712ae03048d98b85073e3cbc582431d8f261f240558917172a044c60f8b951ae6031c0bf857517aa1ddc28d85dd037a4eb44838823105a233449884770add006e3c987c901f602ac48b8461122e1ddc0048bab0036255c060401b8036245c004831d14be0c2c8e9848880371e4c00d431d8012245c0909619170a465c18b8a892ba6261c18e92a6891358645c24461972a35cc08980c7003629bc4db401b8242006c082422184c21d9207dc929177502ae13b87c914e212240048993132e2f243e88be701560304bda8754815700245e48a71015603ec11097ad166108860048bab2bc606641d087d117ce297c1ba9203134d03ee0048bc9001203ec59883a10fa22f9c230858d0a5a24c44468221079514b63bb831f0b0a1e6439d82df86ae0d64361804d05bd118600480fb166206641d0916904430dd44a08b4881571f445f3877700121e045c2839f04422eac07d8b310156070c1ed9167232e2eecb83887d06ea0c5c61097eb0ec2061c3778381169206141ab82a50526176c17f42218fa22f9c0048b85073e1ddc2ee85c50a5a1f4c8688b310442070c4f083db22ce153cb83887d232a232c1ba83812bde)))) (q (q (ReplayFast.packedGroup 6 0x23a4228814f2f76129c11882c710ea130a253c049048a157c36143d594ee129c27e85010b4e148c2b285990abe2a2425786511526115c02189ef14f202341488e55004a182c33887df0b56159c177943b07a92a4e53c8e550d06182a544c4a7093a29dc2808a83147929ee72a8a799be20b0472d4a77822e129c27e85010fbf083471144a78b4e15942cc855f094e12a422984510dc20b62065c7df01962eb2537ca5d0f3a05b465c818094c340c455d9046942f1f3405a87d7142e073a52dc5c70b8a2f0a4a3d6a50ce101de3ee8076851f0a3c4a347eb94b643f43f597390f4244e252ec35d0682060252dc7a7094a12ea529c331197244d41a04a4f8a4605ac88a4419869a56da08dc41902361322525d201012d292649485b2945b159c2b285231459291e2b0856300e5070601e8285038123161f08e2691135eec53484a5015e425c3d087ea902b194402682428fbf032c0648aaa8f971ac432884888f93042c5b347b180f234123a4c49d2f751c1605881b28d531c8c2ad436d81e62af20c0c10b03021f6c6838b6702322fd47b98d0d252e1cbc3548325157a03cc462836c8d53042c0c087db1a0e2d9c08c8bf5036e2052100c4d5259506063e587df040206022a7c2eb0271152e1ba929e88bb04440ce43c78d625ce2085c749018200245bb810b16420f1c22e872f03861f6c5b894230f911176004845d16ed1526b048cdf0a961c1222ec00902162c841d083c70fb6081cb22410b818200240858f7316ed042e004810b0fb62dc2085c00903460f1c2f4810b1ef62d92085c0090a922db422e8a9d01d2042c26a84d916d623fc5b4410b8efa0e7c004854916da117454e85790bd20efc07483c70be2236c46f91b524121ecc2aa87b10dde153c08884e911524c2c18181b51672097cb7b810b11122daa22ec0090af217a41e3812109ba08342f8917d11b6237c39791b524120e7c3be855508ba2fea2a4c0090fb62dc478e85e9078e4eca0d5d2470d5245f2085c07506ea06ac0bb81b10a9215e40858a470f560f1c3ed80f8948f15e42ba800917722cdc5e143938c520e4a487c79d121d095e1c1825683fb5d6c0fe41df8436077a522c01d15b52906ad3896a8e6f1a14a5641b9806206e21dec3b307790f4e39b83d2947f050c912406b843201aa332c21b0cc9286e0248ab092d74eec16d4383870603a239ac21d0e6a188a496c27512d51b764d386dc8e8f59043a3436d87660db2409c1a312590d261a496ac8e031c0450d460f84aa183c40988bf046204e2492c8bf10350e761ce9317232e249453c4a3d9caa28e672d82c31d090fd610d86190c421ac41fa4a35809228d23c6c559137e04e2307c61b0c1e1e32095c12b0b1928d602189f082270cc40894a31974200246b44a2d80e6009a514c31d120d288e1a08cb9031a05b4a0643d3871a0f4a510c2ef0e5125d671c8e85059a396a49ac0610049228645089351dee04cc7a54935825a5cb23dbccf31f663d440948ebc8de742dc3db86f287271d942f642e5845e0b92095c31f0725048e0918eeb025625d47534123824624d2487c90f065a32e250fceef1dba0b347644a1d816e086c01287e11cdd286e20b86812655285e0b9835893ff26dc16a43cf8ca20f3a4d7c119167901ae056806b004d265e02b88452c8526567318e650b651d5e55f875692eb384457f489d89f24444b6346658cca25d229dcae70a76227448a4105863e04124c9c75b06b926465788119154126365008e02930f0bc40ad497180ba3a8a4b0c41f0139255636b87ba929f0ccc7df454797322e5c5c68b930a8e2e3a095c12d024e3a72091c12b024524d677f813515f90ffe00483ff1b05245e24c8e1891b31cd4b7f48a19f663c2c0928f509117081c0af453b8e9e14ea443d6db167d093e127961c910b010c3618246849f221444390d5236a46548d2824e9103095434c95bc90eb1ef43e7801a82af57cc4508156873b0e7490348718b82458a419c50d2c2d13060bf8a452186130240ad16d1a091f263e78b748e933dcc060472f96ca002467a41239c223bfc0918f308dcb1adc15d45cb9a6a00245c140e18c9624d42ac40db81b6038415e81c912a9165610b86550eda1d941508043048d0fde28285cd07ed10861cf92471705103e3288a1687ef12ac254865108d60c5a18ec1cd003507ce21081f284af157c290898c839b07344ff84e8839b07341fb85070222103c10b82eb0b2a108417a89550c5a167c2d782570b860c74253459581b6071cb5141cd8a0e085c088840f039a00740e388c2839b0fdc37f81cd02220aec1df82fa839b141c088840f042e07241dc81cd12a9147e34a872887ef141c088840f26160fda207c049008605621fbc31d04860f3e3258728879719c431143a5801204646c6431d8ca2090c28d41c18c6a109432d968a837318d42148ca8835f58e42444185840e056a0bcc2612a6d04262c0876110660d641ae86990685006e00d807784021f2200dc07700362e54084811300ee006c6848b950212364408c8c1f036e234a084c077172a0c7408c81092826307a084c07700362e5408c8c1f26fe174c3ac88d881f301dc4d7801b80ee2e5448b80f9183e006c18e9297071234da00dc91700ee364407c8c1f172a0d4469b87e300ee1e042f485850036172c3b091472a12013c0bc40f980ee) (q (ReplayFast.packedGroup 6 0x14fc57a85811542139c55a835115be0c7c16f453f95ee1f44578853f0fe62cdc55084e7030e16f455a936300262b7a29fc7d115e22bdc29285b71542139c55a9363250e2b7c1cd928a89cf26441eac7db15e50ed61da83d4894f2e44a48863c88f701242954467858e0d540c044578f0a24a2229c79f0f211066565880087eb16c407843d5954203245c643a7958e2a620cbc20d032d0d4e05889e914b90d361ab8180866b0034121432f84120c664d78c7e85c316dc50942d9a112139c84042c7866a570a152cedd1e5a412c8248f5f12664112129d0451dba4124273900c84271adc355813882cf266c0048a3a81f33e347c7847d1e0502f63e385e90fb602aa053c061004d01ce0d181f880bf0ae4311405b80f234ca01dc03b0abe016c0398449017a00ec02d91070a3a0a9402f407380b600ec02f8afb1caa147456782170b8614844a58495081215942af845908ce19a418c405f80b600ec2e1811700a214745678523014e038c02f945500e6062c106816680e700ec28e805f28aa016c2e180a705a62b3c10b852312de038c08b80510cae14fc2d585230ace080c039806b0cd222dc0fd40738aca159c03981ef06d5017e01d805b0b86029c169851d159e085c291896f01c6125c08b84750cae16ac2b3880d034e019402f8213041a080c2f487db03f61ee407c42138b5616a42d385991c4e385c6fb8e1b1c56387413889a8814f00ec28e8acf0b4e1664bea84ad088613f405340bdaeba1dca053c05b0076170c08b821280bf15943f6405b814e00ec028851d159e085c2d385230b32094c02d80bd00be0a84221808d095a02c4013405f8076016c28e9455058e017a02dc05b0f2600ec28e86570a4208b43b3914484a7029c02d8793007614745678657042e14842af8253045a24dc4a542538076016c3c98565017a094c52a860b0e2e19c2163c03b1276159c72c80a78a3a00ec56785650abe0a4c148880d08b212540538453022d029e28e803b159e15942af82930522116427e80a70427083428e803b00a2148c0c581679c3a376c0d48e0080b7016c3b6805b0076014428e8acf042e169c29185650ace157c109845902ce0b1c2308be912de03744608dd912c90b1e01d851d159e169c2cc85c3014e02f454187a30959059e2b2855f0426116402d803b0a3a2b3c32b82170b4e14842cc81670b86029c14880bd15060fd425686230b2e19c20b3c03b0cae148428e8acf042e045c0b38be68427016c28e803b0cae148410982c70ecd084e10982c786a600ec28e8acf092e00ca109c51d00762b3c2218497042e24ec88386390ead059e749887280b7157c3b9805b0a3a00ec290852302ce10641978213054b102401942538076170c05e86870c15084e291805b02ce00ec02885670c7e084c16985c3141e331417692ee842716a42cc87a9147a045c96b8be682cf00ec18f9145220d02f628e8e55147a102453c40a78aca157c28095ca80b7147401d8acf014e016c10b85211296159c1d3405b8a3a00ec56780a7042e159c02d8369017a03561738558817b159c1b4852304be25ba053c03b12760d6402881668077396c163803b069a084c0538e690d7e08e410b8521017a0a2c1388e811c9a19a431180d50562538a06ac2f500b502f61638213045a045c01d8353017a4b5c64040bd883e0f5401d8213014e39a435f8009079239e473b863b017a0b843618df101aa02941768dfe817b388c16980bd147e39544358dfe817b094c6f340a7858e00ec1a6856700b60da405382e71ca9029e72d8e69058e00ec1a682a50ace0da4109804d083e085c2b2855f1d0a0b64053845708a2129c4d540a7854a159c1b4805b0b56169c291846705e602f44b28e791be2379c7448dff006e029c144949f29960b2218cce5b1cd237c47268e891cfa09c42c44213842600ec18c881508a711ec6f843198abe0b1c01d84530aca115c1a68291063111ee3458e5a88a70b1c01d804d0ace192c9728242842700ec02683d5042e15942af8213147a57d40588719028a053c516845707b30a4c36f4213807615942af821304a6115a109c03b102a0f5410b85650abe1b8423386970526114c7738a1b05fd00ee72d82c70cfe0d3c20f82170a461f7c44d8e550e3a069c1098a390fca0f642268e091cf237fc7428e7d007618ec52b847b26a221521ecc21314723a0474286310d4624b44d58e4c8427085c0d3821305b2289c37082911c1239e47408e671bfe393401d83d902ca02a4301860691370b1c53680328fbf19fc2af85650eda115a33fce8b1cb639e438e841f1c12274c521803b1122226c87487ff0cfe1c640a88e228e33085c29185650abe114c22886e10fc919fe10b851d0aca157c3f9867f08a639f40d3812d1bfd19fe28e87f314da01241ea841f0cfe28f429583070ca21c646ff82c905fe26ac6f3467f9caa0b1c10b851d0aca157c08b82d9045a08e474287df14ae19fc6ff81a708ad29b61ea8ed28fdb19c4a7147e581161ba23efcc990616361238ec033058d1b0e3f28df0858f157c3618885058d129e2d585a70a46022c0a480bd004d0b1e36188e90086129c10b85230abe0b1c32a84c314da566c3d18027055e1562163c6c311d20b1a361c7ed00bd142e103850b040519fe38e867f29c5129e02485650abe129c22b869929d9129e1ea85650abe) (ReplayFast.packedGroup 6 0x36c4b586b10f4620b438b87210e4a193424494cd027a4e7422a82e9009e123c24f810d0fae559443b416b8412068206dc7a30322011c36981c10976185c41680db29b60afc25184a50d5a0ebc84b816b004e0afca6d80770ede1db474d920128820a3c1518a5e83231b4c3d181c129b60afc19b832703210cde3d186ad0d8e270c3ed843483231e8c0e086d30c9a122424982bf094a536c39080470fba0cdc31187650e661d3c2a98190866f0864bef82790de10c9e30c861f0c36193424484a509261b4c0e082bf29b6011c3e2824f064e114c84b85b302d6009a193c1c10c3e186c1278385008e242c131c61f04c50706023864d04361ac438e82bd01621224251849d0926129439087170382186c1278263804e05a40b691a6838311d415e821b008e0d6c39a86d30eca1d3c0c0819120be072c43b8e7f1c7639ec74181c11cd5093e131841a848f5264738423f84123be20bcca8b1ebd03ee02486d881c3012411f82671276005c4e08217076202c406080e113ca009cb9f833702da3eda070cfc71f9604840a2814f06763ae417585971f4d032e3b0873b0fba1f6c3e287cf0196038407d8c5517ca2e5c5558bc306122f3207dc209069a03ec5978aa7178a0e843bb824e81f703ec2b8850281f730943bb8aad06123eba070c7db0fba08243e280090226031478497bb08ea0ffc07080fb183a0e646c740fba13a15c446e8c2522d6164a070c7dd0fb61f143e78394819703843b0873b0fba1f6c3e280cb0012046408984c11b05032ebdd87dd0fb61f143e780cb01f60ed40898b93171a1b042718f410e4a3cf207dc7cf0fb61f7406587c501f6091c5d7858f1559032ebdd80cb172e2aac1848f2c81c31d7c3a887610fb61f743e787c501c20c9c62a8b971556266c5e18bbd061216dc2b88aa5073e2e1c0bc835a864f03843b0873b0fba1f6c3e28327069b2e4c5cc84450eee2b42193c0e10ec21f6c3ee87c50e7603ec1238bbf0ae2559c8d98b88848f1ddc6258c25073e15c48d98b8081f72a9c5dc8bc5061221c4498888d2366157c1e640e188ea1d843ed87dd0f9e1f1439d800902320ffc1d28d8f10e224bc41587c50fba002408980c50fb604643e783a5275a46cc2e54079841225ea02fccb9069900a62ad83530271005634a80290dbe297453794d7027225d4b1b867d0d1202c447e86950dbe2974023838314de009c02f8181197200541c5898d0bb9017e058804706ae17747018a010716204c0e740298d121a542ad82430e6200a4026835880531a241c1867d0d2a090c398804d00f200a4193805e80f30b8c07083850053091c39881090b8626140148693006701e407d40298c96091c121800d0e62156415d86190d361f6c3ee94990dca16342e189850066042437087270ee200a435c82e906d615ac0d184c711162822123c64b0ab2199431082bb001a091c19183588d73048c0ac87f28ccb156410b87d90d72192c33295dd0d2a006a3f6c3bf12c51b1602086c48fcb360c6bc84d502751f7e27182768f6b015c87c479f91c23c92053c03f015a029a3ccc27702322e523c8c207063a08323abc2071c191cfe3b2832306ad043e24b804b021d1c7632686d08e330ea49fa855a8da31ac418b46c58b02280a361d2c10b4e461206bc46b01ad07e60fc856c870f0e1c524410182020014081446d8f421e8c1ac8a1708da1d1235bcf3f1e0a4122351c0490ca22222343c0b9001a16cc343803b0a2e18fa345cfcd1f5e0b3c784441b8e421c5c20d86d08d0f123c24a91151ce200ec859467f843a0ca43f0899c8c7f02c48a1463b8f1624a231cc9870e51180e02187988b831c7c569459985d205621e5c5650a420f2a236c46d1ce1165e01884292ba906f62cb81bd174d165e5f98b2481a718ec24086c521ca034a00bc0490c96091a00ac015002e5bd415d455f873e172a2a9c16b0b6513163de801a83f313140fc42e581be0b92060c18101810e566c68be503322e5c0db83950736154c2af92e111b6239c86a881726a642ac5f580f32a3e1c246b4882725e237ec641455f89c6139426e8d7514624ac45f54395972e4f3486a88db072a486c6c643958fb62f9a0efc1c907723aac0ef839486ab0d5416380c08a7f4234166900087ab00246144351816e02b4171433b9f8e3f3c75c8fcb1f5e263c7a6431f87ae0672137cc7f00122d1a11ecec91dc60cec7794195842e086c09c4137abd616ca06dc49d0975002e1dd96410f8e118c3af8611063e25a43e3831f2be656941dd964108c61d7c3e287bd134e1e2c75585e510125c9454882eb03be0adc4bb92ed001608f40ca85670ad6036c09b855b0f6a012c0238850826f072425d8957122e57842e8813681b72a44976856b0ace06543e389772e4a0bac0e486110f7a59043c585e51246434c06d944312ae245caf08137826e09bc52f41378b1600242878a5f177604dc5cf431f8ac63dec10342df8e7e35f2089c31f0fe60b7c198831f0fe6160455084e7156a06dc0898af1250e38dc469839b15822bd486085d30eb2502218fc11315e2149418f8ad523061cec2738209031a5cfa18fc11315e2139c18f873b01ea2a82089c3510fe61f442738ab5154217a40898ad5036e45e418f43518bd21f44550811305bf2b543b082de863f0e0456f853f15ea170457b8ab526c60f5457842df95ee))) (q (ReplayFast.packedGroup 6 0x1c6c84684b508060b243fb87ff0ffa202c46a88bd10c6040c12886f909d60c4c054826507920d4c81a419182e600dc0dc835b079d05ce0389081006e3bbc39390890e3e412c846898f1eda04060a58fcc80e300dc77783b506fa06e401e810102423a14743817300e201bc202841b1ffe064409c441ba1e2246c567440591260df20b9c04b0432101409c80b1004e1f8453786b52e3a563c233850d0afe14d40b9872922b61b9a202c04b0432170c878910701b21ba428683210fc222e439443b58d260ed2201c28920d50df601b81b906fa0f3e2cc855886fb040428690f10ab500de01b832782a63f3201bc327037208640808121210e1ca43349429210229ac7a0855b0ab211f401b8043079e1b8447482e705d20ac4311875506620c847b6872b02c20df482e432783720bac53585588373407c0dc8eef14d6040480f81b91dde100c84094292112412c13a865d007a04842ad85c328ce0c9a201d01f080642240dc8eef209610147b68141028e052431c8558880b18d46504403a03e06e477781010242100c7ff904b0272156c13489f522a6083a201c727203e06e477781212096100c5358f4088071b84843847d006e1c6c8468315075f09c48354315a2160c44002961110c106e60dc8273209506e601e810102420ebc18a841f0372420487883b5211210ac84383ed9126156a1dac10121e25f242ad41b9824206e421390890e4e421a1d7c057006200bc8408fff0b8643e4825431582420c54aea9088862b04848258997062900f601e8695211100f601e855b14d619cc1d78f6d007a156c09c80b120960404777829d076a0bac846898f21020f9e02580ee876b0ebc7b6803d1ffe00bc825826707da4bf21d7c03d06b6156a01ec03d075e422201ec3b51dde00f42ac8f412096099c08081210d2e0a4c878901f21021c9c8438159084e0bc4533908d11461fda1d7c3b51dde00f42ac904b020219cc15082e91eda056428690f10b820eba1dac03d0ab23d04825810102420254148829721e2407c8449081076a3c3c7b682f102921ca21dac0091f9a051c0a98f6d12b2421a193cf6d028e3f3201ec327045a00f40c0837120d50c9e193839994d63bba193c327211204841da908103720e6480f43b5876a0c9c080812121e2107c1e6d0892096099c26b4399864e422482583cd028a3db438f8398879b00c4193908908520ed4825826702421ca41bd82f71ed90ed6193904b0706407c83583c91f9a41e40a882f50e510e0e03a824905410cde319908e864f412c133810102421a5c37082932f923bbc80f908100ae00c438d8727211a421cb21842710890c5638d908c807b00f4825826702420c5414b8293064e3bba18ad04b0242099c18a886111ee00f406c82310092040484481931dde19e420f8429080a42020c9ca871f9900f6825819504ce04040908fff0272156c0588383211218dc19b914d007a00bc01c90811dde3e440a78095116a05045438403033a1bb40c943378706422409c855b0162412c08089f501de0cdc777829d00963db417583afa1020e664c7908c870704e42ad8fff2096099c08081210d1a1a5c8f890810c8600f48a689f51dde0cdc7b68727210e109c1bdc31329020b2219bd04b04ce0404090837b062a218441f83371ffe156c107941d21023bbc31390890d2e5f2219bc37b20960484133831510c223dc1c1807702023b4c1cc814702963bbc84383370aba42221ccd04b0242099c18a886111ee0b94080883307ce42041cc87270e3e0524844908d1dde10a434843999e82421c0af847d052e3584212908887070d6c2ac437b82020dec2ac8139009227521bdd04b04ce040409082f1211a0ba480f8a851dde27d40a381490ab60a5c31c41018fb604040c9435b82863f321a9c2e720f104061a9855b03ba0d4c7ff835b1dde00bc4838507210e0484825813906f609fc0a18f6d03221c6c84684b50202202c2ff885d06260dc41d64191805e421c8448729085618dc654819086f7141c471435b86a60d5e535855a86a707343ed8192869b407c36d9642866f099c14983278f6a407a0c9c07703250afe03b84e70f8e2a3a147c2711d31098e1758558849f095480f41c185d2407a0c8c2eb203d062e3e387bd001208341bd818b0f8a307a0c5c18b041a06440e085750a8a1f1490d850e838300246c18d8718120ffa0c8c0c50f1617942c0881f1e11062e3e28a7081b71b4c06d896b0d621e8c41687dd0da6036c4b586b10c9a1e8c244882d156e533409e87250e42062c20f9333123a06442998537038212a407885af0e9e245452c824f241a098a0c8c18b083e4ccc36980db12d61ac43d1882d0e421c941478a5903220632147d4391419062e36980db12d61ac43d1882d0e4a1934244818b141a50e40e0c5390a6e18fa0c5c6d301b625ac35887a3105a1c5c39087250c9a1224a66813d03164ccc0e08537095216bc3a7891504c20ecc4a341c18316036c369896b0d621e8c4168721287e23440c6819105460a3c59f800918ed064636980db031625ac35887a3105a1c8455b94cd027a01043b78765240252b404e418b83161b4c06d896b0d621e8c3268489299a04f429d81908317062c0c8c6d301b625ac35887a3105a1f6c10681a083171b4c06d896b0d622adca66813d032201040c5818d02d21b8c3b241918da6) (q (ReplayFast.packedGroup 6 0x33e7ff80351f2200e4029805d1dde41ac0538061210e002c84486370cb65ca442188d70cee107c2129329210100d683580cf107604e402e8eef0082014c053806105d2009480f816102da41748928847006a219c71940cf80a641ac7ff910902720ba4126901e806b3ffc1128229006a17ac7a040a780c23ffc19887af067e03a47c8804102da009405382e2806f41ac7ff820f25fa088c84090892a220cfc224803680bb017482540cd9ffe20ec884824c80bb014c09c81c100ba014c2ad8fff04fe421c09a802f0016265c213908100961b6202ec1391ffe09fc843813500a60ba41a640539ffe3db42ad904b0272014c777827f00ba421c25a809912b6218442e883f11aa17f4a3a40998162026202ec0531dde156c09c80b100ba0266835800b035227a47c8405d89a2002c08b8fcd2a7a083202ac627041e4224218908080a73ffc825805d00ca407c1348053291a211c41e80550ab600fc09c80b10016040a02ec05500ba156c01f813920963ffc00587272112026414086370016107c27f8443293a27cc4e3908080ab156c09c904b1eda1bbc0059087025a12d4066969b00ee0152066c0b1032501762ad81390162412c7b686ef00160174843812d096a2c1cb4d93d680bb156c01f813901620654268805d00ca009c067811700160b9c8508fcd2a7a082202ec0cd04ce156c01f8f6d1ffe002c80f805d291a211c41e83a909a2002c1079081092e110ca9e8518819b156c01f81390162412c7b68fff0016033480f805d04d25234423883d0207033c107873d2101033e00583a8819b156c0058065258501565768009154500f61bc90e0806f4ccc7c840178de62b12005c0170ab604e4005908d209600f47b6803706ae3bbc06683ed210e12d403b8055019e35f4ae6969b1376359a02ac01700aa0fb484382670ab604e4005908d209600f47b680370242407c181866328ce0d2c34e82bd02030eec00d40cf85ce3e5a066c0171ffe01541ab8eef005e099c2ad800b211a412c01e8f6d211218dc47c842b1126421a02ac0170ab63ffc005908d209600f47b6803700aa422414083ed210e12d464a95cd099a132cb4d8c890ac2166c648842b09be3bbc13b814d0bf5015600b855b001601545358eef1126423401e8f6d006e421c25a8c952b9a5a6c4dd8c8880ab005c2ad8fff209609fc1cc4017a096005c80f83af00a901c636f82d280ab00f47b6800b211a525c884885d109a204402e866320960484a33831300aa01c47a080a501fe12d484380cd07060c9c77740cd807a3db4005908d00ba525c426881102423d0405280ff096a421c25980090ffa00dc3708eef02aa5c3c0679539296501c64278883007a3db4005908d006e3f340a89087003612d43d586f880ab412c01e8f6d00164234a4b910910ba0484189866328ce00dc1ea4017802e095401b802b80ee297a00bc267209600dc00b890921120a2c83540178016412c01e95cd002e0c9c2018eee802f002c846803d1eda00dc84384b5002701dc6be80091765002e8258195006e3a14743800b203e005c015829305d60bd4136855920f2161c02486df1e4e045c06c801320d60a243f091911ddd004e3b6906b07921a3c0098813172100ae825800b203e0bd483c802b079241aa015d0890016407c7e6802b1dde0bac2ac8151210e10ac825828d00ee00dc09083cd190100ae0a68262802f002c2a7901e80173f340158071001605442ac855b0c96054c777904b20d606a47c889eb00aa005a015c00b02a23d040a98eef0056412c139803d1eda02942ac855b00e200dc09080cd0592107c136822d05ca41ac0d48f9100aa0c3442e821102c20622066c7f90ffa200c4318bf10199002e0388195007a00dc7428e87001605642ad855900861b844a8843f089e15b4016c2af0fc1002e8438071007a3db48258249032a04840a68eef04e6002c07180df01b226ec0808fff05a6192c81a88e50fee2174164830d006200b48408f910fea2464835837102161d140d29524820309cc02e802f010e1fdc3fc9109107a1cb2005d04b029a3bbc1398077049200dc005829914bd03f63238734802f0cc4139803d1eda01743f3824a801701c400b8077007a092401b801b0e16002c15e87b905f501c601e8f6d2096048484486070cba09d4427910911ae2174038855902723f340a681511dde421c22d842b1f2219dc18886d3066d01c6844904b007a3db40908f0f20d601561e482ef20f100f60808fcd028e3bbc0a18f4100561564843904b024200f4840842701f900f67e681471dde050c7a0802b0ab2412c090803d083e01548468071038101567e68143040900f601e8fcd0286156402a8fcd028615642ad8a151e82051c7779087209600dc0908277038200ac1398a85132e0024b2d403d9f9a050c2ac80b7028e3bbc7a0802b0ab6412c01b81210be6040c01e90f108ea12b417486bb203e09cc178908d062a05ce00d95f3057500f67a09087210212ac213847d007a2e6a081cfcd028e3bbc0a18f41005615648258121083e03f617482f1203e4234038c273132d0156178908c807b002403b8d60806f412c01b8eef00e242040b99087084e00c40dc803d024206447b681031dde01548409087084e00c484484550e520a3416482f505d61c1c3fb9079206a322c40580a906f60e8407e410380aa) (ReplayFast.packedGroup 6 0x138c63140d5859e1c9c824855b0a1a43c482280d5022e00240898b9a822f01dc06a82cf0e4e41242ad850d21e241146b0811388523b740a9868a81ab156c23a847f01aa4ff4043410b80ee2e3408c8800820701dc2c58009173e2ecc26c8276814b03ec32a80a513de1db403b89cd14bd03ee4b5855b0f461c72052c077014a15643d1882d081e1f8c3c487bb078a035e03b80d681b701dc10497bc81af081cbde40a580ee035c32a8267027a036c3d287e314aa1db43a887ab1d1a0004036813f0149036e03b80d70ec208cc32a813d01b61f8c52a876d08c61a942c688bb095e12b4173840708860a8206dc75b01af1b4c49d91110da624ec06d80fb0baa232c0218655027a1e8c06b874d157e188a07dc0771196003432a87671192186c15d85950fc60bacaf940db8ab21e8c44e40d589020b3c82240cf88ce033606d805e81571844b9940a7944e0b42043c087210d029682682cf1e8502661678000810f212c79e406d9e7e0b3c824406b88ce0d52034cd6502322e2a02ec7bd00361b5409c405592d6127409c4053882e1c3a01ccc6900122cea017c35f08cd002e1e585b28003002c000401780ee29c2005c7db005d001603b8112800300bc2f480010f8e02aa000cfcd0002005a001c0490009000601c802f2096421c0998f41025a3db409a8eef1f9a0654a0e87db015a000c846800b00360004388947e800311d4001908d007e02b40058e851d0e07b498e866d083e160c133895d088e10fc84082f7211218d4000901e805f3f3400bc07700160832002c2f10271000e0028055002e000c02e908700a600bc377800b0e521b8414986df1dde170c7a096d90262420202ac01700a6002c12a8ac8802f014c80f904b000a005c7778a851f2e0154001802f00160bb407d855880ab005c777901f000a0174843800300a63db41a58f110d4e029481a80991e81005e80f80052096000c01780430dc24224835803520f2005c0818f6c802f005c1768558806b0f241474017800605840174005a096000c02e9087005e002c099812d146a3d0436c8f6c8007017484380031e820014099904a800b005c002901e802f014c825831110c2212402a4005800a000c066400580063d0402e908700a600bc377800b1eda029425a812712e2407c0028eef2096256c4078250800b085c0218291002d000e02e908700a600bc169904b206a000c7b6812d2915000e017904b05a640d4353805d210e014c37780031dde001484487290cb600d4148901f13125c9c42e88f311060c4485184db0cf100d608b8a5e800b00bc14b8034800700bc82582d3206a1a9c02e90870092014c09a946d0622000c002886110ba1fec8748989010e0aa480f842b05e601ac844952f05260c84793405d80d2093c02e8eef2096033c0978f4102523db4017804900161b6402e8eef2096033c0948f6d1f9a01b403b84d12a72087a036d04b00ba3bbc12486ef005e033c09780a71e8101a602e8eef2096033c0948f6d025e3d0401786ef01aa407c0368069014f0b4c17e406d8016170c36f80a708f501a602e8eef2096033c0948f6d05da40d43538fcd03de035480f812f1e8202b403b8053001626cc259948700d201b47428e87043e17dc2b640d581aa3f3403b84d100a6002ca9c832e81ab0174777904b019e04a47b682f31f2d033e03b805300160e9c0058077019e0afc08940cf80ee002c067872714e1033e825906b079241e402e8eef00a600bc005908905420bcc7b6898f2102035424b95f5206a02a4bdd946c819b0ba42ac405d805e014c00580cf206a156402e80ad019a407c331810b052e422439e90810c6a05944c4910082cb00bc067855900ba058600580430db1042e066901f00ba018482580cf206a1a9c2ac802f0086014c00589531316107c2219089210218d4000892d08ea11ea02ec0cf005e002cb41805c819f033c0b0810b203d058601782d31e82010c825805300160a44aaa8aaf083e110c84490810c6a527446b88650e960ba47b6410b805e033c1698f412096014c331810b1eda0494a33410b819e0154884885d209641ac02982ed21f641e202ad04b0cc60152067c02f20961b84844865b019e0a44835901f0216423c15588f322124182085c02f00861b84844906b0522407c0818f6d11960d3c17690c0820700bc3038847109e219c46b82ab211e1b4c4658f9106620d3c82e81650636180465040cf805e1b8484480432096002c121862f296e3db40668ca1203d033600589ab005d029e23a82d880a7412c017800b00a63bbc835827100bb26ac80f40538806412a01ac02f0016010ca5b402f9ffe014c01a802f00ba3bbc030855b04ce262c844828520d5017613f904a805f00d40298fff209604e42ad805d203e198c0178eef12ce2934840820f1076442402ad06120d500be02e901f1f9a014c1a8855b0272412c01a8fff00163a14743802f2c860154423803713d220f48408f91068a190c847822906620ce482e89df014e07ac4d889bd091a0e3487040a78ab6002ca43807700f213bc4d8405d80a60ba409c40558ab6412c01a8fff2c8644ec02a403989a254f201bc497009614aa01acfff20d600d413e904a806b014c02e8eef20d6029c7ff800b006a3e4401c8139019e03341a280370452423c321908128aa14d42978718819b014c17480cd203d))))) (q (q (q (ReplayFast.packedGroup 6 0x3b601487db092e0a1407687290eda0052076c077027202bc37281c901d90a1601480af009629a403b85c3005202bc24b818504da1f6c28f86ff050a0af417881cb0f223c82142c07704da1f6c3c882d084db0cf40144185832a128c09e40ed840e25ea065c7e11431017e3f089a4805300a402f80cb092a1b1c390813d030a03b20e6cea11dba3b5c2c48ef0830b24ec5328fc10ec21d9487782a9012a44da076c05f01961c849ae40cf9e1a44da065c0cf0196141c49d872714ca0aa2065c077019e017c01487db019607342ac818505e2147a065c0cf1276017c53280cb1f81033e014855a80bf00a42e1805f092a156a02fc0290b86017ca66855b156e4452061c5872779017e01485c312d6298c36a87c507a6033a014c4a1092e128c1368029018603b42e1805f027223f413ac70304e9017e2e184a10946030c329813906fe18ec1e9805e81db128c24b82850cae192409c872905d603b2142c0290942128c061826d092e0a1409c828d11f90a162518029094209b424b893b14ca168c2d481950d2a1ca435987730ec21d948f3866b13cd00a613684a3092e128401482170cae170c142828f0f061b2c36b85a30b52147c359959d1f810a3e381828e8553032c3b9428f8052170c340849709461ca2146c7030a3d0a16532802984da128c24b80290ca600a43998195027202c447e8e9304eb19f4394426d894609b44ba826f8a3a00ec877426d89221284134c5b304cb01dca4c40e1876225ec34580e12be9098e03b8b990232363a128c7650ee5093e52c824d88aa00e2125c07716fe00246984249845a00aa107c2790055083603b8fe884131f1c0fb41f98e4a29620fbc7c500d301a40b2407380ee07da034c7c50b7e07e403987c700d2002401c810304ee2e145d985770b76503c3bd88dd11ce4654446879b0d7e00243e382770b76044427481632616167c2d786ef00560eac37d89a117560f8c07184ae83f345c4039c0770786068c3e385e5041a01ccbd38e2303f20bdc258406980ee1f143de8be6807300e43e28248807300e41078068807301a40048b9f0f9e01dc0348209007245f4b268b2684130824124caf900d10826034800912fe25f45d08b7b073e092430687db041109260348009073e2e844be897f007215d43ed8209235a5aac5858c4b2d320dd446d876b0ed21d0401591b50d2a5e7440e8fca84673d84b5541bf93462694492403980d2002401c8b7b037e08cc104420380ee080a0dfc069001217a40df8b9e807301a4004823300ee081c034839f077e4c2c01c906284671f6c5cf406984661f6c034423380ee359a034c077171601a45938233049234b41048077252e1ef46b5424980ee08242bc8069164e2e2c11983891a0223b49a14233846601dc6b48b8b00d22c9c0db82092436234c46e8d01232a09246b5886f0701092603b87c51acd08ce03b8d69171601a459381b7040e08242bc85d91a5a38849a1969922da486c46981771ac6236c46e8d0117fe45ac9d684792f0a3582114c695044b08b415141bf80ee06fc8d982071fb106fe03b80090f8a2e8c10487cf174216ec4be897f0f9206fc0ec8b26842316ec1ee420f80122e8a104c0771aca00245ce41c1a61600aa095c077041900e61ba802b80ee00ac00481c104de00e446d96ab041e2d2a01cc077005600240958b4d041200e41cf877d038221ec98b8b091639083e03b81c104de15e40158009213a108c2f78b450b722d044438077005600240e0826f2dbe136454c8b492c6a2d0a104c077005600240958b4d03820ecc0ec863d040e07be1d08fc483b301dc84f412b80ee0762015c077167a0704137831903de31e401586f1025607663e28a5e825701dc90d88dd22d6236c86a8bd3157a03cc943839b036e129c0ec8c5d2386269c095820883b301dc0be88ef03b21b7464141ef80ee07bc52f4209a35e0ef4aab41ef80ee00ac0e0831917a62cf41378ccf157900ae03b81c104de31ec01584d106322f4c59e85bd036e07b4560836d00ee070418c8207167a2f4c0db826f0b7a30040ad402b80ee0704137831917a62cf42de81b718f607b45608207033215e44f192e111b6237c86a9209215603cc0f78c770056082463c83ab0dde1f142538483104d0826283958100ee15e42de933517a206b41f18c7d02ee44420f7c07703820c645e98b3d04de16f40db81ed1582081c52f841f0a1a1a4c7ea84d71f6507b60cc84dd27c64d4a0e0c7db005506e68238edd084e41120d2c4291e7d064e76e8eed04ea3b420c8c03f0086156a0b6c077074a2e5a034c07700d1059603b879882c3167c0e480f0819b01dc10381a0805f00bc1af80cc826301dca67412782c20ab409c871705b6049c41380770fb604c40a1820c82c301dc09f85e7024e1f6c0c08131041a04440b0855b0e4a1c5c0ac8fe9077e068c2d581c51e3a0c0c718875501225bec3b7834082c301dc10680df156601dc52982c712724382098c13f030204c4706890b21261174899413f80ee1f6c0c08207027e3e7c09891351f6e0ccc7dd41319f3e3ebc2ad8f090e421c5c7e58fcf0c6e0a0423893e721b1049e03b87db030211d428d89070ab60394093820d1f963ebc7cf8281026204fc0c691350a4a32e47db8f290a72253a09fc0770ead04c607487ec824f1db452941178a9e0a6a089c0770832) (ReplayFast.packedGroup 6 0x13fc0008039059a0b0c22383c0876b13fc01c40798252048412797bb093a0004166807902f22a0c7ab4079849e048418483b508b65eec24e80ad137e059403c445b8242093c2fc89cf08a600e427e847b28365efa22ac1212f75114e7eb8eb8876f3b741db9048888f111c227ca831dad111e5419033085240ba21acedd059e3a821c5ced1201a04bc78f42f982561a2a067c159040a193c17c8717016e1ac4244811508ae1e8c3d38473086a056410280b7136e1ac409e80cf0c4617b439c875304820e2c21ed4cd0b6510d687880cc88570a84015441b9da23bc477589db1d5110660ad88a10009101639282bc87230bb44b5415582aa0e421e3c43d05d20e461c88004814f029c77c43c58e4219141e34141878a05040a6802b139a3c9c02480330fb6204c10343c5828200ac0a6827f84fe0f146d68edc878b0a2456e427f9dca3fcc13f903e828300ac7d78141144e10120a0cfaf00560504145cfcb05163eea0a0c1211f5e0f1475c801700561c6c7e7814100e210167cf827d1f750506000869f029e3f240a08f4d05a23eac07188532852216c7e3890514f90f167d7802b07870a247dd43c1943e18742148ff8877b04e405880ee876f10a482243b19f923f1c2128fca83f31c840fc43999de2420c214908a871b3b4480d842920390d162868038865f06744cc42a9a10611f47a141ef8ab6568c4b541e3811a00e20ecc54b007102f62088038800b02f40f1800500122ab41548aab154e04ac2dd81d907320e7c9b18fc5077e0e320ecc1e3000a0024556812b03b20ecc0f7838c85531f3c00b4209817e27720f1c7c5002f00cc00b4163865e00245954157a05e40c421384251dae40cc3708721027100ce00d87bd0065040600d87c10067006c3e38033054e044401982a70346006c1e183a704ee5aac46d81190412055c1a285c5248e1b0c0fd8163170a004c0da86ef0ef627ea050c3c1003500ce0ab8345074e171401980090332006c3e3827727d6236c86a80a1170a04041548db103c50aa600d878b07360ef43dd410180361f1c0ee820710da0302019c3a700360b1c0db803301821f1c469827680670edc01982c702ae04040db85df03ba0d141d385c500361f1c3b083c504ee081c00093eb1c423f443ca82a8820304041d843c58b021d84a5a93c6876f0b1c0db801b0f8e45b413b43b1858e0e9c0ab8345003607243e3877b036e177c0ee85c504ee081caa485792d323884154c8db11ba23348b59600854f314c15441db8f8e006a0abc01b0f8e040e23a827702060b1c0b282a9036e055c8b683fe82af055c034801b0bca0f1429d41578206072408182c702ca0aa40db82770af2201c8b6934301825e2c01941038012040c5988069078a23fa081c00900d2006c2f283c502062e140ab853b0065055e0048103170a09dc034909d11be482400d83c502ae1fc40604157876e46bc6d792cf00de2442081c00902ae040c5dd415780d2512475880c0820709dc8d1909c80d309dc081801b00d2002459880390aee0ec446d82a7170a055c5dd81db249603020abc3c5003628940ab43b184ee006cb0487bd074d0a9e00d8069020600241538b308207040c01c801b00d20aa438883b100361c4419b870d0e160b1c13b85772dda23748b581b7078a1ef41d38405081a09dc2bb96ed11be227c46e916b08ea1d941de8c0d182a0722202c8ef0181040e00d810300d2081c7e7410384ee00e42bb801b00d2040c16382a9157a0b1c13b96ed11ba06dc00d86ef2be607248ca82c704ee1764aee96bd0eea1dfc19b83a7097230b497a8c0b02ee1cecb5880328207040c13b80390aee006c0348009166217c446d86ef04ee43542028009003657cc5c291930aa2006c37795f3170a5774b5e877f17660e9c25c85bb26891016004801b2dd21012081c01b2d7a040a202d5f317090d165d5800906890cce5db800906650816102872880ef01dc3f2418b80ee062a03cc07700f1100e03b879082d701dc0b5424780ee091a11fc077047d0e5603b8394837b01dc0de43ff80ee0ffa16fc07705bd0fb603b850a832f01dc0cb416780ee059a0d5c07703550f7603b87c887ab01dc62a43cf80ee151a1e6c0770b950f2e03b8614879301dc62c43c580ee1e021ddc0770e5d0ed603b88ea876301dc2c543af80ee20021d5c07716690e9e03b8be6874b01dc5f2439980ee2a7a1c6c077152d0e2603b8982870701dc42b437f80ee184a1bec07711510dee03b8f7a86db01dc53f421f80ee087a1adc07712ed0d5e03b95c686ab01dc51b435380ee25e21a8c0771465081e03b8206841701dc105434f80ee35da1a6c0771ad90d1603b8d72867b01dc6b8433980ee2e3a19bc0771af90cce03b8d80865f01dc60c432780ee35ea18dc0771b050c6603b8d90862b01dc6c6431380ee320217dc07716f10bde03b8d2e85cb01dc50842e380ee2e4a16dc07717190b6603b8b9685a701dc5cc42c780ee2e5215fc0771a150af603b87e2855701dc59242a980ee307a14ec07718350a3e03b8c02851b01dc5fa428580ee34ea136c0771a71072603b8d3681db086410b80cd9d860a7401540298fb600a42d585a50b6203b425181c912d6058406641c981da1b1c24a81851276170c34a8a651f821c5c3b0876521de104c89b82910ce103b613687db01da01dc2ad87910d15)) (q (ReplayFast.packedGroup 6 0xc32281db006e0c24163801b02ca062c8a7823e806f397472d8faf0fd607ac105403580061d2401040038006008402b8049006a1b62001c03700f2008402b807707b20edc01c8003006a00144e7808709fa04aa043c0352f76008203cc003006a008424b97ba806f008402b807707b2000c01a800500f200dc24b810f02f204a422340778042015c0018035000a5eec5418475092e01dc36f8699000202ac01a8005010200e203bc02100f2094a02bc003006a00140008021143e04e40878077060e0b3409480791eae0bc429f869f05d23f7402b86f50f561c9c00d40778272008403b82eb209a000c01a810f208a3fac058800113d23e0c04383b70c3a0a0c1f78b2c810f09fc0018021006a5eec50f8139016227a47c1847500023fac0879045075a0cfcb36884111320fc43b6952680ef09ac14c802a800700d40028001004226d40568077137e1b643c68a1f0096000c09a9045209a1534174889104d6393c8064077804200d400289b5015a3bac4f48f8f0352419a01ac035006501b6000904713020b0c7699030806b00d4014802102824f0c036403580ee008401a80870e521a5c0a040878042021c09c803505d609ac06293c30055031605883e6810f00d403b80210092021c56785c304ce1a5c21587290fb615fc4f3856b0d9227540778207015e0bd40fd40ab9dba0b0c76b4087849e4f0c36f40778066141c2868035804200d402590f1077901b601a803280d318ec22b82bc806b00840a080350a0e1a541274035807200840a082670242000403487270e3606e416682c302ae01b403b907d21063fe434f829320ca406c01a834b20ea0bb47b440778042109c769898080db0b341338ec90526106c0a18eb880d30084127814502a21c7c19d402180da0084000843500d202ac01c808700ee467c06a8727034a3cea043c0ab007201a40108001086a021c0dc8427059e3cea055c0770fb6040c03680c502b101de019806c80d301b403480db00d200842ad85c300da05640198697040901a6010855b00da43c401481010042156c878868b080607dc103402180d225ac010810929ce042401c806901561adc1db80f9085201da084c021020701b406dc50d006502ae01080ab00d21c8c036850109761e9c6f980db14f643f421d810302aa07a41f640ab804201a403680ab0207052cbde40ab80d20084391896b23fa1944055890d05fd02ae010872300d225ac8fe80ab0ca201b434287bd05fe1aac38984f306ed02ae010872300d225ac3288a7b1be601b409e84bb12ae26e44fb84f90932141427986ad015643f415e82930ee21eec0b782ff016a07c410a81ce804301a46f9896b00da04f40ac815f02060084390813b00a224ec0d790ef021a26e43568109149e176a086c96b021a07340ff81f7063907364b590ef127601446f9813d039a0d0c23641cd8afa081a0d7c13b00d2040c4b586990b8504ee034810300421c84036815f02b225ac09d8957123a0fdc15e83830f7504ee036802100d21f440af896b0f7a0c7410340218042040c39084ba80ef3a841608ed68043040c4f6806914c206bc0108039037201dc13381cd084e03e679d82c1205d01de010810300d225ac328872113921a6a010c1af020627b40348a6112d601b420f82410042205419891170eda39cc293813b055203e4288879314c21f4444b8077208a3cec81783050b11090634c8102835f01a4036815912d604f4028893b21e22b3c56685da820701a44b5824f2246170a067c59d0d5a1e0c0d7406980da1ac403480cf0206093c0ac864f05d202dc08697390da226dc22b827b04ca090213dc26f156d090609e9115019a01443e64103819e01a4036810304f6126424a848b0a0200e41208a550f420e4c0789513040e114a078c26501e10e4e6f38e7908523a0213dc0cf1dce0906034821f850603340b9c2550055040e28287d10975033e034806d0e4a093c0ac802905d2033a034c6450d6201b409e80690072036c0ac82e9016e26dc1e2810313721a64341862b07260904135802a82070f1401496d881b7191439185012e7101a6036806902b21ac439186452e72141408140698d6201a43ed87d1137101a620f806900da03160af8111040d01a603686450d621c8cb9c850500d101b600289f104f601b439280c508ba21fc1f281731be65ef410f87a101b6245a10fc005018a01b44f8872507ca21fc0b9896b0ca25ef409e840f057a27dc36b821f0f7505ce35880b705e205ca1f2c4d10bf254ec1c5c12f1e1101b6002827b10fe27c42ac80b70d1617e403680a507160af4176800510fe156417880b70c761eea1c5c5d508ae1ea2036c559000a01b443f427b87ca001443f844f0ab201b6174838b000203144f88727085609ec03643e5800a21fc227855905e2000406282e90716015c1f2801b1e5a3d0c3d583071519113e002887f13e2113c4b586b105d209ac01580cd0cb21aa4b9c444f800a031422e844f08b612ea22ece5b025e37c2227c00513e2194406284d110fe113c6f9845b2e721e9c87e845d2f7e54ec06dc1eb01b51176002812f1e1207ac2fc80da88b71c944f8444f800a27c41e0c7251dcd03164f88edd1d4210d418480c500021c9416340798242093c1e080792f7612740008a1f0586113a223c001143e0b0cafa8ed68783048412797bb0e92) (q (ReplayFast.packedGroup 6 0x2e621082e2816f065440d40a58346231a046c4172da901ee393828680e701cc2f4807b00060eccb208581018a2214046813f0766590406285810a3a081c71282bd24021e2c3e6899f07f2067c0ba408d8b02483402280410b3e1744876878f0eba12240c8407b8766590403985e9134e0ab4505940506521604a0389ad00f6505409382bc80f70ecc505807b056619fa03dc9a7055a0ecc50583290b025014a03875d2c8226b419586cb04c201ec2b5876d07460af203dc3b32c8216c40c1407380160ecc4d3878526622cdc027834680cf2784015405d8d3200e2029c509007100ee3e780ca806f13f401c40138f1614a4ad2801280670564002402180660084022800b00ce074a019d7c50cc250a42bf929a8043011400582170cae09bc56790f128de3b342bf843900660f7c01b80210076246c3f087a30a8500ee2f085a10b4616942f19483118900861328020806f43c4567857f2852025401d4033a1e22b3c32b8217008a002c01b8033012a022c1228acd0dd100ee3b18772806f43c456780450cae3b3410b800b0ab200cc04a808b0ec60914b3a82af0e8900ce87880450cae3b34567826f0eb215fc10b800b0f5259d42d18783004206240b492d0804308b4525400b8066002c01087d105f10086001800b032200cc1d487d10f9e00dc005803b0f520084019812b05a100ee001800b03221d6c465400b8fa2023403986b1057602e4006858d00ba00ec09e8003006600dc3d0807b0ca2090c07882650016182c36a80530d0d01ee55b843c801702e4006824305220994005407380e6023403d83c10fa200cc00180730c06010c3c2803b027a02340ef82031c4601ec13280370daa125424580a5016e4c041ac9331286d023601d80330fa205ba03dc00300e6180c328804304861e1401d8033000a1f4403d8039011a04ac0b78025114101ee3e8841f00e6000c02186030f0a00ec0198005263a077c10588a080e71f44039803b285e040c0b5807b00ba50fc55b94cd0f0a25ac0b091150176109401c80fb28a501ee019894907c2047403d4103807601cc4b58037056e533455b87850daa1f540b5816107721b3409b40738e4a00ec4b580370066040c0b3851502d60ee408e807282d700ec019816a82cf00ec0bc410380762adc019848b2a261f440b5405d8076000c37080330fa204ac0d0403b800600cc38280030066001401b816702061b5402e849d0946124c13286a30dc2159401d81a7099200e40c5830905be39f20c5c5ab0b52397c7308425132905e62fc81a082df04acbde416780665eea05bc2b702ce009a012c6b1016e00941768eab057502ee79d8ff905964112019c7cf0065002e32886b11dce02ec38b800a82db05042ad416784ca148c0e583871d55055e2128fb082930f1c06640738bce0d6c03983f50ace1af209dc7970699040e10b821b00b901ee20890b700f60dda036c2db09c60b8a01bc7a70ba617540818acf00da05240ab8037007204ec2128f3b0132411209dd04901323cfa01bc06d02061e9c0a480030276173c0ab868b028e1564268859f012a00dc10381fb144200ca0abc7a70baa040c001813b1da60534168414982060506370800282771e9c2ea85cf2f760be2087c4e509c20eba081c7a70b9e175408197bb032d040e081855b029a000a081c7a712f5040676982d080db1754080806d2f7504063e780330b9e1e9c17c406d8f4e01b44fa800280db01b40a882d08197032c004813b000a040408183d5062a05b41d285bd26c609b40b380c5057e043c065800902ce040408183d5062a05b41d285bd26c609b406282bf007215dc0be93428277032c0048101020605b41ca83a6826b01d40aa410f910238dc01540c5aa6e03141c2410989ba3f22065c0cb05b204247ec40cb85b20e9c08783a5170e1f141ea87db17864d8c2dc8bad29522ef498b88db10320664a2483dd01963ac40ec802a821f04248be8b87074e0b64320921907a9032e1d387db1786427434a80ca821b095411680f9111e1cdc39f41098202042410391710255042616c8167170e04045e18207025615e40d1810307aa2fdc1cf820d077e06d42d78109178639d415e8a290dfa2ed2084c00311e2410c182802a82071f141d341018fb60e9a07cc2b100f1036e0c88149089a4c7206ac043003a0cb44af40cf8d2a099c12a935d0fa630847d78fcb1f4e0c2432e800521d6220442790ef11ae2a047e340cb98422ef2062c38105720882059c239086604e2055c2e7019502764ff833505a901e631086190c2218944b6821312d604e403c809d05fe0c0405588bf003502ae09c802f00350276a0e85eb0add01e6a57807784fe00aa033c03300f2156c03b80df04ca1a54349809d00c6019c3b68a5d14a2379203cc55b00ee053c09c80b101be01e439440878536083a03cc2eb05de07f203bc55b027201e450f80b100ee06ca03cc075000501de0a6897a80d300a448e40378ad6158c2e186e108a100d61038fd8804302c403440038042000c01a804b094623ec32784090a3a15fc4e580ef015e02cc03b80370ad2104c21b80cf128214d43b94077897627243c18246806f0084001803509465eec47d84090afe279c0a04035806a00dc0194057864e00245d84037806a000c0fc8367007100d60018035049e1c840108005006a26d4056824f137e) (ReplayFast.packedGroup 6 0x56209bc13705d60b9c174803f0eaa03fc3b68a6e82b31edc0ae413781fe25ec35881098e4207fa081c725114103fe1458fae81530ecc00b40a787863ae2003c10905e60bd40538faf04c2383c7db8fbb1e9a0a2c7e7828904fa02a435388531d723e7c42a885910b6192c43488111106001c2ac81031e11001e7e782951f9212d409686f701fe1814003411d8e52004a084c901071e005a081c12502b605bc39185d6819f156c35486450bad02367d08012810b0624009405bad76004a01dca6300d2146a00bc013002e042401d401782ca023400b80cf2616081a00bc165079a023400b802b0026016c100813706ea0214004857902061f3c0658bf70b76582441088db11be239c0ac91b5241222342a586fb0aaa0e6c0df812b2381016e046802b06ea005c0428165079a0eec170805b0b02042406585d3166e1d6499887872812013c8838961047904261dd808d02ca0f3410881c10465005e0098165079a005c268842311b622ac0e5824b076a058422f85b911ba091c0958109073604740fa951d0e3e06d407997a70fd212fc09b87ad096d04260b283cd002e072c125824702564bfc90b8158802f05941e6801701e604240ac8199023a079c86a88db2d5600ea08ec08d00121f1415d410982ca0f34088811d025604241254017802e09fa0b4d6b90075005e0b283cd002e04ac26e951d267a056200bc1650206061c10381a3077e0afc001801701be18b40b4954c857f0244045862c830f05940468009079a15e4a8e815d02b201d404a819900560dd441081b10b765ad4065839b24660aea046c2fb030e004c046817d02fe0eec02d81891841006e234801a8567081c7e4418785f6061c0b283cd0232081c15984e51f910ace17d818702ca0f3408c8159157a03cc90d88dd22d606f410385bd23d2056a0c3c2fb056602340bb817d02fe0eec02d8013048a1d840c390ed28de0d72046c165079a04640ac85bd0af20dcc04642b382ca0f3417d811902b22af407b824b037a004c27897dd02c10aa6900856d013606920e0c2b300261f3c06581810382240c02d41c18bd20aa42dd81c1180a0afa0e0c1c105510afe2c08f7304ce0c1409b9163041a049c39d859f10090aa615480090f8e0aee1bf815885731c84474855a85530e6c10391c0851f009c3f095a884873dcc00942258486004a0c3c28f00b6061c12581650006040c0098115048606fc103815c80b72e04004805a830f061c09b82018f8a004a0c3c165079a15e415481612afe237c90487610b02000c081820107c615040bb8187002608a4046802b05f60dd494080a502b108060b283cd0af20aa40b0957f11be227c46e88a511b6135400182010d7e089415c85570eea1ddc92180ca85731bbc0098189048e1ca2112c40d04490aa60b283cd0af2000c57083e3035e13642068225113e237c2114225885a10bc3398085044a00aa147c2a90aea0bec0bf8165011b0f3408c828f02b2081c05f808d15790aa615482b382ca0f32154c003020617a484e88df241204340158375002606fc0ac82070332112c94f81891f8506fe05283bf0346037c0df42a7848e0932149c24700250a3e08c934102b10a1e3848012850b038c002427f849609de05e956883db0444a8e41db822205720e4c51b002505963ed80128143194c0e9408d81e6055200bc033000a0444103401383b6005c09580a12382004c0ed8164803702f42644013802e006c009827f039207b419b8711054e070c0ed8277098a0c642dd83552c0616b43c4857903324fac46d88df21aa227c90481e12aae03ccb0984cf099602341898561081602f4268927b2bce0304339825083db0a9c0e181db04ee131400983190b7607b213fc1db04ee131400983190b76006c153878b2b4a14a419b401383b609dc1538009098a0e9c615801b098a076c13b82a7074e005c2dd801282430484bdc409b8242026a13dc1210a2509b60908a7283d304840f44253824229a204bc121012d03ae09080ea823f048408f420b8242197a101c121041504ae090812a82bf0484101400582be00120adc15b000905760ae8004835306a400241a7834e0012048c0910009091e1a28004812b0254002408b81160012071c0e3000909162838004848713ec0024145828a00120a5c14b000905460a880048287050c002415382a600120a7c14f0009023e0478004822b0454002411182220012044c0890009036606c800481bf037c002414d829a0012083c1070009051e0a3800484830cc451140a7814e5ef2100c5b90401008e0118a44847f07ac4fe4073823201ca04ec651013908863e582d4842b002c3684213801e0c7a107c5b914b5081600586ce83ff002c4dc41fb801612220fcc00b062d07de00584ba83e3002c50341eb8016118204dc41f013507a620f851683b3107c20041d3883e101a01cc4590071073e2288038839b13b401c41cb89ea00e20dcc441007106ce2218038835f0fcc01c41a98a0200e20d3c4f7007102460488038834b10e401c4197886e00e20c5c697007106263498038812b025401c4093812600e20c1c683007105e621f803882eb112401c416f889a00e2045c08b007105ae2bf803882d3105401c416781d2188a0b0c2f700122df20accb23051d04fe1a78009175d04de632828482070b7417240fb8aea1642078c00b0fdd)))) (q (q (ReplayFast.packedGroup 6 0x3de32586a881eb048c01940f184ea004a070c4db01c1039e0958fc881a304ac05e407f82563eea03bc3b50025011e023949a80a7014c0094073812a029a026c11102b500c6157949a803f007c008949b0279006e15680168013059400d8119040e029c00d921b11ba45ac08c85bd001201340188017037a201c0ea81d7017e04f40398077045a08bc0c0828d24a20af455e928701e60e6c375961280ef15e42ad86bf2d32494406540738036046402685bd243623748b58009006206f40eb80bf027a336400b8807021a1ec2018c04d00360464103921b11ba45ac039803102fe3ddc0e88209031900c603b80cb003601cc02681190af2002414e81b7268605f4018407780360464103804d055a3eac0398faf1c42099c90d88dd232a236c2de85d9001201dc1ff829d036e2af43bc97dd28d501de90d88dd22d615e408c800902fe59ec41781d104120a32026c01b0232081c90d88dd0af200240058003019601d4304804d002e01cc1ff80f5145620bc39d83810519013600580cb243623748b58579275a5a641678fae8063006c90d88dd22d604641038009009a0a343d8817f2f0202fc018404d80360464103875b045a264c0788041008e28141e38298806316f455e894301e604d200dc01b07924c2c0158031009a04ac03f8eb8809b006c1e48009041a167c43a83bf06fa4c2c01581a3019600c41a88111009a02944a681bb058a097c5178a47123e09ac6ec9409063501360048875019600c4001801b079208342cf8077046e014402681bb29ee247c18d4077a61601da02cc65113dd00c606880590062054c0a6801b079200240888351077e068c106837d057e167c0da85af038e039c02294f709520c6c2b9810a81cf068c00483bf06a2253403281fc81a3006c1e4800906a2010410680a5260d031e01580998256001a02cc12b0063001c015801b26160f2200dc03103ba081c00d8faf004a004c392809905a2259c784401b801200c403a8a2b063607741038199036e001c015801b012a15ec02c8f772746171c2e4833d0196038c11f807d848a004a02cc1dd040e001c0048faf00360c34430883f005605ec0be81bb044608b47cf401b83ba081c7d78009006201d4515831b033206dc02c8fc9003604b4099806103c23c24418803f283a45ac09085d103a205ac0d7932e80b30774103800700563ebc004803100ea28ac18d80591e12031c092833d1e9a1744030807d045e08b409081b302d6073429e890b023d01f60038f9f0e863ca47e3405989a20774103800700560024018807514560c6c0db80bf01ce0c9c02c81d71046435485593cd01e60e6cac392f1055a1c441ab40598012171c2e4833d0196125c998403183ba081c0cc81b700123ae47d78031017a020409489cf13b204bc0f08a4d106245acbc081d703a20c6c2da817702d614f2018c0030012077410381990062001407d80e30b8e0cf2018c1dd040e3ae40cc80090006001c018807d00563ebc186885f1006218442481b709a201640a28f4d04aa524c7d3405980063c240aa80f3022a07841938835081a22c404f84bf08ca0342018c00300123ebc18688610ff63ae40db80f7067a171c07d84d1034e0c9c22f80311e125c3c4fc81e100b254fa018c4d10b8e02fc0a281d71e9a20a416488a70062121207dc1b7000a20940ae40f783520a1200dc00909a2006c0878113067a09dc3ef401b83ba081c67984d1114200fc003802b033206dc004847500360c9c26d80f72b16004c0c58f4b1ea603ec28d830f06363d5443081af0c6222541f58f4e8037006c075c46902360482062c0c5002d03862728056819f12544e240bd9f5e0e2c75c40ad8ac615ac0e74071812a0012034c139094625aa012c0a700e202b40128ef9034225ec058806905e202f400181e3012a024c06740bd817a5a32034c0251df2068403880a702b2025404980ea804b02b403880a701c20094bde8003012a17ac7e4812d1e9900960058a55031600a412681e30086180c04a80eb083201a401240eb8162094a070c071014e1a2c168804901620384178815904a60252070c05d023902b603880a701c202b4080868a815b029c03880e10016088400997bd0316115404a8159054e02b448940e19df206840588003007e03ac04a4071814e03f40708ef912f61ac40fb81fb0d1a01c2070c0fd014e04dc34580e10212012411a89c4826f03f400582210ca25ef402489c5021103f607e81090052004a084c141076103f677c81a112f61ac425181090761029e003802a80e3193c1d840079f5e0f0c0098eb904ce01c400380ff0e421c6c2ac866d05fd01c60538071000e5cba067c3d7023d02de058949a80e3001c05b80711c2e386c1388e1c816f1dc407f407184ca010c038826700f501c607f804304ce01c40b78419126a5cc410d819f01fe23a413286e1000e199c06a80b680f748044b0400781fe01ec0538267000e017e47486e10cd2010c10c80712e620b9c157805f016d001e13380ff00f6029c71180cf000e3eaa067c8e904ca1b84334864b04320c8c190835f06c21efc2eb81792295029e0538fae812f00fc3f0809701b101ee7d780ff0cd201ec09c86450432099c03c8623019e001c07e832324220302067cfa904fa3e6203dc0ff0cd2099c174807b02aa1064067816e80f7004c174813700f6) (q (ReplayFast.packedGroup 6 0x44090401d803a012e3928012803b0074014816502561a2a00ec003005212740c881950096094c057801d0bf2230c098404b8052094c058849d05a1003e00780cc808b130c12b402980fa00a201dc51b008900e6069820700e200aa014c04b0006026c00980970076581c025802909561f6c02780a1012a023c01c86030806077c03740a180560164a1f942f01761094056837b01a5026e02580130052025c25587db009e000c04d80a3014200ac02c943f285e02ec09b8f2d05023c52050c0970096004c3ed80290956026c083815b000600ecb03804f012a100c01c409b800628344db805905221c5c17f811101ad025e009804b0052013c001814d012d012e0e4804a812f029c1d8809480df034c01580251f9202540ab8fb4809f01bc0e4804e80f71db403382410082030403c8bd910f101e66f2806680df013c0a086450e4207e410a8078809f012c027806f000605344bd406f8282012a027c16d0097038c022c0eb095500e6a1780bb084a50fa019d201024100b6030809a804300340268021005a00cc02280d91d8500ce1328021005a013413c8261001a033c01082670186013c02680f9043200e431185210ada012c01940398ad615943378038809f00b4010804d050500e62b682a9034a10744e281152d3500ce00680cf123227140b5804d043200b401082670ad601bc01c8363012e067c4b589350ea900b6016804d004200cc02780a104d600340678021005a00cc02780a1009a030c133817528aa1474717807a814301340348267001a0ba4050806512c205d2050c0f50132038a027c033001a033c4e2808480670134027876d00cd00b6010800d009a00b402280d904d500b6006804d019e008413380330bc200b44e281d300d21f6c28e82af0bae1f841fd402d8b0a00343e8804d01f2033c01985e1032e060c3ed86230a4215b40509585005a04e2050c1970b0a013407c800d019e00cc2f081830c4614842b6804b805a01a2019c21d043603a4a3c80a0804300840b98921005600cc02682fd06060a6402289350eda1e7448780c0806705cc01082fd06061f0c00680cf009a03e408e80cd008a0184009851b138a06943388a1d0c4500861df80208063072408e402182e60034067804d00420284176802b00620114a2a81d31232047404a84a302be1062018c04d01420bb400680cd006205fcac64031801a01342ad803112d500860b9800d009a00ac010803300d20bb40bf80f48067013401080cd001a033c02582ed006603d2025c0cd019e25ac019c04b138a0172018c2d705da03d2010c00d019e013402280310ab625ac17680dd138a008401981ef02be040a06ec04d006225ac15682af027a156c00680cf01f207ac24785d1008a147407880dd2e3204cc4af83d304d104ce28e85e5240244543a2817081bb03c42e8804523da257c39b873480630034067804d01f200c406e80f18a5e14c403340dd81ba038c2518185008a1474006895f01e225bc900815f1c4903c619680f10c4500c6022800d019e2714a0e809500620bfa06cc04b008a25ac17480f48067025401940cf8c9e192408e40b7a2fa005a03fc2290301003600681b30372013414f807f0055028609c840912d501fe026800d036606e4141400f878e25aa006c04d001a01fc0a887430ab61c940a8855b019e013c007407f809a1d0c03f816504da0764219816680ff05940068203009a05f402583fd04da09ec2df855b040a1012033c34106ba0302006c04d001a019c025896a80cf033c09c400f8ab6193c03f8b3703b10036009800d001e04cc0b2804d024e084c05080d300cd0036026800d0096011405b86a9029102de006804500960594026874302aa09b408a94b0801b086c006804d019e009c3a180b70ab64bdc0a7825f0199003600680cf009a05f406c855a82fb033c0b34133809e033c0998167809a1d0c05b4133809a04cc218814f043d04ce02780cf01d701342ad40cf8c9e033a05bc55b0272012c05b40a18ec20282052c2eb019901fe4e2804b03dd01360b2804c80a31dcc3a78166809b029443a804d220e0804b5d82bc809b029488380510cae09bc10b829705220134a378495092e06cc2ac81d301864a743a7807f0bce06ac7ac81a32402564c20182ed065d01fe1038e252402048403e404d8cae0294883829100a201fc0738095138a0acc0718f590806013203fc657014a441c14b805101861dcc03f8095138a074c07185d10e9e07240be407f80fe029406080eb06e20022075c12b014a195c02880c3220e0a5c3b9813301d60382099c0a5220e0a440608875042e06bc0f1818d2da23a5c06a8e5712de04cc784407f80fe195c052910705220a5c1338051012a271400980e308ea146c2ac811d0002405481f89a905e23d920bfc9b501c505f607884ad08d6059a0bdc25b04ba1f3415a839706be1d1a0bcc1cb00250296028822d042e00ac0b280a501a5022e026811101b206740ae808b004d05861ba810a81a7081c003406d80023bf47b4869f01a50026004806c81a70024069415980120a920a2c009079d02e600480b8826f00244a2413580120dfa097c0091c2504b600483528253002419c412380122ee208dc00905c504660048bbe8227002416d410f80121112085c00905a504260048bc48203002415540fd856e005a07dc2310ab5) (ReplayFast.packedGroup 6 0x4d8c00b84df119e008e377809a803b003c0f640178526003c039815c8023005c0084015801e5472008c01501e6003c008815b0526055403a85770bd23c9446f889f2c760fa426a8cd50c6a103422f88db115612f432d80d3001600ac33a88f311ea235c884883d10ca4b7c84a83111f360a447d2401189aa16e42f4800f017e0044149814f1e4a2374452848507c6005c069802b001e01542294017801e4ed400ac4d5001e00541498fc8802b1e7c04f400b801a002c34597bd04420682008c4d51f9100060b280110002040443a80cb02365d8410080ae80030034089812d001e059408d80110002005479288db1156005cb118128802f003408993b5013d0056007829303b604b4048808a8003003c0b288750196000c360933f0002024404a808500b200ac13c80d3005e258a008c00d02ca21d4065811300221b0400688750196080408587770226046ca80954880230034007816510ea032c100810b0eee02dc0808113041e046c09680d32a9200ac46e80550cf6004403a807f05460a841138231045e043c05d80168023250c0cd8177019e0302007c00f02ca0072007c00f0022000c01180ed002a029c059823901490056012800f004603b40018011004e04740a880c3001e000c08e81510042038c1308014804f000c010804b049d0096007802301da000c008814b0286030c0228021049d008e0b2800f0006004401b80550056008c0a180250432085c10d80a32d7d009600180370066029c31182b106020efc1034023827a030a00ec00f0006004431480f1040d00560ac8399071a10ac036946904e63bb2008c011001e000c060824302ca21d406c820701960134088877b002a007401181090d4202e4091897302ee4b542cf94f680471dec2dd94ef045604642bc85812ace1cec96a859f23c90076060836f00b600aa00ac77b04c6046c2bc86a1184a4b54087873b0b3e07140f2401390ea032a008c165040e0444047400f801a054c0a6814710ea0044007801304c2011417f811d044207c406c4013801e05340a38153027a004443a8013023a00544b582ff008609545204015801a0884358935d002a1dbc326873500a207ec03582af00824b240c7802305ce0a3a00ac7730d8a019a009c06f0ab2064417782eb06d607f41b284b1033e03f401e8772801f0534009806f001d004e006814d028e04f40a98011018a047400981f104c2043417f809d010d004e0a68147027a054c008811d002625ac17f8e4b00860954a3d805901060942009c00d029a051c09e8011184221d411086b10eca121c03c4011827a00b403880eb006e1db402a855b0ab2064400a805f055e030c0558302801f15640c882eb05de0114030821b096207f4128800f055d0036008801d001a004a011c0232a52009a008c165004a0074008802903920654018803b050e038404c802b03c625bc08b829104620354053403b80220074012803b009a0294034403b806200740e48011001a00a412680dd01c100c600680e700510096008800d0062007600e8165005204ac7d7401d801a0594014812b004900460b2802900aa031a007c02d0eda0052006c00d002200aa006c165001e007407b807710ea126c072800d005201f4090806500760484031878700ca04ac06082312e7e23641b4407d805204ac03b800d00fa114a07bc077001a00a407b807d0256114a07bc00f003a00a4072822d00ee0484032803b80fa0a6a006c01d0019004e01d801280ff01fc009401782f6005a07ac169002503c60df801281d70ae400940e3854e004a01ac035002d02761bc809c81bb576c00940b38166004a017c02f0025036e7ec801681b3049c0094015802a004a06bc7010025033e0828016819b183c00940c3924a004a05ec51f002502ee1928016816b282c00b40af86f204d2056c921002d029e749801281471c5400940a1a366005a04dd5f9002d025e91080168127551400b408fa48e005a041c52d002501f6393801280f71c7c00940718e36004a037c7170025018637f801280ab1a5400940458e06004a01bc67d002500ce3448012805b1c8400940198656005a008c02902ca0262007c01d0052003c23b801100260ed407b80fb0056020c2ad855904760ba401681928023007400784770ab600442fc801d001a003c23b8c5700524b541014011801e0074118802b0c9603fa007c875006600a401b8011008a003c2788018801f01540074045801e011402ac0330022007401480bd02de07a428d80da808b04f401980290e2202f4003802b052e0e443428954801f00cc0088029001e02f4003802b008a01847128e2300aa01bc08f84f1002501be00e82af016a275c2ac8171122d015600e8029057a10142788559055e047a022c033005200de7a68faf024a3c22007c13d0066004400e8029008a003c2ad851b00aa07a4027803680ab16fc15e404f8126031a022c13d0066004400e800d0052011428d8c570ab20abc027804301a1013e1eb81f2808b04f4003802b045e00de7a482bc806700440958028803321d415e40118bf2004405e80288023006400e856f03d600dc014820b002200cc290894b04b2223c0224033805200dc027820b0bea1784019804326b9013e00e80370052082c008829700aa0abc03d4019806e00a42e6801d001a12bc2d385e10bea064401940118032))) (q (ReplayFast.packedGroup 5 0x17142bd80812c765e3c9aa400b90ea032c00682010006042c00081650256044c08d85b900164d8cb11810080170804001810b0eee00240038179000202040b2812b023604b405b8101033603140604009801a000c00081650011001e000816501cd000e0098165000e002c0008003040204241cf8fc52086080c18581dd025d001e0008165000e0efc1014007801a05943c98003075e083c10081090016001c00780c1073a04ba007c00d000e00ac0078001003e0432005c00f001600ac0b28007002304ac000400f801a000c000845506123cb40648165075d002e0068001003e006c054800b00320332001c8750196000400880c1001e000c06c83090465003e00785e910ea032c00880c1124e16ec1009363073e08ac625836f0e7600ac985836d1255000e2f48011000603a4000801b001602a400c80cd018d000e00189d101262212008c00f0022085c0628875019600041cf8deb1bda58741858248802300340078875019616ec0008011073e31846f58ded1896487cb0e830b0e761afc2ad8139005627840588046802317a40508034801f0034000800f10ea032c100813f0b1e0054060822d00560c2c0084015801a17a443a80cb0002080409f858f001e013484c88e7111a236c86a80150056015412a930b04060eac7e38fcb01b63e9cb74863522050056b6e8000801f0034000800f00560c2c100813f00234264473888d02c20f42007c05526b9002e05480b4800b003422a800a80030804006800100220054079816502120ebc00b83c9074200141a4811500ad00160078293003a0244002800301bd00760068293000200440b28109002e0f241d0801501e6034c01c96ad005650744ea883900ba24fc07180f50dde008200bc111002b004400a816502110056007951d002205941e4800d02ca003c003802b004a005402b8225050e02340ad815d08de00fc077802100aa0ec200ac00d000205941d783a1001e001c015802509a6103400b86ef1f92095400a83db0efa070c43e92bb05fd005e91480f4802b01ec04d4011801a00040078011027e005c09d801d002a0f2c003802b004a13644678a750045005600e8014804b003c149809502b900760798111001a004409f800107960e840124017822a00341128011027e0e24000800f02b6057401f8075000e00ac04a80890aee005c1e583a12d6a20dc0cc94eb127a06b40d887b301ae21d40bb83710dde032c05e80c109965d843578765012d005e65e832e8023003c0088225002e05740038fc90056137c04a4017822a004600e80110002058c19983a1002e03cc012d68711b615240094017801e0004003802b0b72) (q (ReplayFast.packedGroup 2 0x5940068001000604b400287ed00160024003827b009e0264068802b0092017414f4005801a002c10080030216044c000810110ea032c2e2800f0236034c0a29363000a00ac37780a904aa02b2007c009000e014c00680010006044c005812902024d1c4598817115e227c45691950402042c43a80cb0eee) (ReplayFast.packedGroup 0 0x1650022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37626 : (runProg 6 (evenMask 217) (s37626,get4 s37626 0) p37626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  intro h12 h16 h30 h56 h64 h76 h78 h87 h88 h91 h92 h94 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R (R Z7458 u30 30) u94 94),(R u1 Z3 1)⟩,⟨Z823,Z4432,Z823,Z823⟩,⟨Z1778,Z5246,Z1778,Z1778⟩,⟨(R u49 Z2492 49),(R Z6170 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3609,(R (R Z7778 u30 30) u94 94),(R u12 Z159 12)⟩,⟨Z1002,Z4704,Z1002,Z1002⟩,⟨Z1962,(R Z5378 u56 56),Z1962,Z1962⟩,⟨Z2661,(R (R Z6582 u30 30) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R Z324 u23 23),Z3813,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4878,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2088,Z5608,Z2088,Z2088⟩,⟨Z2819,Z6897,Z2819,Z2819⟩⟩,⟨⟨(R u12 Z475 12),(R Z4156 u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1490 u30 30),(R Z5142 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5773,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3137 109),(R (R Z7218 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,Z7548,(R u65 Z30 65)⟩,⟨Z894,(R Z4540 u56 56),Z894,Z894⟩,⟨Z1841,Z5275,Z1841,Z1841⟩,⟨(R u113 Z2515 113),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3661,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4758 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1987,Z5410,Z1987,Z1987⟩,⟨(R u49 Z2687 49),(R (R Z6722 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨(R u91 Z1283 91),(R Z5060 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5643 u56 56),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2877 128),Z6952,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4189,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R Z5163 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2319 109),Z5809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3186 128),(R Z7301 u16 16),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R (R Z7647 u88 88) u92 92),(R u65 Z63 65)⟩,⟨Z931,Z4592,Z931,Z931⟩,⟨Z1875,Z5305,Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z6326,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z249,Z3708,Z249,Z249⟩,⟨Z1098,Z4789,Z1098,Z1098⟩,⟨Z2020,(R Z5460 u56 56),Z2020,Z2020⟩,⟨Z2754,(R Z6775 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z380,Z3906,Z380,Z380⟩,⟨Z1322,(R Z5080 u78 78),Z1322,Z1322⟩,⟨Z2205,(R Z5721 u56 56),Z2205,Z2205⟩,⟨Z2963,(R (R Z7005 u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u45 Z633 45),Z4232,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z5183 u56 56) u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2335 45),(R Z5843 u56 56),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3293 128),(R (R Z7356 u16 16) u92 92),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R (R Z7703 u30 30) u94 94),(R u65 Z115 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4672,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u45 Z1899 45),Z5346,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2587 49),(R Z6470 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z286,Z3761,Z286,Z286⟩,⟨(R (R Z1145 u88 88) u94 94),Z4853,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2062,Z5494,Z2062,Z2062⟩,⟨Z2780,(R Z6825 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z406,(R Z4036 u56 56),Z406,Z406⟩,⟨(R u91 Z1400 91),(R Z5100 u78 78),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2228 107),Z5753,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2988 124),(R Z7112 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4280,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5206,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5981 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u128 Z3310 128),Z7406,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z7483,(R u1 Z18 1)⟩,⟨(R Z827 u78 78),Z4452,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1782,Z5261,Z1782,Z1782⟩,⟨(R u49 Z2498 49),(R (R Z6198 u30 30) u94 94),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z173,Z3616,(R (R Z7787 u30 30) u94 94),Z173⟩,⟨Z1006,(R Z4716 u56 56),Z1006,Z1006⟩,⟨Z1968,(R Z5386 u56 56),Z1968,Z1968⟩,⟨(R u124 Z2665 124),(R (R Z6590 u30 30) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z330,Z3820,Z330,Z330⟩,⟨Z1215,Z4889,Z1215,Z1215⟩,⟨Z2092,(R Z5613 u56 56),Z2092,Z2092⟩,⟨(R u87 Z2823 87),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4165 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1507,(R Z5147 u78 78),Z1507,Z1507⟩,⟨(R u45 Z2299 45),Z5778,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),(R Z7251 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z35,Z3455,(R Z7571 u88 88),Z35⟩,⟨Z907,Z4556,Z907,Z907⟩,⟨Z1853,(R Z5281 u56 56),Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R Z6272 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3677,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1064 u23 23),(R (R Z4764 u56 56) u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1991,Z5417,Z1991,Z1991⟩,⟨(R u49 Z2700 49),(R (R Z6739 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨(R u91 Z1292 91),(R Z5065 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2176,(R Z5649 u56 56),Z2176,Z2176⟩,⟨(R Z2889 u88 88),Z6967,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u12 Z579 12),Z4209,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u87 Z1600 87),(R Z5167 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2323 109),Z5817,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3209 u94 94),(R (R Z7322 u16 16) u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R (R (R Z7655 u30 30) u88 88) u94 94),(R u65 Z67 65)⟩,⟨Z936,Z4616,Z936,Z936⟩,⟨Z1879,Z5312,Z1879,Z1879⟩,⟨(R u113 Z2551 113),(R Z6362 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z1105,(R Z4795 u56 56),Z1105,Z1105⟩,⟨Z2044,Z5466,Z2044,Z2044⟩,⟨Z2764,(R (R Z6784 u30 30) u94 94),Z2764,Z2764⟩⟩,⟨⟨Z386,Z3981,Z386,Z386⟩,⟨(R Z1330 u30 30),(R (R Z5084 u56 56) u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2213 43),Z5731,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2970 u60 60),Z7049,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 Z660 109),Z4236,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1630,(R (R Z5189 u56 56) u78 78),Z1630,Z1630⟩,⟨(R u45 Z2339 45),Z5856,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3557,(R (R (R Z7736 u30 30) u92 92) u94 94),(R u65 Z125 65)⟩,⟨Z990,(R Z4677 u56 56),Z990,Z990⟩,⟨(R u109 Z1918 109),Z5363,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R (R (R Z6534 u30 30) u92 92) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3765,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1186 87),Z4858,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2073 u56 56),(R Z5499 u56 56),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨Z2784,(R (R Z6849 u30 30) u94 94),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z434 65),(R Z4126 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5118 u78 78),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u107 Z2235 107),Z5759,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3011 43),(R (R Z7138 u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z751,Z4330,Z751,Z751⟩,⟨Z1744,Z5214,Z1744,Z1744⟩,⟨Z2435,Z6010,Z2435,Z2435⟩,⟨Z3321,(R (R Z7424 u88 88) u92 92),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R Z7507 u88 88),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4514,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z5266,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),Z6218,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z180,Z3632,Z7827,Z180⟩,⟨Z1018,(R Z4720 u56 56),Z1018,Z1018⟩,⟨Z1976,(R Z5393 u56 56),Z1976,Z1976⟩,⟨(R u124 Z2669 124),Z6678,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u87 Z334 87),Z3825,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z4894 u56 56),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2096,Z5626,Z2096,Z2096⟩,⟨(R u87 Z2833 87),Z6933,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4172 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1514 u94 94),(R Z5151 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2310 45),(R Z5784 u56 56),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3153,(R (R Z7261 u30 30) u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R (R Z7599 u30 30) u94 94),(R u1 Z39 1)⟩,⟨Z922,Z4568,Z922,Z922⟩,⟨Z1861,(R Z5288 u56 56),Z1861,Z1861⟩,⟨(R u49 Z2523 49),(R Z6301 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1072 87),Z4771,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1995,Z5437,Z1995,Z1995⟩,⟨(R u113 Z2714 113),(R (R Z6755 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z366,Z3879,Z366,Z366⟩,⟨Z1307,(R (R Z5069 u56 56) u78 78),Z1307,Z1307⟩,⟨Z2196,Z5710,Z2196,Z2196⟩,⟨(R u49 Z2908 49),(R Z6976 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4216,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u87 Z1606 87),(R Z5173 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2327 109),Z5826,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3234 u64 64),(R (R Z7336 u16 16) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R Z7669 u88 88),(R u65 Z71 65)⟩,⟨(R Z960 u27 27),Z4627,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1884,Z5321,Z1884,Z1884⟩,⟨(R u113 Z2555 113),Z6390,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,Z3733,Z270,Z270⟩,⟨Z1114,(R Z4809 u56 56),Z1114,Z1114⟩,⟨Z2049,Z5471,Z2049,Z2049⟩,⟨Z2772,(R (R Z6797 u30 30) u94 94),Z2772,Z2772⟩⟩,⟨⟨Z394,Z4008,Z394,Z394⟩,⟨Z1343,(R Z5091 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2218 43),Z5741,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2976 124),(R Z7062 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4248,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5197,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R Z5864 u56 56),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R Z7755 u92 92),(R u65 Z130 65)⟩,⟨Z994,Z4688,Z994,Z994⟩,⟨(R u109 Z1936 109),(R Z5369 u56 56),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2626 u123 123),(R Z6554 u92 92),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R Z299 u78 78),Z3774,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1190 87),Z4863,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2078,(R Z5505 u56 56),Z2078,Z2078⟩,⟨Z2801,(R (R Z6853 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z446 65),(R Z4138 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1425 12),(R Z5122 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u43 Z2243 43),Z5763,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7159,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z764,Z4348,Z764,Z764⟩,⟨Z1756,Z5220,Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6066 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7435 u30 30) u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R Z7527 u92 92),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4528,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z5270,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),(R (R Z6245 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3639,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4752 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1983,(R Z5404 u56 56),Z1983,Z1983⟩,⟨(R u124 Z2674 124),Z6717,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3847,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1275 u27 27),(R Z4900 u56 56),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2101,Z5638,Z2101,Z2101⟩,⟨Z2869,Z6942,Z2869,Z2869⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z4176 u56 56) u78 78),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1518,(R Z5156 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2314 109),Z5795,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7294 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z7614,(R u1 Z43 1)⟩,⟨Z927,(R Z4576 u56 56),Z927,Z927⟩,⟨Z1867,(R Z5299 u56 56),Z1867,Z1867⟩,⟨(R u49 Z2527 49),(R (R Z6314 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3691,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1083 87),Z4778,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2012,Z5454,Z2012,Z2012⟩,⟨(R u113 Z2725 113),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3883,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1315,(R Z5075 u78 78),Z1315,Z1315⟩,⟨Z2201,Z5715,Z2201,Z2201⟩,⟨(R Z2942 u123 123),(R Z6997 u92 92),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u45 Z625 45),Z4224,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u87 Z1612 87),(R Z5178 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2331 45),Z5831,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3246 128),(R Z7347 u16 16),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R (R (R Z7688 u30 30) u92 92) u94 94),(R u1 Z92 1)⟩,⟨(R u87 Z969 87),Z4652,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1888,Z5326,Z1888,Z1888⟩,⟨Z2575,(R (R Z6456 u88 88) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z276,Z3756,Z276,Z276⟩,⟨Z1140,(R Z4834 u56 56),Z1140,Z1140⟩,⟨Z2054,Z5483,Z2054,Z2054⟩,⟨Z2776,Z6814,Z2776,Z2776⟩⟩,⟨⟨(R Z402 u88 88),Z4029,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5095 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2223 43),Z5746,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2984 124),Z7078,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z696 u30 30),Z4256,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5201,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5962,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3306 128),(R Z7399 u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3587,(R (R Z7772 u30 30) u94 94),(R u12 Z149 12)⟩,⟨Z998,(R Z4696 u56 56),Z998,Z998⟩,⟨Z1953,Z5374,Z1953,Z1953⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6574 u30 30) u94 94),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z315,Z3799,Z315,Z315⟩,⟨(R u87 Z1194 87),Z4868,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2084,Z5603,Z2084,Z2084⟩,⟨(R (R Z2811 u23 23) u56 56),Z6886,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4150 u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1466,(R Z5138 u78 78),Z1466,Z1466⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5768,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u45 Z3113 45),(R Z7180 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z775,Z4362,Z775,Z775⟩,⟨Z1771,Z5241,Z1771,Z1771⟩,⟨(R u128 Z2481 128),Z6110,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3352,(R (R Z7454 u30 30) u94 94),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R (R Z7459 u30 30) u94 94),(R u1 Z4 1)⟩,⟨(R (R Z824 u76 76) u78 78),Z4444,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1779,Z5258,Z1779,Z1779⟩,⟨(R u49 Z2495 49),Z6174,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z160,Z3613,(R (R Z7779 u30 30) u94 94),Z160⟩,⟨Z1003,Z4706,Z1003,Z1003⟩,⟨Z1964,Z5380,Z1964,Z1964⟩,⟨(R u124 Z2662 124),(R (R Z6584 u30 30) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z325 u23 23),Z3816,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4879 u56 56),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2089,Z5609,Z2089,Z2089⟩,⟨(R u87 Z2820 87),(R (R Z6908 u30 30) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z478,(R Z4158 u78 78),Z478,Z478⟩,⟨(R Z1491 u30 30),(R Z5143 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2273 107),Z5774,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3139 109),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,Z7552,(R u65 Z31 65)⟩,⟨Z904,Z4546,Z904,Z904⟩,⟨Z1847,Z5276,Z1847,Z1847⟩,⟨(R u113 Z2516 113),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3663,Z194,Z194⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4761 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1988,Z5411,Z1988,Z1988⟩,⟨(R u49 Z2688 49),Z6727,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨(R u91 Z1284 91),(R Z5062 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5645,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,(R Z6959 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4196,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1588,(R Z5164 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2320 109),Z5810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3195 128),(R Z7302 u16 16),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R (R (R Z7652 u30 30) u88 88) u94 94),(R u65 Z64 65)⟩,⟨Z932,Z4596,Z932,Z932⟩,⟨Z1876,Z5306,Z1876,Z1876⟩,⟨(R u49 Z2532 49),Z6338,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z258,Z3710,Z258,Z258⟩,⟨Z1099,Z4791,Z1099,Z1099⟩,⟨Z2021,Z5462,Z2021,Z2021⟩,⟨(R Z2755 u56 56),Z6779,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z381,Z3910,Z381,Z381⟩,⟨Z1323,(R Z5081 u78 78),Z1323,Z1323⟩,⟨Z2206,Z5724,Z2206,Z2206⟩,⟨Z2964,(R (R Z7006 u30 30) u94 94),Z2964,Z2964⟩⟩,⟨⟨(R u45 Z634 45),Z4233,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u91 Z1617 91),(R Z5185 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2336 45),(R Z5849 u56 56),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3294 128),(R (R Z7357 u16 16) u92 92),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R (R (R Z7733 u30 30) u92 92) u94 94),(R u65 Z116 65)⟩,⟨(R u87 Z981 87),Z4673,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u45 Z1904 45),Z5347,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2588 49),(R Z6474 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z3762,Z289,Z289⟩,⟨(R Z1146 u94 94),Z4854,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2064,(R Z5495 u56 56),Z2064,Z2064⟩,⟨Z2781,(R (R Z6830 u30 30) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z408 1),Z4044,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1403 91),(R Z5101 u78 78),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2230 107),Z5755,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2991,(R Z7114 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R Z747 u16 16),Z4284,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,Z5207,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5986,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 Z3314 128),Z7407,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R (R Z7502 u88 88) u92 92),(R u65 Z19 65)⟩,⟨(R Z828 u76 76),(R Z4456 u56 56),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1784,Z5262,Z1784,Z1784⟩,⟨(R u49 Z2499 49),Z6202,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z174,Z3618,(R (R Z7788 u30 30) u94 94),Z174⟩,⟨Z1007,(R Z4717 u56 56),Z1007,Z1007⟩,⟨Z1972,Z5389,Z1972,Z1972⟩,⟨Z2666,(R (R Z6594 u30 30) u94 94),Z2666,Z2666⟩⟩,⟨⟨Z331,Z3821,Z331,Z331⟩,⟨Z1218,(R Z4890 u56 56),Z1218,Z1218⟩,⟨Z2093,Z5615,Z2093,Z2093⟩,⟨(R u87 Z2828 87),(R Z6926 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4166 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1509,(R Z5148 u78 78),Z1509,Z1509⟩,⟨(R u45 Z2300 45),(R Z5779 u56 56),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3147 109),(R (R Z7257 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R (R (R Z7588 u30 30) u92 92) u94 94),(R u1 Z36 1)⟩,⟨Z908,Z4558,Z908,Z908⟩,⟨Z1856,Z5283,Z1856,Z1856⟩,⟨(R u113 Z2520 113),(R Z6278 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3680,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1065 u23 23),(R Z4766 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1992,Z5432,Z1992,Z1992⟩,⟨(R u113 Z2708 113),Z6744,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z3876,Z360,Z360⟩,⟨(R u91 Z1293 91),(R Z5066 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2177,Z5652,Z2177,Z2177⟩,⟨Z2893,(R (R Z6972 u88 88) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4210,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1601,(R (R Z5168 u56 56) u78 78),Z1601,Z1601⟩,⟨(R u109 Z2324 109),(R Z5819 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R (R (R Z7323 u16 16) u30 30) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R (R (R Z7656 u30 30) u88 88) u94 94),(R u65 Z68 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4620,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1880,Z5314,Z1880,Z1880⟩,⟨(R u113 Z2552 113),(R Z6364 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3719,Z267,Z267⟩,⟨Z1107,Z4797,Z1107,Z1107⟩,⟨Z2046,Z5467,Z2046,Z2046⟩,⟨Z2768,Z6788,Z2768,Z2768⟩⟩,⟨⟨Z388,Z3983,Z388,Z388⟩,⟨(R Z1333 u30 30),(R Z5086 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2214 43),(R Z5734 u56 56),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2972 u60 60),(R (R Z7056 u16 16) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4238 u56 56),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5192 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R Z5858 u56 56),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3299 128),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R (R (R Z7737 u30 30) u92 92) u94 94),(R u65 Z126 65)⟩,⟨Z991,(R Z4679 u56 56),Z991,Z991⟩,⟨(R u109 Z1924 109),Z5365,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),(R (R (R Z6536 u30 30) u92 92) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z296,Z3767,Z296,Z296⟩,⟨(R u87 Z1187 87),Z4860,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2074 u56 56),Z5501,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2785,(R (R Z6850 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z437 65),(R Z4128 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5119 u78 78),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u107 Z2239 107),Z5760,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3016 43),(R (R Z7139 u30 30) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z752,Z4332,Z752,Z752⟩,⟨Z1752,Z5216,Z1752,Z1752⟩,⟨(R Z2456 u64 64),Z6014,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3322,(R (R (R Z7425 u30 30) u88 88) u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R Z7508 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4516,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z5267,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),Z6222,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z183,Z3633,Z183,Z183⟩,⟨Z1019,Z4730,Z1019,Z1019⟩,⟨Z1979,Z5396,Z1979,Z1979⟩,⟨(R u124 Z2671 124),Z6690,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z335,Z3830,Z335,Z335⟩,⟨(R (R Z1226 u23 23) u56 56),Z4896,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2097,Z5627,Z2097,Z2097⟩,⟨Z2834,(R Z6934 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4173 u56 56) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1515 u94 94),(R Z5152 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2311 45),(R Z5785 u56 56),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3158,(R (R Z7263 u30 30) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R (R Z7600 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z923,Z4570,Z923,Z923⟩,⟨Z1862,Z5290,Z1862,Z1862⟩,⟨(R u49 Z2524 49),(R Z6304 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,Z4773,Z1076,Z1076⟩,⟨Z1996,(R Z5439 u56 56),Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z6764 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z369,Z3880,Z369,Z369⟩,⟨Z1309,(R Z5071 u78 78),Z1309,Z1309⟩,⟨Z2197,Z5711,Z2197,Z2197⟩,⟨(R u113 Z2924 113),(R Z6978 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4217,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z5174 u56 56) u78 78),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2328 109),Z5827,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),(R (R Z7337 u16 16) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3519,(R Z7673 u88 88),Z88⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4636 u56 56),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1885,Z5322,Z1885,Z1885⟩,⟨(R u113 Z2556 113),(R Z6401 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z271,Z3735,Z271,Z271⟩,⟨Z1127,Z4811,Z1127,Z1127⟩,⟨Z2050,Z5472,Z2050,Z2050⟩,⟨Z2773,Z6801,Z2773,Z2773⟩⟩,⟨⟨Z397,Z4010,Z397,Z397⟩,⟨Z1353,(R Z5092 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2219 43),Z5742,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2979,(R Z7063 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R Z693 u16 16),Z4250,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u128 Z1661 128),Z5198,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2361 109),(R Z5865 u56 56),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7377 u16 16),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3566,(R Z7763 u92 92),Z139⟩,⟨Z995,Z4690,Z995,Z995⟩,⟨Z1939,Z5371,Z1939,Z1939⟩,⟨Z2628,(R Z6558 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨(R u87 Z1191 87),(R Z4864 u56 56),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2079,Z5508,Z2079,Z2079⟩,⟨Z2804,(R (R Z6854 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z449 65),(R Z4140 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1427 12),(R (R Z5123 u56 56) u78 78),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u43 Z2244 43),(R Z5764 u56 56),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R (R Z7176 u16 16) u88 88),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨Z772,Z4350,Z772,Z772⟩,⟨Z1768,Z5236,Z1768,Z1768⟩,⟨(R u128 Z2477 128),(R (R Z6068 u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3328,(R (R (R Z7444 u30 30) u92 92) u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R (R Z7532 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4530,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),Z5271,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),(R (R Z6246 u16 16) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3641,Z190,Z190⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4753 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1984,Z5406,Z1984,Z1984⟩,⟨Z2677,Z6718,Z2677,Z2677⟩⟩,⟨⟨(R u87 Z345 87),Z3849,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1278 u27 27),Z4903,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5639 u56 56),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2871 128),Z6943,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4182 u78 78),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1572,(R Z5157 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R Z5798 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7295 u16 16) u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z7619,(R u1 Z44 1)⟩,⟨Z928,Z4582,Z928,Z928⟩,⟨Z1869,Z5301,Z1869,Z1869⟩,⟨(R u49 Z2528 49),(R (R Z6316 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3694,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,Z4779,Z1093,Z1093⟩,⟨Z2015,Z5456,Z2015,Z2015⟩,⟨(R u113 Z2726 113),(R Z6772 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3884,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1316,(R Z5077 u78 78),Z1316,Z1316⟩,⟨Z2202,Z5716,Z2202,Z2202⟩,⟨Z2946,(R (R Z7002 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z627 45),Z4228,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1613 87),(R (R Z5179 u56 56) u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2332 45),(R Z5833 u56 56),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3263 u123 123),(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3525,(R (R Z7697 u30 30) u94 94),(R u1 Z99 1)⟩,⟨(R u91 Z970 91),Z4656,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1889,Z5341,Z1889,Z1889⟩,⟨(R u49 Z2576 49),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,Z3758,Z277,Z277⟩,⟨(R (R Z1142 u88 88) u94 94),Z4836,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2056,(R Z5484 u56 56),Z2056,Z2056⟩,⟨Z2777,(R (R Z6819 u88 88) u92 92),Z2777,Z2777⟩⟩,⟨⟨(R Z403 u88 88),Z4031,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1357 u92 92),(R Z5096 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5748 u56 56),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2985 124),(R (R Z7098 u30 30) u94 94),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4272,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5202,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5966 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7401 u92 92),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3589,(R (R Z7774 u30 30) u94 94),(R u12 Z152 12)⟩,⟨Z999,Z4701,Z999,Z999⟩,⟨Z1955,Z5375,Z1955,Z1955⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6576 u30 30) u94 94),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z318,Z3800,Z318,Z318⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4872 u56 56),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2085,(R Z5604 u56 56),Z2085,Z2085⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z6889 u88 88),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4152 u78 78),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1477,(R Z5139 u78 78),Z1477,Z1477⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5769,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u45 Z3115 45),(R Z7182 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z776,Z4364,Z776,Z776⟩,⟨Z1774,Z5242,Z1774,Z1774⟩,⟨Z2483,Z6114,Z2483,Z2483⟩,⟨Z3353,(R (R Z7455 u30 30) u94 94),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7474,(R u1 Z8 1)⟩,⟨(R (R Z825 u76 76) u78 78),Z4448,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1780,Z5259,Z1780,Z1780⟩,⟨(R u49 Z2496 49),Z6178,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3614,(R (R Z7782 u30 30) u94 94),(R u12 Z161 12)⟩,⟨Z1004,Z4708,Z1004,Z1004⟩,⟨Z1965,Z5381,Z1965,Z1965⟩,⟨(R u124 Z2663 124),(R (R Z6586 u30 30) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z328,Z3817,Z328,Z328⟩,⟨Z1212,Z4881,Z1212,Z1212⟩,⟨Z2090,Z5611,Z2090,Z2090⟩,⟨Z2821,Z6913,Z2821,Z2821⟩⟩,⟨⟨Z495,(R Z4160 u78 78),Z495,Z495⟩,⟨Z1492,(R (R Z5144 u56 56) u78 78),Z1492,Z1492⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5775 u56 56),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3141 109),(R (R Z7239 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R (R Z7568 u88 88) u92 92),(R u65 Z32 65)⟩,⟨Z905,Z4548,Z905,Z905⟩,⟨Z1849,Z5278,Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,(R Z4762 u78 78),Z1042,Z1042⟩,⟨Z1989,(R Z5413 u56 56),Z1989,Z1989⟩,⟨(R u49 Z2693 49),(R Z6732 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z356,Z3873,Z356,Z356⟩,⟨Z1286,(R Z5063 u78 78),Z1286,Z1286⟩,⟨Z2155,Z5646,Z2155,Z2155⟩,⟨(R u128 Z2880 128),(R Z6961 u92 92),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4202,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5165 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2321 109),(R Z5813 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3196 128),(R (R Z7308 u16 16) u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R (R (R Z7653 u30 30) u88 88) u94 94),(R u65 Z65 65)⟩,⟨Z933,Z4600,Z933,Z933⟩,⟨Z1877,(R Z5308 u56 56),Z1877,Z1877⟩,⟨(R u113 Z2549 113),(R Z6353 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,Z3713,Z261,Z261⟩,⟨Z1101,Z4792,Z1101,Z1101⟩,⟨Z2041,Z5464,Z2041,Z2041⟩,⟨(R Z2757 u56 56),(R Z6781 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z383,Z3930,Z383,Z383⟩,⟨Z1327,(R Z5082 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2210 43),Z5726,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2965,(R (R Z7007 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u109 Z657 109),Z4234,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1618 87),(R Z5186 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2337 45),(R Z5853 u56 56),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3551,(R (R (R Z7734 u30 30) u92 92) u94 94),(R u65 Z117 65)⟩,⟨(R u91 Z982 91),Z4675,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u45 Z1905 45),(R Z5348 u56 56),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2602 113),(R Z6476 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4855 u56 56),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2067,Z5497,Z2067,Z2067⟩,⟨Z2782,(R (R (R Z6839 u30 30) u92 92) u94 94),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z5116 u78 78),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u107 Z2232 107),Z5756,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2992,(R (R (R Z7128 u30 30) u92 92) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z748 u16 16),Z4296,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,Z5209,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5990 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3317,(R (R Z7414 u30 30) u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R (R (R Z7503 u30 30) u88 88) u94 94),(R u65 Z20 65)⟩,⟨(R (R Z829 u76 76) u78 78),Z4466,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u43 Z1789 43),Z5263,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2505 49),Z6206,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z177,Z3619,(R (R Z7791 u30 30) u94 94),Z177⟩,⟨Z1008,(R Z4718 u56 56),Z1008,Z1008⟩,⟨Z1973,Z5391,Z1973,Z1973⟩,⟨Z2667,Z6614,Z2667,Z2667⟩⟩,⟨⟨(R u87 Z332 87),Z3823,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1222 u23 23),Z4892,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2094,Z5616,Z2094,Z2094⟩,⟨(R u87 Z2831 87),(R Z6927 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4167 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1510,(R Z5149 u78 78),Z1510,Z1510⟩,⟨(R u45 Z2301 45),Z5781,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3150 109),(R (R Z7258 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R Z7593 u92 92),(R u1 Z37 1)⟩,⟨Z920,Z4560,Z920,Z920⟩,⟨Z1858,Z5284,Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z6294,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1070 87),(R Z4767 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1993,Z5433,Z1993,Z1993⟩,⟨(R u113 Z2712 113),(R Z6748 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z363,Z3877,Z363,Z363⟩,⟨(R u91 Z1296 91),(R Z5067 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2178,Z5708,Z2178,Z2178⟩,⟨(R u49 Z2895 49),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4211,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5170 u78 78),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2325 109),Z5823,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3226,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R (R (R Z7657 u30 30) u88 88) u94 94),(R u65 Z69 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4624,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1882,Z5316,Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z268,Z3722,Z268,Z268⟩,⟨Z1108,Z4798,Z1108,Z1108⟩,⟨Z2047,Z5468,Z2047,Z2047⟩,⟨Z2769,(R Z6794 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z390,Z3984,Z390,Z390⟩,⟨Z1341,(R Z5087 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2216 43),Z5738,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2973 124),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4240 u56 56),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5193,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z5859 u56 56),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3300 128),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R (R (R Z7738 u30 30) u92 92) u94 94),(R u65 Z127 65)⟩,⟨Z992,(R Z4680 u56 56),Z992,Z992⟩,⟨(R u109 Z1925 109),Z5367,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),(R Z6538 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3769,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1188 87),Z4861,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2076,Z5502,Z2076,Z2076⟩,⟨Z2786,(R (R Z6851 u30 30) u94 94),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),(R Z4130 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z5120 u78 78),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5761,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7141 u30 30) u94 94),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z755,Z4336,Z755,Z755⟩,⟨Z1754,Z5217,Z1754,Z1754⟩,⟨(R Z2457 u16 16),Z6018,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3323,(R Z7428 u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R (R (R Z7522 u30 30) u92 92) u94 94),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4520,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z5268,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R Z6234 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z186,Z3635,Z186,Z186⟩,⟨Z1025,Z4732,Z1025,Z1025⟩,⟨Z1981,(R Z5399 u56 56),Z1981,Z1981⟩,⟨(R u124 Z2672 124),Z6713,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3842,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1227 u56 56),Z4897,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2099,(R Z5628 u56 56),Z2099,Z2099⟩,⟨Z2867,(R (R Z6937 u30 30) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z512,(R (R Z4174 u56 56) u78 78),Z512,Z512⟩,⟨(R Z1516 u94 94),(R (R Z5153 u56 56) u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2312 45),Z5788,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3163,Z7279,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R (R Z7601 u30 30) u94 94),(R u1 Z41 1)⟩,⟨Z924,Z4572,Z924,Z924⟩,⟨Z1863,Z5296,Z1863,Z1863⟩,⟨(R u49 Z2525 49),(R Z6310 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3689,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1077,Z4774,Z1077,Z1077⟩,⟨Z2006,Z5441,Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨Z1310,(R Z5072 u78 78),Z1310,Z1310⟩,⟨Z2198,Z5712,Z2198,Z2198⟩,⟨(R u113 Z2928 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z618,Z4219,Z618,Z618⟩,⟨(R u91 Z1610 91),(R Z5176 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨Z2329,(R Z5828 u56 56),Z2329,Z2329⟩,⟨(R Z3236 u64 64),(R (R Z7338 u16 16) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,(R Z7674 u88 88),(R u1 Z89 1)⟩,⟨(R u91 (R u87 Z967 87) 91),Z4644,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1886,(R Z5323 u56 56),Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R (R Z6414 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z272,Z3739,Z272,Z272⟩,⟨Z1128,Z4828,Z1128,Z1128⟩,⟨Z2051,Z5476,Z2051,Z2051⟩,⟨Z2774,Z6802,Z2774,Z2774⟩⟩,⟨⟨(R Z400 u88 88),Z4012,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5093 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2221 43),(R Z5743 u56 56),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2982,(R Z7064 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4252,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5199,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u109 Z2363 109),Z5868,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3304 128),(R Z7383 u16 16),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨Z141,Z3570,(R (R Z7769 u30 30) u94 94),Z141⟩,⟨Z996,Z4692,Z996,Z996⟩,⟨Z1943,Z5372,Z1943,Z1943⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6569 u30 30) u94 94),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z307,Z3794,Z307,Z307⟩,⟨(R u87 Z1192 87),Z4866,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2081,Z5598,Z2081,Z2081⟩,⟨(R (R Z2809 u23 23) u56 56),Z6878,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z455,(R Z4146 u78 78),Z455,Z455⟩,⟨(R u12 Z1430 12),(R Z5125 u78 78),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5766,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3105,(R (R Z7178 u16 16) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z773,Z4352,Z773,Z773⟩,⟨Z1769,Z5237,Z1769,Z1769⟩,⟨(R u128 Z2478 128),Z6102,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3339,(R Z7448 u92 92),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R (R Z7534 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4532,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z5272,Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R (R Z6254 u16 16) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3653,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1038 u88 88),(R Z4755 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1985,Z5407,Z1985,Z1985⟩,⟨Z2681,(R Z6719 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z346 87),Z3854,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1280 u27 27),(R Z5057 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5641,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,(R Z6947 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z551 107),(R Z4184 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R Z5160 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z5806,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u30 30),(R (R Z7297 u16 16) u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R (R (R Z7634 u30 30) u88 88) u94 94),(R u1 Z45 1)⟩,⟨Z929,Z4584,Z929,Z929⟩,⟨Z1870,Z5302,Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z6318,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3696,Z244,Z244⟩,⟨Z1095,(R Z4780 u56 56),Z1095,Z1095⟩,⟨Z2017,Z5458,Z2017,Z2017⟩,⟨Z2731,(R Z6773 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z378 u16 16),Z3885,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1317,(R Z5078 u78 78),Z1317,Z1317⟩,⟨Z2203,Z5719,Z2203,Z2203⟩,⟨Z2952,(R (R Z7003 u30 30) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u45 Z628 45),Z4229,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1614,(R Z5181 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2333 45),(R Z5834 u56 56),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7354 u16 16) u92 92),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,(R (R Z7701 u30 30) u94 94),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),(R Z4660 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1890,Z5342,Z1890,Z1890⟩,⟨(R u49 Z2579 49),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3759,Z283,Z283⟩,⟨(R (R Z1143 u88 88) u94 94),Z4837,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2058,Z5487,Z2058,Z2058⟩,⟨Z2778,(R (R (R Z6820 u30 30) u88 88) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z404 u88 88),Z4032,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5097 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2225 43),(R Z5749 u56 56),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2986 124),Z7103,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z724,Z4274,Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5203,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5970,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7402 u30 30) u94 94),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3591,(R (R Z7776 u30 30) u94 94),(R u12 Z156 12)⟩,⟨Z1000,Z4702,Z1000,Z1000⟩,⟨Z1956,Z5376,Z1956,Z1956⟩,⟨(R u124 Z2659 124),(R (R Z6578 u30 30) u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z321 u23 23),Z3810,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4875,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2086,Z5606,Z2086,Z2086⟩,⟨Z2816,(R (R Z6892 u30 30) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u12 Z471 12),(R Z4153 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1483,(R Z5140 u78 78),Z1483,Z1483⟩,⟨(R u107 Z2269 107),(R Z5770 u56 56),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3121 45),(R (R Z7193 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z811,Z4368,Z811,Z811⟩,⟨Z1775,(R Z5243 u56 56),Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R Z6130 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,(R (R Z7456 u30 30) u94 94),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3378,Z7475,(R u1 Z9 1)⟩,⟨(R (R Z826 u76 76) u78 78),Z4450,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1781,Z5260,Z1781,Z1781⟩,⟨(R u49 Z2497 49),(R Z6194 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z164,Z3615,(R (R Z7783 u30 30) u94 94),Z164⟩,⟨Z1005,(R Z4714 u56 56),Z1005,Z1005⟩,⟨Z1967,Z5382,Z1967,Z1967⟩,⟨Z2664,(R (R Z6588 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u87 Z329 87),Z3818,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1213,(R Z4885 u56 56),Z1213,Z1213⟩,⟨Z2091,Z5612,Z2091,Z2091⟩,⟨(R u87 Z2822 87),(R (R Z6920 u16 16) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z505,(R Z4164 u78 78),Z505,Z505⟩,⟨Z1506,(R Z5146 u78 78),Z1506,Z1506⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5777,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3143 109),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R (R (R Z7569 u30 30) u88 88) u94 94),(R u65 Z34 65)⟩,⟨Z906,Z4552,Z906,Z906⟩,⟨Z1850,Z5280,Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R Z6270 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3675,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1063 u23 23),(R Z4763 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1990,(R Z5414 u56 56),Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R Z6736 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z357,Z3874,Z357,Z357⟩,⟨Z1287,(R Z5064 u78 78),Z1287,Z1287⟩,⟨Z2175,(R Z5648 u56 56),Z2175,Z2175⟩,⟨(R u128 Z2883 128),(R (R Z6962 u30 30) u94 94),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4204,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u91 Z1599 91),(R Z5166 u78 78),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2322 109),Z5816,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3198 128),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R (R (R Z7654 u30 30) u88 88) u94 94),(R u65 Z66 65)⟩,⟨Z934,Z4604,Z934,Z934⟩,⟨Z1878,(R Z5309 u56 56),Z1878,Z1878⟩,⟨(R u113 Z2550 113),(R Z6356 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z262,Z3715,Z262,Z262⟩,⟨Z1102,Z4794,Z1102,Z1102⟩,⟨Z2043,Z5465,Z2043,Z2043⟩,⟨Z2763,(R Z6783 u92 92),Z2763,Z2763⟩⟩,⟨⟨Z384,(R Z3980 u78 78),Z384,Z384⟩,⟨(R Z1328 u30 30),(R Z5083 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2212 43),(R Z5728 u56 56),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2968 u60 60),Z7023,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 Z659 109),Z4235,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,(R (R Z5188 u56 56) u78 78),Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z5855,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,(R (R (R Z7735 u30 30) u92 92) u94 94),(R u65 Z118 65)⟩,⟨Z989,Z4676,Z989,Z989⟩,⟨Z1913,Z5351,Z1913,Z1913⟩,⟨(R u113 Z2604 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3764,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1185 87),Z4857,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2072 u56 56),Z5498,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2783,(R Z6843 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z417 1),(R Z4124 u78 78),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z5117 u78 78),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u107 Z2234 107),(R Z5757 u56 56),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2997,(R Z7133 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R Z749 u16 16),Z4312,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1743,Z5212,Z1743,Z1743⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5994 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3318,Z7419,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R Z7506 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4468,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1792 43),(R Z5264 u56 56),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2506 113),Z6214,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z179,Z3620,(R (R Z7792 u30 30) u94 94),Z179⟩,⟨Z1009,(R Z4719 u56 56),Z1009,Z1009⟩,⟨Z1975,Z5392,Z1975,Z1975⟩,⟨(R u124 Z2668 124),Z6618,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z333,Z3824,Z333,Z333⟩,⟨(R (R Z1223 u23 23) u56 56),Z4893,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2095,Z5617,Z2095,Z2095⟩,⟨(R u87 Z2832 87),Z6932,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4168 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1513 u94 94),(R Z5150 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2309 45),Z5782,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3151 109),(R (R Z7259 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R (R Z7598 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z921,Z4564,Z921,Z921⟩,⟨Z1859,Z5286,Z1859,Z1859⟩,⟨Z2522,Z6296,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3683,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1071 87),Z4768,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1994,Z5435,Z1994,Z1994⟩,⟨(R u113 Z2713 113),(R Z6752 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z365,Z3878,Z365,Z365⟩,⟨Z1305,(R Z5068 u78 78),Z1305,Z1305⟩,⟨Z2195,Z5709,Z2195,Z2195⟩,⟨(R u49 Z2902 49),(R Z6975 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4212,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u91 Z1604 91),(R Z5171 u78 78),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2326 109),(R Z5824 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R (R (R Z7658 u30 30) u88 88) u94 94),(R u65 Z70 65)⟩,⟨(R Z959 u23 23),Z4625,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1883,Z5317,Z1883,Z1883⟩,⟨(R u113 Z2554 113),Z6370,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z269,Z3724,Z269,Z269⟩,⟨Z1111,Z4803,Z1111,Z1111⟩,⟨Z2048,(R Z5469 u56 56),Z2048,Z2048⟩,⟨Z2770,(R Z6796 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z392,Z4000,Z392,Z392⟩,⟨Z1342,(R Z5089 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2217 43),(R Z5739 u56 56),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2975 124),(R Z7061 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4246,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5195,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),Z5862,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,(R (R (R Z7739 u30 30) u92 92) u94 94),(R u65 Z128 65)⟩,⟨Z993,Z4686,Z993,Z993⟩,⟨(R u109 Z1931 109),Z5368,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),(R Z6550 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3773,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1189 87),Z4862,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2077,(R Z5504 u56 56),Z2077,Z2077⟩,⟨Z2787,(R (R Z6852 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z443 65),(R Z4132 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1424,(R Z5121 u78 78),Z1424,Z1424⟩,⟨Z2242,Z5762,Z2242,Z2242⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7154,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z758,Z4344,Z758,Z758⟩,⟨Z1755,(R Z5218 u56 56),Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6040 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3324,(R Z7429 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R Z7526 u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4524,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z5269,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),(R Z6238 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3637,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1031,(R Z4751 u78 78),Z1031,Z1031⟩,⟨Z1982,Z5403,Z1982,Z1982⟩,⟨Z2673,(R Z6715 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z340 87),Z3845,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1254,(R Z4899 u56 56),Z1254,Z1254⟩,⟨Z2100,Z5631,Z2100,Z2100⟩,⟨(R u128 Z2868 128),Z6940,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R Z4175 u56 56) u78 78),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R Z1517 u94 94),(R Z5155 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2313 109),(R Z5792 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3179 u64 64),Z7287,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R (R Z7603 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z926,(R Z4574 u56 56),Z926,Z926⟩,⟨Z1866,Z5298,Z1866,Z1866⟩,⟨(R u49 Z2526 49),(R Z6312 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1082 87),Z4775,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2008,Z5442,Z2008,Z2008⟩,⟨(R u113 Z2720 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3882,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1311,(R Z5073 u78 78),Z1311,Z1311⟩,⟨Z2200,(R Z5713 u56 56),Z2200,Z2200⟩,⟨(R u113 Z2937 113),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z622 45),Z4220,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u91 Z1611 91),(R Z5177 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2330 45),Z5830,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3241 128),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,(R Z7682 u88 88),(R u1 Z91 1)⟩,⟨(R u87 Z968 87),Z4648,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1887,Z5325,Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R (R Z6416 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z273,Z3741,Z273,Z273⟩,⟨Z1131,Z4833,Z1131,Z1131⟩,⟨Z2053,Z5482,Z2053,Z2053⟩,⟨Z2775,(R (R Z6809 u30 30) u94 94),Z2775,Z2775⟩⟩,⟨⟨Z401,Z4024,Z401,Z401⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5094 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),Z5745,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2983 124),(R (R Z7073 u30 30) u94 94),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4254,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1678,Z5200,Z1678,Z1678⟩,⟨(R Z2381 u78 78),(R Z5871 u56 56),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 Z3305 128),(R Z7386 u16 16),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3581,(R (R Z7770 u30 30) u94 94),(R u12 Z146 12)⟩,⟨Z997,(R Z4694 u56 56),Z997,Z997⟩,⟨Z1949,Z5373,Z1949,Z1949⟩,⟨(R Z2651 u56 56),(R (R Z6570 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z309,Z3795,Z309,Z309⟩,⟨(R u87 Z1193 87),Z4867,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2082,Z5602,Z2082,Z2082⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6885 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z459,(R Z4148 u78 78),Z459,Z459⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5126 u78 78),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u43 Z2247 43),Z5767,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3108 45),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z774,(R Z4356 u56 56),Z774,Z774⟩,⟨Z1770,Z5240,Z1770,Z1770⟩,⟨Z2479,(R Z6106 u16 16),Z2479,Z2479⟩,⟨Z3351,(R (R Z7453 u30 30) u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3437,(R (R Z7535 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z883,Z4536,Z883,Z883⟩,⟨Z1837,(R Z5273 u56 56),Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R (R Z6256 u16 16) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3654,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1039 u92 92),(R Z4757 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1986,(R Z5408 u56 56),Z1986,Z1986⟩,⟨(R u49 Z2682 49),(R Z6721 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z348,Z3861,Z348,Z348⟩,⟨(R u91 Z1281 91),(R Z5058 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5642,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2874 128),(R (R Z6950 u30 30) u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4188 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1576,(R (R Z5161 u56 56) u78 78),Z1576,Z1576⟩,⟨(R u109 Z2317 109),(R Z5807 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3185 128),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),(R u65 Z62 65)⟩,⟨Z930,Z4588,Z930,Z930⟩,⟨Z1873,(R Z5303 u56 56),Z1873,Z1873⟩,⟨(R u49 Z2530 49),Z6322,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3707,Z247,Z247⟩,⟨Z1096,Z4782,Z1096,Z1096⟩,⟨Z2018,Z5459,Z2018,Z2018⟩,⟨Z2734,(R Z6774 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),Z3886,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1321,(R Z5079 u78 78),Z1321,Z1321⟩,⟨Z2204,Z5720,Z2204,Z2204⟩,⟨Z2953,(R (R Z7004 u30 30) u94 94),Z2953,Z2953⟩⟩,⟨⟨(R u45 Z631 45),Z4231,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5182 u78 78),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2334 45),Z5837,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3292 128),(R (R Z7355 u16 16) u92 92),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,(R (R Z7702 u30 30) u94 94),(R u1 Z101 1)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4668,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u45 Z1892 45),Z5344,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2586 49),(R Z6466 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨(R Z1144 u88 88),Z4849,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2060,Z5492,Z2060,Z2060⟩,⟨Z2779,(R Z6824 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z405 u88 88),(R Z4034 u56 56),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u91 Z1397 91),(R (R Z5098 u56 56) u78 78),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2226 107),Z5752,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2987 124),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z738,Z4276,Z738,Z738⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5204 u56 56),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5974,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7405,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3595,(R (R Z7777 u30 30) u94 94),(R u12 Z158 12)⟩,⟨Z1001,Z4703,Z1001,Z1001⟩,⟨Z1959,Z5377,Z1959,Z1959⟩,⟨Z2660,(R (R Z6580 u30 30) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R Z323 u23 23),Z3811,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4876,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2087,Z5607,Z2087,Z2087⟩,⟨(R u87 Z2817 87),Z6895,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4155 u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1489 u30 30),(R Z5141 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2270 107),Z5772,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3134 109),Z7211,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z812,Z4430,Z812,Z812⟩,⟨Z1776,Z5245,Z1776,Z1776⟩,⟨(R u49 Z2491 49),(R (R Z6134 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,(R (R Z7457 u30 30) u94 94),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37626 ok37626)
