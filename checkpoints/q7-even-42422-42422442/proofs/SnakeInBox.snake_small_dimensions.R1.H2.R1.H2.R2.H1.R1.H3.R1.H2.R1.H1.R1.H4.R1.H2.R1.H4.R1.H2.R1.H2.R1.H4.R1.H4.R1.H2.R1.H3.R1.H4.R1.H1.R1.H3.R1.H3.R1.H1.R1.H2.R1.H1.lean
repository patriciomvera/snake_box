import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 8707709980683172020280) (lf 57349)) (node (lf 25841543503883) (lf 102265185058846) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912455598217) (lf 1098994318964588586) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 7231970431693979353102) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122371432581) (lf 3482023) (lf 8707908142365311565886) (lf 84122371432581)) (node (lf 32439284424723) (lf 113261241024556) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523155985) (lf 1062924286097981448) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084186217) (lf 6567788577942053109796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 1080976073842098252) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 113262583201856) (lf 103916399648923) (lf 103916399648923)) (node (lf 1630359) (lf 8560145008904202862600) (lf 1630359) (lf 1630359)) (node (lf 15638143161) (lf 8707908128071660404772) (lf 15638143161) (lf 15638143161))) (node (node (lf 14765211796) (lf 131951059927056) (lf 14765211796) (lf 14765211796)) (node (lf 4362592313) (lf 116011093688332) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 855785088431357964) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 7010591503803715354666) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3457353) (lf 8560226100085774745656) (lf 1597587)) (node (lf 24741897609229) (lf 116558836432926) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 950373882933149752) (lf 15772278987) (lf 15772278987)) (node (lf 110016824868412175078228012) (lf 6272631656766815633428) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476885643) (lf 3408255) (lf 9003056057440805912656) (lf 11476885643)) (node (lf 7852154901) (lf 105561438289966) (lf 7852154901) (lf 7852154901)) (node (lf 132505178595473) (lf 7674584199774221926408) (lf 132505178595473) (lf 132505178595473)) (node (lf 17248952559) (lf 7674611236765148987428) (lf 17248952559) (lf 17248952559))) (node (node (lf 14295408773) (lf 684626311821590544) (lf 14295408773) (lf 14295408773)) (node (lf 4362575931) (lf 116561655005256) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 9445831918823750402056) (lf 1007691) (lf 1007691)) (node (lf 1144052310303654074) (lf 6936777503711955402790) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 2080579601) (lf 94568200896536) (lf 2080579601) (lf 2080579601)) (node (lf 1153027620231151800) (lf 1153037512614084622) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 936853181466918924) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 8781505956480817807402) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 8560145037491505184828) (lf 13221666949)) (node (lf 15906218149) (lf 139646432886824) (lf 15906218149) (lf 15906218149)) (node (lf 121510062301381) (lf 1153037515701092412) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 6789167512429386874900) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81605370651179753903570950) (lf 13087522846) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34638307680295) (lf 864793387331960886) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 6789167505832317108232) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 6936804524210208047140) (lf 16846315699) (lf 16846315699))) (node (node (lf 3825410057) (lf 954842291477217296) (lf 3825410057) (lf 3825410057)) (node (lf 35738356244527) (lf 14228095060) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056395) (lf 846766893925957644) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186634616894) (lf 9445561719338782097446) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88255274378863047984037892) (lf 7822320290746845429784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 950363985986175012) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 6125057700878335901710) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 7674674294856513683506) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 8707908141265799938108) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 1080976068271767592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644899552838074382) (lf 1071972723750453328) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 9445561709443177447444) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187857) (lf 102265520603190) (lf 1187857) (lf 1187857)) (node (lf 12953526425) (lf 864793391358541882) (lf 12953526425) (lf 12953526425)) (node (lf 729111) (lf 7674674271766769500168) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 9445579732637779984420) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 7379535378184181071888) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 950373879711924232) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826975) (lf 828755793682972684) (lf 1826975) (lf 1826975)) (node (lf 70927023841393) (lf 9445615762534310641702) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 126455045701766) (lf 10603528222) (lf 126455045701766) (lf 126455045701766)) (node (lf 1646665) (lf 1004407181648838694) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 9445480641351349747726) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506479) (lf 9445588747533616136242) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 7231979461982978293816) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 7600923336363444011038) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 1004403883919212594) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 8781496933888400261134) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 9445795919713545322558) (lf 7379382255801213173892)) (node (lf 133052920774802) (lf 139649520484396) (lf 133052920774802) (lf 133052920774802)) (node (lf 62127843418185) (lf 7010402333927667777544) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225898279995991999184976) (lf 7231871364596804927524) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 116561118134336) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 8707745983091911983112) (lf 5973385289) (lf 5973385289)) (node (lf 1108019664322756792) (lf 8781713118765142343716) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14765490324) (lf 86871619387416) (lf 14765490324) (lf 14765490324)) (node (lf 8657575997) (lf 116011630624780) (lf 8657575997) (lf 8657575997)) (node (lf 1876069) (lf 1062950674377408524) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8707691958588081111082) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 9445669815625443835960) (lf 2483101701)) (node (lf 59926403964941) (lf 1080950780309930014) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 1099000916973879352) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 7010501419716539875348) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 9445804936808404729936) (lf 9887652990688889487364)) (node (lf 3825508373) (lf 1144024264971190318) (lf 3825508373) (lf 3825508373)) (node (lf 132505178546321) (lf 9002749773083725561864) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175177961) (lf 9002776810074652622884) (lf 16175177961) (lf 16175177961))) (node (node (lf 3691192343) (lf 83572547584016) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860077) (lf 113263388508236) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827037) (lf 1062927584632881164) (lf 1827037) (lf 1827037)) (node (lf 70926889492541) (lf 8560090982201348735014) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1297071879068254224) (lf 10200924184) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1663171) (lf 1062972117538930708) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1153029265336860684) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 8707800044979138199594) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 9445588753031174275132) (lf 1006706695)) (node (lf 34637770743847) (lf 900825483422728232) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132676) (lf 1062972120357503038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291535) (lf 6936777493816350752788) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 87420906365067) (lf 131954482479144) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407757334) (lf 12885426230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 8560054936911655288840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566565) (lf 8560118002699601379364) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715094462613) (lf 1143993478645350416) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356211743) (lf 17046683772) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 1044925280483049484) (lf 1810525) (lf 1810525)) (node (lf 141304358985967) (lf 8560136018197622521894) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125355399856260) (lf 8855355973274968883224) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412634141899923931268) (lf 950373881590972452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 6936714440123032567822) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 9445561725935851864114) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3195245) (lf 8781713131959281877052) (lf 40133852274697)) (node (lf 16174817425) (lf 14227767336) (lf 16174817425) (lf 16174817425)) (node (lf 131405666967695) (lf 1099008066416705644) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374758) (lf 9445579723841686962196) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1140973577) (lf 12483584058) (lf 1140973577) (lf 1140973577)) (node (lf 34638710399019) (lf 113262180548666) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777875) (lf 9002839845076273135624) (lf 1777875) (lf 1777875)) (node (lf 16577896633) (lf 8707718976887310499876) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302683) (lf 7379562399781945344016) (lf 1302683) (lf 1302683)) (node (lf 140200686117051) (lf 1062965519663857672) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892581) (lf 1044928579017981964) (lf 1892581) (lf 1892581)) (node (lf 17249067249) (lf 9445777892120896274470) (lf 17249067249) (lf 17249067249))) (node (node (lf 31338833174537) (lf 837756396002197534) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 950357389318963242) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 6789203537927871021070) (lf 15638241481) (lf 15638241481)) (node (lf 3424565) (lf 9002947954557074407474) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 8781505964177399201848) (lf 1597573)) (node (lf 129204227498123) (lf 9371810767442782191646) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262138234951729288) (lf 1062972119552196658) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930661) (lf 9445588727742406836238) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900803498022609028) (lf 3391869) (lf 8707800059272789360708) (lf 900803498022609028)) (node (lf 3825623077) (lf 139646432886830) (lf 3825623077) (lf 3825623077)) (node (lf 101553901283135817486237712) (lf 9445399573259522048008) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577380161132323209296) (lf 8781397866791225835556) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 139650862661696) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777877) (lf 8781587002582412951560) (lf 1777877) (lf 1777877)) (node (lf 8523849851) (lf 9445804912619148918820) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421577519247) (lf 864774695634141208) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575613) (lf 129757338238988) (lf 12953575613) (lf 12953575613)) (node (lf 7047258149) (lf 855787287454646284) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 7010609518202224869418) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 8781713129760258621496) (lf 4630618117)) (node (lf 59927477723149) (lf 113254932529192) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928820162629) (lf 950373883201585212) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 8781388850795878055956) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9887797121270128132100) (lf 10939924496) (lf 9445831971600308535400) (lf 9887797121270128132100)) (node (lf 7852236837) (lf 113258019799086) (lf 7852236837) (lf 7852236837)) (node (lf 1080978823360086160) (lf 6789149491433807593480) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175145169) (lf 7010564478907416199204) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671562903) (lf 86871082516496) (lf 10671562903) (lf 10671562903)) (node (lf 8389107757) (lf 139651667968076) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 882786895388639244) (lf 1810587) (lf 1810587)) (node (lf 114852675792889672658419772) (lf 6936804525309719674918) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 352291) (lf 918817891968008216) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 950352990869733412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1153049056546455564) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 8781713122063677227050) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 8781532987974186729532) (lf 9597689991)) (node (lf 61027123585067) (lf 105561438289960) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062970472097464516) (lf 950373883738456132) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110621361578709332567834670) (lf 9002812830075578630164) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 113810124972175) (lf 11543273516) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655833) (lf 13690830902) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 7010564463514253410312) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416615636) (lf 9445561718239270469668) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 119309428007061) (lf 864770297587679248) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823350956063) (lf 1004392885984198664) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 1153011673150554124) (lf 14832804045) (lf 14832804045)) (node (lf 140204578824383) (lf 9445579733737291612198) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 30239724199943) (lf 131951596797976) (lf 30239724199943) (lf 30239724199943)) (node (lf 5302198343) (lf 1062972118612672548) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 8707601871202370748430) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 8781496953679609561138) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 9445831947411052724284) (lf 79791760533807327459983364)) (node (lf 131954281644176) (lf 139646433460264) (lf 131954281644176) (lf 131954281644176)) (node (lf 8781650092566125297862) (lf 1153055659186454644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 8707800032884510294036) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44531361882121) (lf 12885426211) (lf 44531361882121) (lf 44531361882121)) (node (lf 94902964506261946789871642) (lf 139650460008506) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777815) (lf 7674692286165279014920) (lf 1777815) (lf 1777815)) (node (lf 17248985321) (lf 7674728330355460833316) (lf 17248985321) (lf 17248985321))) (node (node (lf 10671579283) (lf 7527172381168909221904) (lf 10671579283) (lf 10671579283)) (node (lf 139650863194298) (lf 122605478772748) (lf 139650863194298) (lf 139650863194298)) (node (lf 1876131) (lf 1153014971685486604) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 9445831935316424818726) (lf 3162371) (lf 3162371))) (node (node (lf 57728185999397) (lf 10603577374) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 1004407181917274154) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 9445534684546878291982) (lf 7449976939) (lf 7449976939)) (node (lf 3408183) (lf 9003074055346641010738) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 8560172056890246201400) (lf 1597575)) (node (lf 8633913990596238000266) (lf 8855355976573503766558) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 1153044112099770418) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429645) (lf 9445777878926756741134) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2885804043) (lf 3506557) (lf 9445795923012080205892) (lf 2885804043)) (node (lf 4094058517) (lf 918839882200645678) (lf 4094058517) (lf 4094058517)) (node (lf 132505178595533) (lf 6789140484234552836104) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194349) (lf 6789167521225479897124) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295408787) (lf 17046986878) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150619963546) (lf 8855355999663247949896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777817) (lf 9445777875628221857800) (lf 1777817) (lf 1777817)) (node (lf 17114816747) (lf 7231889380094826070054) (lf 17114816747) (lf 17114816747))) (node (node (lf 999903581552459926) (lf 83571205537816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559225) (lf 1004396184921784334) (lf 12953559225) (lf 12953559225)) (node (lf 7852564549) (lf 1062952873400696844) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 8707709972986590625834) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 9445804923614265196600) (lf 10000343173)) (node (lf 15906218155) (lf 139646432821288) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947140) (lf 1062972120223285308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 6936723450620822208532) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43432789811215) (lf 10939990040) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966112276) (lf 17046683694) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1745107) (lf 8560036922513145774088) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 8707664933691781955620) (lf 16577896691) (lf 16577896691))) (node (node (lf 711652314142883974) (lf 837748699420753936) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559213) (lf 139651802185806) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 747687700647411724) (lf 1826971) (lf 1826971)) (node (lf 114852675792886373586534460) (lf 8560118003799113007142) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1466531) (lf 7379535382582227583000) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 950360687451242532) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 1153052355081388044) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 9445831937515448074282) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 8707800054874742849596) (lf 10134610055)) (node (lf 61026049777679) (lf 954873077803057192) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 1153037516237963332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 7674674278363839266836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927820697673220230) (lf 13086670894) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362543145) (lf 16107044918) (lf 4362543145) (lf 4362543145)) (node (lf 9003002018649834406036) (lf 9445534681248343408648) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 8560136017098110894116) (lf 7986798647) (lf 7986798647))) (node (node (lf 972878684850667668) (lf 79173159075856) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576082975) (lf 1004406080123928584) (lf 34638576082975) (lf 34638576082975)) (node (lf 1040479) (lf 1044926379994693644) (lf 1040479) (lf 1040479)) (node (lf 9445881521099197104318) (lf 8781505954281794551846) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11208507526) (lf 86864505929758) (lf 11208507526) (lf 11208507526)) (node (lf 13490512007) (lf 1153044111160246308) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 7010510423617259749390) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359023) (lf 7674701316454277955634) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605869320014209028) (lf 3342703) (lf 9445615775728450175038) (lf 79791760605869320014209028)) (node (lf 3959873587) (lf 105564659515436) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092016033906830) (lf 828737101985054728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 9003074038853966594068) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059465) (lf 13423108168) (lf 114908697059465) (lf 114908697059465)) (node (lf 105016045559987) (lf 112163071557696) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827015) (lf 9002857859474782650376) (lf 1827015) (lf 1827015)) (node (lf 16443449529) (lf 8560226089090658467876) (lf 16443449529) (lf 16443449529))) (node (node (lf 12550627467) (lf 112159850332176) (lf 12550627467) (lf 12550627467)) (node (lf 139650796044446) (lf 116009885581324) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892515) (lf 1062947375842476044) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 8781451913285289263146) (lf 3252619) (lf 3252619))) (node (node (lf 10920940896786378440740) (lf 864777994169139230) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 110514274869385) (lf 1062965521945559082) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 8707691943194918322190) (lf 16846266603) (lf 16846266603)) (node (lf 3359035) (lf 7010609525898806263864) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8781496956978144444472) (lf 90117)) (node (lf 32438747488267) (lf 8855274911780210950174) (lf 32438747488267) (lf 32438747488267)) (node (lf 128107668906181) (lf 1153037514493132842) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 7674692289463813898254) (lf 16040943787) (lf 16040943787))) (node (node (lf 110510650499205) (lf 3506545) (lf 9003056047545201262654) (lf 110510650499205)) (node (lf 133603213598867) (lf 116559775957036) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434569) (lf 1152996279987568648) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 6789149506826970382372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 112163273277516) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 8855365002464456196160) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023575) (lf 9002866866674037407752) (lf 2023575) (lf 2023575)) (node (lf 1153056760913527000) (lf 8781695104366632828964) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 120958896783508) (lf 9664692240) (lf 120958896783508) (lf 120958896783508)) (node (lf 70922862583865) (lf 122608163454988) (lf 70922862583865) (lf 70922862583865)) (node (lf 1990819) (lf 882806686598234124) (lf 1990819) (lf 1990819)) (node (lf 3358983) (lf 7231952432688632627242) (lf 3358983) (lf 3358983)))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 8707800052675719594040) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 131951999451166) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 1062965522885083192) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873101) (lf 6567779561946705330196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624500363) (lf 3441023) (lf 9445777915210640457808) (lf 13624500363)) (node (lf 4094107685) (lf 1144019866924613678) (lf 4094107685) (lf 4094107685)) (node (lf 132505178579145) (lf 8560027915313891016712) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 8560054952304818077732) (lf 16175194321) (lf 16175194321))) (node (node (lf 954846693886673028) (lf 6862873421732043227152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723839311931) (lf 131954818023496) (lf 68723839311931) (lf 68723839311931)) (node (lf 614427) (lf 738668406630367244) (lf 614427) (lf 614427)) (node (lf 70926889607229) (lf 7010564480006927826982) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 4362330137) (lf 83566507966488) (lf 4362330137) (lf 4362330137)) (node (lf 565315) (lf 950349691261059092) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1062953972912341004) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 9445588743135569625130) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 8707718990081450033212) (lf 13221798021)) (node (lf 15906349229) (lf 864793387331960872) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323589) (lf 1153044112770859068) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856700463) (lf 9002776801278559600660) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81605370723237347941498886) (lf 1144021518340046878) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93694038668630720082395158) (lf 12482723894) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 6936741458422261956616) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 7010591500505180471332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972893705) (lf 9664004112) (lf 5972893705) (lf 5972893705)) (node (lf 35738356244511) (lf 139652204838996) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 855774093314916364) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186097745982) (lf 7010609516003201613862) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 94569074278532) (lf 109961363914776) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111747289221) (lf 1004407181514620964) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 6272631653468280750094) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 8707691962986127622194) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 8781695117560772362300) (lf 7305658333200028598407)) (node (lf 12953428113) (lf 112158508154920) (lf 12953428113) (lf 12953428113)) (node (lf 131405666967755) (lf 1153037517043269712) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 7010609506107596963860) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 1335350) (lf 9346855575561) (lf 9346855575561)) (node (lf 12886417560) (lf 9371810782835944980538) (lf 12886417560) (lf 12886417560)) (node (lf 974919) (lf 8560117987306438590472) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 7231979450987862016036) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595987) (lf 102264245534736) (lf 2080595987) (lf 2080595987)) (node (lf 69823216672799) (lf 1004417075240370184) (lf 69823216672799) (lf 69823216672799)) (node (lf 843877) (lf 846770192460890124) (lf 843877) (lf 843877)) (node (lf 70927023841345) (lf 8560226090190170095654) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 31338833174565) (lf 1144001175226744862) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 950373881725190182) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 6789167509130851991566) (lf 15638257865) (lf 15638257865)) (node (lf 3522863) (lf 9445615769131380408370) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 7674701319752812838968) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 105563719991326) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769540) (lf 1004406082942500914) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 9002857862773317533710) (lf 1941613) (lf 1941613))) (node (node (lf 900799099506311300) (lf 3187075) (lf 9445804926912800079934) (lf 900799099506311300)) (node (lf 1089973376418857106) (lf 102258474139694) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535388905489) (lf 7674485120582419595272) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577380161132323242088) (lf 7674593222366639472676) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 954868682440998976) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385241) (lf 9445615746041636225032) (lf 5973385241) (lf 5973385241)) (node (lf 1153056760108089528) (lf 9003074047650059616292) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1302559) (lf 83565971046424) (lf 1302559) (lf 1302559)) (node (lf 8657575993) (lf 116012436029452) (lf 8657575993) (lf 8657575993)) (node (lf 7315726437) (lf 1071957873766367244) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 8781478934883053535274) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 8707908139066776682552) (lf 4630585349)) (node (lf 33538124849165) (lf 11543085096) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 1153037515432656952) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 7231862348601457147924) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887797105876965343236) (lf 1335363) (lf 9445831958406169002064) (lf 9887797105876965343236)) (node (lf 7852204069) (lf 13690830894) (lf 7852204069) (lf 7852204069)) (node (lf 1080978823360118984) (lf 9445471630853560107016) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17248952557) (lf 9445498667844487168036) (lf 17248952557) (lf 17248952557))) (node (node (lf 3691241495) (lf 9371630615761105649680) (lf 3691241495) (lf 3691241495)) (node (lf 4362575917) (lf 116561923440716) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1152999578522468364) (lf 1810643) (lf 1810643)) (node (lf 70926889361469) (lf 8707664934791293583398) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1335331) (lf 83571205586968) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1153044110086504468) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1062963868517138444) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 9445669807928862441514) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 7674728343549600366652) (lf 2617319431)) (node (lf 25841409253391) (lf 918839882200645672) (lf 25841409253391) (lf 25841409253391)) (node (lf 990906280989769924) (lf 1071979319612260414) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 61029808201775) (lf 7010564470111323176980) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 113809185431691) (lf 918841537910636588) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 105561438289974) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 9445498652451324379144) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 8707691955289546227748) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462601) (lf 94567664025616) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956087) (lf 1144046255204171888) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 1062939679260966924) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985919) (lf 8707709970787567370278) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1026915284114751620) (lf 9371864807339775852568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 1004417077119418404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 7010501416418004992014) (lf 16577781927) (lf 16577781927)) (node (lf 3457321) (lf 7010609522600271380530) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 9003074060844199149628) (lf 40134926016521)) (node (lf 12886311056) (lf 16107044904) (lf 12886311056) (lf 12886311056)) (node (lf 113813078204559) (lf 1153051261139943532) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080995317913796814) (lf 9002866873271107174420) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361898505) (lf 13087752250) (lf 44531361898505) (lf 44531361898505)) (node (lf 33539064487979) (lf 116560715481146) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827033) (lf 9445561702846107680776) (lf 1827033) (lf 1827033)) (node (lf 17249001705) (lf 8781505953182282924068) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269907) (lf 7600923328666862616592) (lf 1269907) (lf 1269907)) (node (lf 140200686117023) (lf 1071972718918615048) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 1062942977795899404) (lf 1925349) (lf 1925349)) (node (lf 17249067201) (lf 9003074048749571244070) (lf 17249067201) (lf 17249067201))) (node (node (lf 57728185999399) (lf 864777994169073694) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 950360687853895722) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 6936777490517815869454) (lf 16175145161) (lf 16175145161)) (node (lf 3506485) (lf 9445669812326908952626) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 9002866893062316474424) (lf 1138823)) (node (lf 837764100167843978) (lf 109961766567966) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769480) (lf 1098994319501459506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 9445615749340171108366) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 3416479) (lf 9002947964452679057476) (lf 1138699)) (node (lf 3825623061) (lf 864793387331960878) (lf 3825623061) (lf 3825623061)) (node (lf 12396716465226540220432) (lf 6125057697579801018376) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13577380161132188991568) (lf 9002758795676143108132) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5704425491) (lf 16107724912) (lf 5704425491) (lf 5704425491)) (node (lf 7010609527555859234970) (lf 1080969472007602240) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368537) (lf 9002947931467330224136) (lf 14564368537) (lf 14564368537)) (node (lf 8389615675) (lf 9445831934216913190948) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014032031887) (lf 918817891967893528) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744829) (lf 140751649374220) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852630117) (lf 882808885621522444) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 7231970447087142141994) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 9003074058645175894072) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 376872) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 1044951124644003900) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 9002749779680795328532) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887797121270329483268) (lf 13087408144) (lf 9445804952201567518828) (lf 9887797121270329483268)) (node (lf 7852236821) (lf 14227767342) (lf 7852236821) (lf 7852236821)) (node (lf 1080978823225868432) (lf 6936723444023752441864) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17248952529) (lf 7231925407792333471780) (lf 17248952529) (lf 17248952529))) (node (node (lf 10268893319) (lf 711647914283483152) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187757) (lf 116562057658446) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827027) (lf 936830091722391564) (lf 1827027) (lf 1827027)) (node (lf 114852675792889672658288700) (lf 7010591501604692099110) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351843) (lf 10200989720) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 1004396186398179364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1071986461069115404) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490079) (lf 9003074050948594499626) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 9002893916859104002108) (lf 10134560903)) (node (lf 61026049810447) (lf 1144019866924613672) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472298815684) (lf 1044951125180874820) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 110620845065368920025317422) (lf 9445534687845413175316) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 113810124955787) (lf 13087637548) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737953558569) (lf 112158508154934) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 7674647250169005228040) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 7010609514903689986084) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 900799095143514128) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576148527) (lf 1004393985495842824) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810645) (lf 801731996492808204) (lf 1810645) (lf 1810645)) (node (lf 140204310388927) (lf 7231979452087373643814) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811120685952419553314) (lf 10201563160) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5302181895) (lf 1098994318561935396) (lf 5302181895) (lf 5302181895)) (node (lf 62129453998121) (lf 9445471634152094990350) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309867) (lf 9002857882564526833714) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 7674728344649111994430) (lf 79791760605864921497911300)) (node (lf 16107700368) (lf 11543101484) (lf 16107700368) (lf 16107700368)) (node (lf 8191291231262545068174) (lf 1153055659991761012) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 9002947938064399990804) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 12886237248) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 7600959383852160712768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728711) (lf 8560136001704948105224) (lf 1728711) (lf 1728711)) (node (lf 17248985273) (lf 8707745998485074772004) (lf 17248985273) (lf 17248985273))) (node (node (lf 10671579275) (lf 7822320286348798918672) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287689374) (lf 116009482878988) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1925351) (lf 828760191729549324) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 6789203553321033809962) (lf 3187075) (lf 3187075))) (node (node (lf 57727112224777) (lf 86869740470302) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 950367284923760682) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 6936804512115580141582) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 9445795913116475555890) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 8781532985775163473976) (lf 1204363)) (node (lf 1053944578863022218) (lf 918821193724297246) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893214411) (lf 950362887816708152) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 9445795893325266255886) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403045515) (lf 3539325) (lf 9445804930211334963268) (lf 10403045515)) (node (lf 7852236851) (lf 927847081589604398) (lf 7852236851) (lf 7852236851)) (node (lf 114912858316945) (lf 6936714436824497684488) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419363561) (lf 6936741473815424745508) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876933) (lf 17047249022) (lf 10268876933) (lf 10268876933)) (node (lf 9224218816401005428890) (lf 918844283468480584) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 9003074032256896827400) (lf 761931) (lf 761931)) (node (lf 17114816699) (lf 8560054953404329705510) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581552459918) (lf 1143997876691861528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197728441) (lf 950362884998135822) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 1071960072789655564) (lf 7852564517) (lf 7852564517)) (node (lf 3260687) (lf 8781496949281563050026) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 9445831945212029468728) (lf 11074084997)) (node (lf 130303739125925) (lf 102258474139688) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 1098994320172548156) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994217999302828) (lf 7674593213570546450452) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 43433863553039) (lf 13087473688) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950965997588) (lf 131949717749806) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1728707) (lf 8707610875103090622472) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 8781451909986754379812) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 864770297587630096) (lf 1253401) (lf 1253401)) (node (lf 105565801365676) (lf 1080977168588996686) (lf 105565801365676) (lf 105565801365676)) (node (lf 1728715) (lf 765702099425329164) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 8707691956389057855526) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 102264782405656) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1004403882979688484) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1153055653616320524) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 6936804531906789441586) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 8781587031169715273788) (lf 11208351879)) (node (lf 61027123585039) (lf 13422362664) (lf 61027123585039) (lf 61027123585039)) (node (lf 100948774286038799349235726) (lf 1153044113307729988) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 8707691946493453205524) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927828394321764490) (lf 102265520603182) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362543129) (lf 1015862) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 6936804508817045258248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023667) (lf 8707709969688055742500) (lf 2023667) (lf 2023667))) (node (node (lf 7969822186296669536392) (lf 837748699420868624) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823216705583) (lf 950363984107126792) (lf 69823216705583) (lf 69823216705583)) (node (lf 778271) (lf 1062940778772611084) (lf 778271) (lf 778271)) (node (lf 9445881518900173848766) (lf 9002866883166711824422) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15436406946) (lf 86865042800670) (lf 15436406946) (lf 15436406946)) (node (lf 15503843527) (lf 950352991003951142) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960348811304) (lf 8707610878401625505806) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3408175) (lf 8560145031993947045938) (lf 3408175) (lf 3408175)))) (node (node (node (lf 84122371432583) (lf 3375473) (lf 8560226103384309628990) (lf 84122371432583)) (node (lf 3691405331) (lf 7527172396562072010796) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 846751500762972168) (lf 1712209) (lf 1712209)) (node (lf 70926084202601) (lf 9445795896623801139220) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14026940559) (lf 13423370312) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559979) (lf 8855355995265201438784) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023647) (lf 9445579717244617195528) (lf 2023647) (lf 2023647)) (node (lf 17248887001) (lf 8707800041680603316260) (lf 17248887001) (lf 17248887001))) (node (node (lf 12684845205) (lf 113259361976336) (lf 12684845205) (lf 12684845205)) (node (lf 1581121) (lf 122606955347980) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1098976173398310924) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 9002812842170206535722) (lf 3293443) (lf 3293443))) (node (node (lf 10920940896786378440712) (lf 10603642910) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595147913) (lf 1062972119015325738) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 8781478919489890746382) (lf 15906726091) (lf 15906726091)) (node (lf 3391803) (lf 7231970454783723536440) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 9002857885863061717048) (lf 90119)) (node (lf 90067113590792198824411146) (lf 9371783745845017919518) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502109321) (lf 1153044111562899498) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 8560136005003482988558) (lf 16846250155) (lf 16846250155))) (node (node (lf 110511187435657) (lf 3424627) (lf 9445777905315035807806) (lf 110511187435657)) (node (lf 102266595197074) (lf 131952938975276) (lf 102266595197074) (lf 102266595197074)) (node (lf 44535523123217) (lf 6789041405042750504968) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926084186193) (lf 6936723459416915230756) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10134659219) (lf 13825761358) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 927847084676726848) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002143725928598) (lf 9445588724443871952904) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1153056760913526968) (lf 9003056033251550101540) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14765490330) (lf 139647641436176) (lf 14765490330) (lf 14765490330)) (node (lf 8657575999) (lf 116011227922444) (lf 8657575999) (lf 8657575999)) (node (lf 1597603) (lf 936849882931986444) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 7674674290458467172394) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3375437) (lf 8781587028970692018232) (lf 1089541)) (node (lf 33538124898317) (lf 10604216350) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772246155) (lf 1062972119954849848) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 6789140490831622602772) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 909820593553129611) (lf 3473791) (lf 9003074071839315427408) (lf 909820593553129611)) (node (lf 4094107669) (lf 927851479636181038) (lf 4094107669) (lf 4094107669)) (node (lf 114912724066449) (lf 8707601867903835865096) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347177) (lf 8707628904894762926116) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 13422788680) (lf 4094124077) (lf 4094124077)) (node (lf 1007643) (lf 765690004797243404) (lf 1007643) (lf 1007643)) (node (lf 70926889558125) (lf 7231925408891845099558) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4362330129) (lf 900803493190025240) (lf 4362330129) (lf 4362330129)) (node (lf 1614019) (lf 1004392886789505044) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1071961172301299724) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 7674728333653995716650) (lf 3424537) (lf 3424537)))) (node (node (node (lf 882795696851320965) (lf 3539285) (lf 8781505966376422457404) (lf 882795696851320965)) (node (lf 130304812884133) (lf 900822184887795752) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 950367286265937982) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826438324303) (lf 9445498659048394145812) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590043146) (lf 1335336) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 93696104730989123407855654) (lf 1144016568389681206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 7231889363602151653384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 7231952429390097743908) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252196339615170568) (lf 1080943082922639376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823350956091) (lf 16107143280) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 882795691481792524) (lf 2056347) (lf 2056347)) (node (lf 115457138711701987074490430) (lf 7231970444888118886438) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125355869642914) (lf 9371846792941266337816) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670172896167502018) (lf 950367284521107492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 6567779558648170446862) (lf 16577847527) (lf 16577847527)) (node (lf 3227943) (lf 8781478939281100046386) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3342697) (lf 9003056046445689634876) (lf 1122313)) (node (lf 16174817453) (lf 13825065000) (lf 16174817453) (lf 16174817453)) (node (lf 131405666967751) (lf 1153049062116687976) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 8707709960891962720276) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1140973581) (lf 1597494) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 109963645616186) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 8707691939896383438856) (lf 974871) (lf 974871)) (node (lf 17249001717) (lf 7674701308757696561188) (lf 17249001717) (lf 17249001717))) (node (node (lf 2080595979) (lf 837748703850086416) (lf 2080595979) (lf 2080595979)) (node (lf 69823216607263) (lf 1044951121154342920) (lf 69823216607263) (lf 69823216607263)) (node (lf 876647) (lf 855777391849848844) (lf 876647) (lf 876647)) (node (lf 70927023743041) (lf 9445669805729839185958) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 22542605918217) (lf 94568603549726) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 1044957720237375526) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145189) (lf 6936741461720796839950) (lf 16175145189) (lf 16175145189)) (node (lf 3375413) (lf 8560226096787239862322) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8560145035292481929272) (lf 1204357)) (node (lf 102815948431499) (lf 8855301933377975222302) (lf 102815948431499) (lf 102815948431499)) (node (lf 7969930299079227113608) (lf 950363986925699122) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930667) (lf 9445579720543152078862) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 900803497552822404) (lf 3219847) (lf 9445831948510564352062) (lf 900803497552822404)) (node (lf 1089973376418857106) (lf 105557411676206) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843418129) (lf 6789068426640514777096) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 8560036937906308562980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 131954281152576) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 8560226073697495678984) (lf 5973286937) (lf 5973286937)) (node (lf 1153055660596461752) (lf 9445795905419894161444) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 4228112399) (lf 83566507917336) (lf 4228112399) (lf 4228112399)) (node (lf 11806492703664705601592) (lf 127557509644300) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 1098979471933243404) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 9002839863767970807850) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 8781695115361749106744) (lf 1409392645)) (node (lf 59927477723173) (lf 3624255528) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551710789) (lf 1153044112502423608) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057627309) (lf 7674584206371291693076) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81000834017446539126980612) (lf 878285499884830736) (lf 9445795942803289505896) (lf 81000834017446539126980612)) (node (lf 7852204053) (lf 1080976068271767598) (lf 7852204053) (lf 7852204053)) (node (lf 941365585509941392) (lf 6272640657369000624136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16175177937) (lf 6789203550022498926628) (lf 16175177937) (lf 16175177937))) (node (node (lf 3691175943) (lf 6346391609265000529936) (lf 3691175943) (lf 3691175943)) (node (lf 8389140541) (lf 131955086458956) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 738671705165299724) (lf 1810635) (lf 1810635)) (node (lf 68727329366077) (lf 9002812839971183280166) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 837753097467379736) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 950350791846445092) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1153035862406725644) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 8707908131370195288106) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 8560172059089269456956) (lf 2617368583)) (node (lf 61026049810471) (lf 954868679756480552) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062963875027697860) (lf 1153037515835310142) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438094895) (lf 7674647256766074994708) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 87420906365063) (lf 11543085091) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362543159) (lf 1144019866924613686) (lf 4362543159) (lf 4362543159)) (node (lf 119311307415701) (lf 6789203534629336137736) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662549) (lf 8781478931584518651940) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094446217) (lf 79168461455376) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356146207) (lf 116007603634184) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 1071946878649925644) (lf 8389369941) (lf 8389369941)) (node (lf 141304358953199) (lf 8781496947082539794470) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1368103) (lf 113259898847256) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 1044957720103157796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 7231862345302922264590) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 8560136024794692288562) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 9445795918614033694780) (lf 40134926082057)) (node (lf 16107700396) (lf 1015848) (lf 16107700396) (lf 16107700396)) (node (lf 131405532717199) (lf 1153051261945249900) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374734) (lf 9445588731040941719572) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5435957263) (lf 102265521143866) (lf 5435957263) (lf 5435957263)) (node (lf 34638576115755) (lf 131953878499386) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 7010609499510527197192) (lf 1777863) (lf 1777863)) (node (lf 17249001657) (lf 9002866882067200196644) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269899) (lf 105562780467216) (lf 1269899) (lf 1269899)) (node (lf 140200551866527) (lf 1153037512211431432) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990885) (lf 1071950177184858124) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 9445795906519405789222) (lf 17248952513) (lf 17248952513))) (node (node (lf 57727112241161) (lf 900806791724908574) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 950362886877184042) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461640) (lf 8781451897892126474254) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522869) (lf 9003056040948131495986) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 9445588750832151019576) (lf 1204359)) (node (lf 1053944578930204834) (lf 9371846796239801221150) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443753096) (lf 1099000916571226162) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930605) (lf 8707800029585975410702) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 3441021) (lf 9445669822222513602628) (lf 1006739467)) (node (lf 7852204083) (lf 12482723886) (lf 7852204083) (lf 7852204083)) (node (lf 12396716465226540187664) (lf 6272631650169745866760) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192107241) (lf 9445480653445977653284) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5704458261) (lf 1335420) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029098) (lf 1144019866925105216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777865) (lf 9445669789237164769288) (lf 1777865) (lf 1777865)) (node (lf 8523833403) (lf 6789167522324991524902) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014031999119) (lf 954846689523728408) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575609) (lf 140752454680588) (lf 12953575609) (lf 12953575609)) (node (lf 7315693637) (lf 936852081955274764) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 7674692304856976687146) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 9445795916415010439224) (lf 4630683653)) (node (lf 11611234469) (lf 131948911902760) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162573) (lf 1044957721713770556) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 9445471637450629873684) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 878296495538143256) (lf 9445831973799331790956) (lf 1171471)) (node (lf 7852040213) (lf 16107044910) (lf 7852040213) (lf 7852040213)) (node (lf 696403) (lf 7010510420318724866056) (lf 696403) (lf 696403)) (node (lf 9445818464107210014928) (lf 7674647265562168016932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671546515) (lf 9371657637358869921808) (lf 10671546515) (lf 10671546515)) (node (lf 12953559227) (lf 131955220676686) (lf 12953559227) (lf 12953559227)) (node (lf 1827019) (lf 1098959680723648524) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672121417788) (lf 7231952430489609371686) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368227) (lf 83571205652504) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 950357388916310052) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1099008059235991564) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 9445795908718429044778) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 9445615774628938547260) (lf 11208302727)) (node (lf 34637770711055) (lf 918844280247222312) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 1062965523690389572) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 6936804515414115024916) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 113810124955783) (lf 1080971124496269356) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558553) (lf 13825065014) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 8560090965708674318344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986896951) (lf 7231970443788607258660) (lf 7986896951) (lf 7986896951))) (node (node (lf 828746454143238280) (lf 918813493921431568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576148511) (lf 950352988990685192) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810637) (lf 828753594659684364) (lf 1810637) (lf 1810637)) (node (lf 9445881521099734106334) (lf 8560145025396877279270) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88859811084653856798556166) (lf 139648178307096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893181639) (lf 1099000915631702052) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960349040712) (lf 6789149494732342476814) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326251) (lf 9445579740334361378866) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 8560172060188781084734) (lf 79791760605869319544422404)) (node (lf 131954281644176) (lf 11543167020) (lf 131954281644176) (lf 131954281644176)) (node (lf 8781650092566125297806) (lf 738665108095467528) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 9445669795834234535956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957257) (lf 12885450816) (lf 5435957257) (lf 5435957257)) (node (lf 94905178124558541550665754) (lf 109964048269376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 8707709954294892953608) (lf 2023635) (lf 2023635)) (node (lf 16443580633) (lf 9002893903664964468772) (lf 16443580633) (lf 16443580633))) (node (node (lf 12550660251) (lf 109960827043856) (lf 12550660251) (lf 12550660251)) (node (lf 1144019871287689374) (lf 122606552645644) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990887) (lf 855781789896425484) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 6936777505910978658346) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999369) (lf 1144001175226794014) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 950373881993625642) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960491) (lf 7010591488410552565774) (lf 7449960491) (lf 7449960491)) (node (lf 3473719) (lf 9003083062545895768114) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335435) (lf 3408201) (lf 9002893914660080746552) (lf 1335435)) (node (lf 1417261) (lf 113260301500446) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 950363987328352312) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630956) (lf 9445804900524521013262) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476787339) (lf 3359103) (lf 9445831951809099235396) (lf 11476787339)) (node (lf 3422855189) (lf 12885426222) (lf 3422855189) (lf 3422855189)) (node (lf 132505178595529) (lf 7010501413119470108680) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 7010528450110397169700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14295441557) (lf 131954482577520) (lf 14295441557) (lf 14295441557)) (node (lf 9224227823600260169882) (lf 113263120072776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 9445795890026731372552) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 9445498668943998795814) (lf 16846315707) (lf 16846315707))) (node (node (lf 999903581552427150) (lf 774702702415675416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17248559293) (lf 1004407180038225934) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 1098981670956531724) (lf 6778560549) (lf 6778560549)) (node (lf 3293455) (lf 9445579735936314867754) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 7231979464182001549372) (lf 13221568645)) (node (lf 130304812884139) (lf 105557411676200) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323595) (lf 1099000917242314812) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 9445480644649884631060) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 1080971123154092056) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638441930803) (lf 1144046255204073518) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 8781397851398063046664) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 9002812838871671652388) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893641) (lf 918813493921382416) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 1144027563506499662) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 801730896981164044) (lf 2056403) (lf 2056403)) (node (lf 70927023726655) (lf 8781478932684030279718) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 3020234789) (lf 7379562404179991855128) (lf 3020234789) (lf 3020234789)) (node (lf 125908377215173) (lf 950362886474530852) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 6789068429939049660430) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 7010591508201761865778) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 9002947960054632546364) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 1144024264971190312) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100949364644900102929465358) (lf 1044951125986181200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 8781478922788425629716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927828394321764486) (lf 1335342) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825541145) (lf 17046683702) (lf 3825541145) (lf 3825541145)) (node (lf 729159) (lf 7010591485112017682440) (lf 729159) (lf 729159)) (node (lf 2089207) (lf 8781496945983028166692) (lf 2089207) (lf 2089207))) (node (node (lf 972878684850667656) (lf 864770297587744784) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 69823216705567) (lf 1004407179635572744) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 1153012772662198284) (lf 1827023) (lf 1827023)) (node (lf 9408965512754617893054) (lf 9445588740936546369574) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 126455045701766) (lf 864777994169024542) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893165191) (lf 950357389050527782) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960214593576) (lf 8781397854696597929998) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3440943) (lf 8707718984583891894322) (lf 3440943) (lf 3440943)))) (node (node (node (lf 110510650499207) (lf 3408241) (lf 8707800055974254477374) (lf 110510650499207)) (node (lf 7717969971) (lf 109962706092076) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 882780298318807048) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 9445831925420820168724) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940553) (lf 13691543628) (lf 14026940553) (lf 14026940553)) (node (lf 138001528627387) (lf 918839885421969472) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826967) (lf 7231979435594699227144) (lf 1826967) (lf 1826967)) (node (lf 17248886969) (lf 9002947946860493013028) (lf 17248886969) (lf 17248886969))) (node (node (lf 14832607381) (lf 927820696397660176) (lf 14832607381) (lf 14832607381)) (node (lf 4362592317) (lf 116010825220108) (lf 4362592317) (lf 4362592317)) (node (lf 1925315) (lf 1153019369732063244) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 9445534699940041080874) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 1144001175226859550) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 1071972721200316458) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726059) (lf 9445561706144642564110) (lf 15906726059) (lf 15906726059)) (node (lf 3440955) (lf 7674692312553558081592) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 9445579743632896262200) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622626) (lf 7527136360068471586846) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128106595131529) (lf 950360688390766642) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 8707709957593427836942) (lf 15772246187) (lf 15772246187))) (node (node (lf 684626317392527492) (lf 3252619) (lf 9003074061943710777406) (lf 684626317392527492)) (node (lf 133053390676130) (lf 11543740460) (lf 133053390676130) (lf 133053390676130)) (node (lf 62127843434513) (lf 6936615357632695353352) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084153425) (lf 7010510435711887654948) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10403094675) (lf 13826023502) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 9371873836529263165504) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (node (lf 1153056760913395896) (lf 9445777891021384646692) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 120958896783508) (lf 6346391613663047041048) (lf 120958896783508) (lf 120958896783508)) (node (lf 4362575929) (lf 122608297689100) (lf 4362575929) (lf 4362575929)) (node (lf 8929278100447367282850) (lf 1044936275599491084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 8560118005998136262698) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3391821) (lf 9002947957855609290808) (lf 872488965)) (node (lf 59927477723179) (lf 139648580960286) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634004080183119200394) (lf 1098994319904112696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900154029) (lf 6936714443421567451156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 3506559) (lf 9445795929609149972560) (lf 42334217707533)) (node (lf 7852236857) (lf 13422362670) (lf 7852236857) (lf 7852236857)) (node (lf 132505178579089) (lf 8781388844198808289288) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 8781415881189735350308) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080579607) (lf 7822104113566684741648) (lf 2080579607) (lf 2080579607)) (node (lf 8389107771) (lf 139651399532616) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608356753915930) (lf 846754799297871884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558077) (lf 7674647266661679644710) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 4362280977) (lf 918817891967942680) (lf 4362280977) (lf 4362280977)) (node (lf 1630403) (lf 950352989795991572) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1153025966801928204) (lf 16443613413) (lf 16443613413)) (node (lf 3473689) (lf 9445615764733333897258) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1105927) (lf 3359063) (lf 9002866895261339729980) (lf 1105927)) (node (lf 1062952877763674276) (lf 12482723880) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 1044957721847988286) (lf 130306960629957) (lf 130306960629957)) (node (lf 61030076637231) (lf 6789203541226405904404) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 81605370723245044590043142) (lf 1597480) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93696104730989123407855638) (lf 918839882200645686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 7674611221371986198536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566579) (lf 7674674287159932289060) (lf 8389566579) (lf 8389566579))) (node (node (lf 84122774184073) (lf 79173159026704) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211759) (lf 139654083887216) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956932425629850) (lf 936838887815544844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 7674692302657953431590) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026915284114751620) (lf 112160387203096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 1004410480049553444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 6789140487533087719438) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 9002839868166017318962) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 9445777904215524180028) (lf 22541666230281)) (node (lf 16174653585) (lf 1080977167783411752) (lf 16174653585) (lf 16174653585)) (node (lf 114912858267791) (lf 1153049062921994344) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017742) (lf 9002857866071852417044) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44531361898509) (lf 878307492936286266) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638710399027) (lf 112162668904506) (lf 34638710399027) (lf 34638710399027)) (node (lf 103367511432038938879508502) (lf 8781478916191355863048) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896681) (lf 8560145024297365651492) (lf 16577896681) (lf 16577896681))) (node (node (lf 3959676955) (lf 9371783738148436525072) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405471) (lf 1044957718224109576) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 936842186350477324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889525313) (lf 8781695105466144456742) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 57727112241189) (lf 86865042849822) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 1153037514224697382) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 9445498655749859262478) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391797) (lf 8781587025672157134898) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 8707718987882426777656) (lf 1335429)) (node (lf 129205167038635) (lf 864777998195752990) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 1004407182454145074) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 8707718964792682594318) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900803498022609030) (lf 3375485) (lf 8560226106682844512324) (lf 900803498022609030)) (node (lf 4094107699) (lf 442414) (lf 4094107699) (lf 4094107699)) (node (lf 62127843385361) (lf 7674512142180183867400) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577380161132323242064) (lf 8707610890496253411364) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7748434236364146507923) (lf 1080980471888609364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001528610987) (lf 12885917760) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 8707800026287440527368) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 9003083054849314373668) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572064459407374) (lf 837753097467265048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691421881) (lf 129756532932620) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047258181) (lf 1153022668266995724) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 9445561721537805353002) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 9445777902016500924472) (lf 2483134469)) (node (lf 59926403915789) (lf 109955994992680) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 950363987596787772) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 8707601874500905631764) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9887797121270329483274) (lf 107212047826960) (lf 9445804950002544263272) (lf 9887797121270329483274)) (node (lf 4093943829) (lf 13825065006) (lf 4093943829) (lf 4093943829)) (node (lf 1080978823360118928) (lf 6567788562548890320904) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17248952553) (lf 6936777502612443775012) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893331) (lf 7084261372214724771856) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311917) (lf 13691224140) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056413) (lf 828743699054886924) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672658419804) (lf 9445534697741017825318) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 319523) (lf 864774695634255896) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 1004393987374891044) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 1062977062656868364) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 9445777894319919530026) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79187223900077411688054791) (lf 3473755) (lf 8707746011679214305340) (lf 79187223900077411688054791)) (node (lf 34637770743823) (lf 12885426216) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062970472298815690) (lf 1153044112905076798) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 110621361578709332567834702) (lf 8707664924895688933396) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 113809185431687) (lf 11544059948) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655849) (lf 13422362678) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771093) (lf 6936777487219280986120) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 9002839860469435924516) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307280490633) (lf 837748699420803088) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956079) (lf 950349690455752712) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369933) (lf 1098968476816801804) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887615) (lf 9002857875967457067046) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30239724216359) (lf 116558433779736) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 1062965521542905892) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8560027918612425900046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 8707709977384637136946) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 9445804925813288452156) (lf 79790579942186610048679940)) (node (lf 16107536528) (lf 17046683688) (lf 16107536528) (lf 16107536528)) (node (lf 131405532684431) (lf 1153052360651571310) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788341966) (lf 9445615752638705991700) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1140957193) (lf 107214866972730) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 12483264570) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023641) (lf 7231970428395444469768) (lf 2023641) (lf 2023641)) (node (lf 16577798329) (lf 9445588739837034741796) (lf 16577798329) (lf 16577798329))) (node (node (lf 1532059) (lf 9371810759746200797200) (lf 1532059) (lf 1532059)) (node (lf 105565935583390) (lf 1153044109281198088) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876163) (lf 1098971775351734284) (lf 1876163) (lf 1876163)) (node (lf 141304291786944) (lf 9445804913718660546598) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 31338833158153) (lf 927828389891784734) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 950363986388828202) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 9002812826777043746830) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 9445777898717966041138) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 7674728341350577111096) (lf 1335431)) (node (lf 1053936882281627786) (lf 112160789856286) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 1153037515030003762) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 9445669792535699652622) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885787659) (lf 3473789) (lf 9445777908613570691140) (lf 2885787659)) (node (lf 4094058533) (lf 1144016568389681198) (lf 4094058533) (lf 4094058533)) (node (lf 114912858317001) (lf 6567779555349635563528) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107217) (lf 6567806592340562624548) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268876947) (lf 1597564) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150620029082) (lf 112163608428616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 8781695088973470040072) (lf 14564270233) (lf 14564270233)) (node (lf 17114816755) (lf 6936741474914936373286) (lf 17114816755) (lf 17114816755))) (node (node (lf 999886538786652302) (lf 10200875032) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17248559295) (lf 950352989393338382) (lf 17248559295) (lf 17248559295)) (node (lf 7315693605) (lf 1044938474622779404) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 8560136020396645777450) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 9003083065844430651448) (lf 4630814725)) (node (lf 12684992683) (lf 8321876008) (lf 12684992683) (lf 12684992683)) (node (lf 59928551661581) (lf 1062965523153518652) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 6789149498030877360148) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 25840603766799) (lf 107212584697880) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363464596172407341076) (lf 1015854) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 942163) (lf 7674593206973476683784) (lf 942163) (lf 942163)) (node (lf 111830139851395719213236274) (lf 8560090981101837107236) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671546503) (lf 79167924535312) (lf 10671546503) (lf 10671546503)) (node (lf 12685107373) (lf 13825441870) (lf 12685107373) (lf 12685107373)) (node (lf 2056415) (lf 1153002877057400844) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 7674674288259443916838) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400995) (lf 1143997876691976216) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 1004400584444756004) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 1153051255569743884) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 9445804915917683802154) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 8560226102284798001212) (lf 13355786375)) (node (lf 61027123585063) (lf 927851479636181032) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028331806735) (lf 1071972722945146948) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332299202606) (lf 7010591491709087449108) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 711647915559436422) (lf 107213927448620) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772715033) (lf 14227767350) (lf 31339772715033) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 9002812823478508863496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 7674692301558441803812) (lf 8523800631) (lf 8523800631))) (node (node (lf 972861642219094152) (lf 9664053264) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705591) (lf 950362884595482632) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 846767993437601804) (lf 778319) (lf 778319)) (node (lf 9445881521099733975230) (lf 8707718977986822127654) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811120682653817520134) (lf 1143997876692549656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 1153037514090479652) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040680) (lf 6936723447322287325198) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457325) (lf 7231979458684443410482) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014209030) (lf 3309935) (lf 8707746012778725933118) (lf 79791760605869320014209030)) (node (lf 1466419) (lf 102266124582956) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 765686706262343688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084202605) (lf 9445777882225291624468) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 9731956873) (lf 13087801408) (lf 9731956873) (lf 9731956873)) (node (lf 94905178124558541550600218) (lf 900825486912454720) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 8781496930589865377800) (lf 1728663) (lf 1728663)) (node (lf 16443580601) (lf 9445615761434799013924) (lf 16443580601) (lf 16443580601))) (node (node (lf 12550627475) (lf 9371846788543219826704) (lf 12550627475) (lf 12550627475)) (node (lf 139650863194270) (lf 116009617113100) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892547) (lf 936846584397053964) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 8707664936990316838954) (lf 3227907) (lf 3227907))) (node (node (lf 10920724715757726105608) (lf 837756396002263070) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128106595147973) (lf 1044951123436044330) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8560117990604973473806) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 9445831941913494585394) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 9445615772429915291704) (lf 1597579)) (node (lf 33538124898341) (lf 927828392979054622) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 1004407182856798264) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 6125057704176870785044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 3383707) (lf 8707908152260916215888) (lf 13624270987)) (node (lf 7852154917) (lf 1080969471201902638) (lf 7852154917) (lf 7852154917)) (node (lf 114912858284177) (lf 7231862342004387381256) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194345) (lf 7231889378995314442276) (lf 16175194345) (lf 16175194345))) (node (node (lf 117108257235077) (lf 684626311284719632) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548349) (lf 8855365006862502707272) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 9445804897225986129928) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 6789203551122010554406) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140077751713934) (lf 6862963498122637312024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 1071979316391034894) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 1153024867290284044) (lf 15906709733) (lf 15906709733)) (node (lf 3326223) (lf 8707718980185845383210) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 7674701321951836094524) (lf 11074183301)) (node (lf 12684992677) (lf 442408) (lf 12684992677) (lf 12684992677)) (node (lf 130305886871749) (lf 1153024867290472508) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574799) (lf 6567806583544469602324) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81604190059559036492267526) (lf 10940039198) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638441930791) (lf 139646433460270) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 9445480638052814864392) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 9445534696641506197540) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 927820693310341136) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244535) (lf 131955623329876) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728667) (lf 828752495148040204) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186634747998) (lf 9002839861568947552294) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6778331173) (lf 105563317338136) (lf 6778331173) (lf 6778331173)) (node (lf 117111478853765) (lf 1004406082002976804) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 6936642382528994508814) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 7231952437086679138354) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 9445669817824467091516) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 13690830888) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100949364644900102929432590) (lf 1062965524495695952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 9002839851673342902292) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927828394254614662) (lf 1597486) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737953443865) (lf 105565599039546) (lf 35737953443865) (lf 35737953443865)) (node (lf 974937) (lf 7231952413996934955016) (lf 974937) (lf 974937)) (node (lf 2023655) (lf 9002857874867945439268) (lf 2023655) (lf 2023655))) (node (node (lf 972878684850651272) (lf 9664118800) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 34638307647519) (lf 950367282642059272) (lf 34638307647519) (lf 34638307647519)) (node (lf 2089183) (lf 801734195516096524) (lf 2089183) (lf 2089183)) (node (lf 2105473) (lf 9002893904764476096550) (lf 2105473) (lf 2105473))) (node (node (lf 126455045701766) (lf 927828389891735582) (lf 126455045701766) (lf 126455045701766)) (node (lf 8486430125394151096454) (lf 950362886608748582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145191) (lf 9002758783581515202574) (lf 16175145191) (lf 16175145191)) (node (lf 3457327) (lf 9002866889763781591090) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110511187370119) (lf 3457393) (lf 9002947961154144174142) (lf 110511187370119)) (node (lf 3959840787) (lf 112161729380396) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434573) (lf 936823494652559368) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084202577) (lf 6272640672762163413028) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 114358941237384) (lf 13691805772) (lf 114358941237384) (lf 114358941237384)) (node (lf 103916399648939) (lf 9371864829330008408128) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023623) (lf 7674701293364533772296) (lf 2023623) (lf 2023623)) (node (lf 17248755897) (lf 9445669804630327558180) (lf 17248755897) (lf 17248755897))) (node (node (lf 12617728148) (lf 116557896908816) (lf 12617728148) (lf 12617728148)) (node (lf 70922862583869) (lf 122607894986764) (lf 70922862583869) (lf 70922862583869)) (node (lf 1925283) (lf 846777889042399244) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 6936804527508742930474) (lf 3514795) (lf 3514795))) (node (node (lf 32438747504683) (lf 7084387480700872769566) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 1071979318270083114) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 7010609502809062080526) (lf 16846282987) (lf 16846282987)) (node (lf 3506491) (lf 8560136028093227171896) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x331c11c91878bfa085a3bac2070eea090c8c2ccf122bb06e48858ca10562457414451838b3e18c28bfc0e104e545e61ca826ca2cf029487fc52d03091eee0dc856d05111dd610381b905120a0e2b6857b0c71081e8bd910b1942081c8bc8cf105fe331c1108c7e840f442c08490ff221632840848c8f006645ec141810d002a0b940dc81ad16c22d8c3ba82ff05f20c0c6638cff22fa0ad4689917f1a1e081c3e888870f76070437b86f91a1a459c8c0c1e7196d45fe12185a70da21be42a984d70a8e1eac2fd8638a2fb09240ec8cb6a2f706e48858ca1050e0a1435e81091a260ad46475179a21632841158c7e8c4317cc3105177872a09ca386c6750e1945d61ec8022a2d7025c05851698746130c1d9512b8372005414441e1837215cc2bd81e1002a0a3285dc013003607842ba828c8f9f06e485d4775a21632842cd8d13221632842c8912a8e1b17c430e45638ce618c20e9c0972216328467f81ad03a6082410285f305d245a468741d38e1a32dc3e787750f86219c40887b703fa442c650802f19fe2d845b181d31a1e091c2f985972172078c0f38ce11a1a0e642b18d13056a1f146478d07074a168c02086ef0dfa3454392862108520f248778d1182920b8a2b1ccb7221632843db802f0b2e45d485c41d3a21632840d6916b1a2645dc85c85630b22074c68682bf1a2145de8858ca122eb078c0f3912b19c145ce2878504a2d7442c8b58ca08e1b1c348b78d0ca2e316842f6516f8b8645b60da81daa2d70ac48b4c24319e1458e34a85ec9a231bdc670470d836a219c3db910b194200bc2c890b903e2338438682430732343c8b186751a2217240ed51638be606d48858ca116c22d8c30f861d221210a4683916319a60b8c28c91671a260ad43928c8f1a2a42ec0a486ed0aea14140efc06103bd459e0da86bd0dd20a2400a810b03be45962e68504a2c7442c650829d053e323c68990e78082439a386c1b52216328467890ff052e0ac46698d130d7a42ea382c70509de1c32430c88710c105de0bc817700451e464468790a2c31f443bc9100a2bf15ec33447718ee2001a8a7c7750f2202a234dc5bd0d36453a8aec6bd1a25456e2d58632a2b3065406b51578746166426183b4a17b06cc85e47ab888e10fc2a347818f021eaa8aac541089d07260d985a50391454e2d59151836607221e6c3a50799453e3a78668a29b16f42f651098be606c404b84372211452e02d81dca29307640ed80130ae6086a8a3c5af038b06cc0e25109a21208228a2d1250c3d18ee0d9863aa287042488c477d8efa21ba8a0c88b0f8144ae37b8d0c90eb06cc021912a8f8b164c1d18031086e0ed436586208ee71dcc3e047798ef21f1242dc5670efa216a3dac8750f6911be1d3805d08de171c1ef510da21a331a103c5f3040d44fe318913d8bf217ec2a3513b82fa151a3b9c77310ba175a229c7c3111a1f3a0e3c1b32272071c2b4856b08a544e6004800b03ba15cc10b51378d5618ca0e5c1b30016072a89ac16f062d44ce0d981caa263445c3c7510583664412897c3a5008616c41e4512d874a010c2d883caa23706cc2d281c4a22f222c3e6510ba216445a229c1dd0026085a226c4530a5a1132885c1b3048208fc11a8d0f19e231fc663911b2216341c895c5b1039144a61d283cd0046155420f844ea24f1884892c0b1224721b43cac8530f2944862a984d8a23f1e4c88ec8871029442e63f80310482343c21b8595074608fc6788235198e446c04b85f3036208740d981c90ada16bc689872d0c42219c43587730ef21f3440a820b076a0b9417584c319a6442c647511b812e17cc0d8821d036600340128043007e341c64783a30b2a10dc058878f0f261dcc3bc87cd102a082c1da82e505d6130c6698d1322331af414551178366439468381c3038a00fc6478c7f004a002c1d181b30ad616242d585af1a1e344c21b84c3076a20543bc8793042e331c88ac097045202c20e1c1b3038543960d9804321c9444e4359111910e1eea887c60701460862886c2ff19e1442e084828aa213187c883c7cd1116219a882c2f90c770a14143800d0ada072a31bc6370ad618ea881c2430c6544060d8804d049607523d6c89f0f5903762a1844a81b7036c00980dca1ff328467882af191d43f60dc816b02de0a2a87dc04b0b720752496c0ff1942322c6638c7f19fe0394110818d125943e60518546a1ef027c2a348219102208287ac0cd21e143ce3598272a1e305a40cb50d78aba435a877c40307ee14125c3c6030cd52e165c28b870a0943b63028216a1d70c6c874c71f0e3a161a20ac1730045103e20a84ed081d439e1d284d30b5a0f32872c5b10395438e30085ff0a8d43860b5816d0045437e28b815c8bbb224c41e45db8bba158c2ed50dd82e6029286dcad90c262b6a419c42308f11dfe3bf8832a1b315741ea841b092e11ca86bc3d508ed435638d8758a1a71c6c360828a8cdf180c10d466d8cde15cc33650d18a32057241bc213042e05bc302815f8c0e151a0aac15f09e2055218ac813111a20da189c3150a8a0c4a867c5f30c3943362db85f50ca5432e0ba8198a1930b3419f8279058d431e09481150289431613c83210571430e33e867920c143060b48198a17f15fc2b590bd807e072a85dc109051142e60d681c0a16f42dc017802918f942de6a28027193d) (ReplayFast.packedGroup 6 0x135293fc16924af04c40cc47458ab21d128cdc51724ad455e25c919aa29700d48ab4d138362344a40ac1b7102944660da914aa1eb158487a50f18ac243c2876c1b9223143560db90eca1a7157c86a48338aba20ca669c1b921a519be0db866e878b0e941e243cb874a0f2a361c4bd0d85043e25f810e842706dc10941dd836a07720ecc1b503b1136e25c84da89af12e426b44278752109a1e3c3a5078d0f261d283c888e7157423943df874e0f7a10dc1b7043508560db8214843306dc10c4217836e085a23ac55d08e911c62ae847088ef157423b44798aba11e23aec55f0eb91d562af87548eb3157c3ac4ca1a21632820e9c1d319a50a360dc828c851306e4144428783720a1a0cec5610339065e2b08196833315840cc47578abe1d5a3adc55f0eb547c637091f0991f06d4647510f836e443a0e3c235038d49f601191bd025e055a93dc5150bd61c2293cc1110301067e2b0819ea183158486052778aaa060293ac015024549ce20d844ea4e317ac381419b8ac2066a937c55302420602936c50302b149ae2ae83d50a0949a615682b51d81499e3fd87aea3a715848e9526584f23c82931c3fb0a0949864218898a4bf16942f6483d839e3d421f7c83d07dd4976309906c819b03240668022a4b712a404281570a02104a92cc80d0719207e444881ea4af04c40428156a4ab1c542ac83570dae1d028f5c56107aa127c8f552539056206a263c4b5098d0fce1e883f28fbf22043ef8260a4a31b74383477b800e214c3bd524f83ea32aa8fcc3d523f149362808156908721544214ca79a2e329c0f38cbc9057227c4155187836e461a925c361246d49268e7887aa48f1c0c8f891aaa48b138426f82c889ab12e426a519989724662921c3b9089921fe440887ea48313c491fc5030e0d48f636f85df0e0548ee7918f5b053e3a1a8d0c36d0abe4682865c561219548e67a584351aad1f8e40787e2a46f073c1645235893a435a919c8a5246322043ef522f9122201a916c41b0a8d48ae1938732a45314bc2988316a44f11a406d5225810a437a911d0e103014886040807b0045487e0b3921d858e486e17a87f10ff7224c3fd5219896a0eb426252178e22471a3f7c89f0fdd47262a991c8908f227c42384e6a42b1b843718586a24312e4890480d901e2032909c8a51063220441852118ac20db486551db8ab20d948ed520f897a151a906c5c30bd9482e01c807b21c20612904c4a108ed480e2b09202a40f0144045520589f6140c901c367219548061588ebea3ff0b1c3f9c8890fe51e9644487a4a3fb1b7c36d8586913b227444f91faa34f469c44e51fb900a0e328fcc66108e147de2af836b0eae15140cc51f58abe0dac86051f38e321c5c2c351f1897a1c5c36151ef8b3e17b28f6c55f0e360db43ae51eb81a211ca26cc4b90aa213628f4c4b909b113561db84d4a3cf155424d841b089547962cf8632812312e426a408f811e002404851ab8bca46aa8b1c5bd0b3e458a8f1c4b5022a13228f0c71306461cca8efc2791f95196632c865d0b0d477628c8158a3b719043a151d985a20b1a8ebc08121c147560b48184a1eb04dc87a51d382e603240cb47f7901e1fda8d2c32d2349474628a85eb0e15473e44f889ca39b156436b834b0e81472e0ba856121960c5c09a8288a39304740c151c78ab21b5c1b18740a38b147c39951c385c61c2a8e0c3531fc146fe36b834b236946f608d8117004522464498890907f20fc3998889112946ee13c82b8907b20f4449881ca373146417091aca36f222441f51b58ab21c443b191a50e8246ce4488893114146c641e88930f4546be38d86dd0abe1dac1b48756a35b04c40ac51ab8dba157c2ef85870e3219643aa51a989721b3c87185868f6721543d951a7913e20128d2c76323471c4439951a18262432a8cfc4250a8d46762888706838300dc0e0519b8a1e154c26b51998aa20edc26b47c180e61f044458784a32f180c334458d8b1a175a0efc1b50b9a077a8b2c6df22c90a2e2bd857f021a0a2a3d4c8550f5146562cf8634a327087431951918b4e18e28c7c0a10a8d42ee0dc90baa31b17f410a518b8af618ca8c4c39d0675461628c86dd0e1145f6098836ea28706e48a1517b8bee091a689c5f504a602641044c8f8b86452a0e9c1d319c2442c65082a90556323c689915d8d7a1f3a894c6a1221b1d3c3b74cc780b21412645c109050b06e4142430b8616064c1b74c7f8b7a19a25b1c09904960822496c12310df154c0c24815813a085a3e6c0ff04d5081e339827283b70e8c21b83b483a745ec8858ca103b6343c0e9822d044644320e9c1db1a1e442c6508207196e344c8bd82e5037206b45b08b6318fe45f48ae8cf105fe0be418183990512331c67f856d0b021afc2f980971916082c3e887d50f9a0ad444388031116323c40a886f03a61f1468382e3008214640a48505219624b402e80232252027c2688546a2bb081c8ae517d840e45ec180918483b745ec8c4816f03b532de0dc86bd0511322e127824922fa322c02d8cb6a313081c3bac1b90d820a220edc20722f606e48858ca116c22d8c3ba84290f56341c63f80372312462c0ed481790a6205a8c5d10b19420884115910c83b70b940dc910b194206b4058878f11161f348ae828919e215d417f82f9198e33fc102824903b632da8c4c093012e)) (q (ReplayFast.packedGroup 6 0x4ede01f804309ad4ed62bb857d0cd54ece2b5866aa763154c048537d8aa64df29d7c16f03094eb614386c10d7e1d5a9d5c52f0a620c629d4c3d508d2104a9d3d16503b946662589199095d4e962118022a333143c8cc41898aa604840c452a18c9a0f4420c92a10e8d03369cb80cca5a70c64969831290df438443740cd819a10569cb819d033604dc20a53a3a42a1d6a0bfc17f0a6206229d0c5d9273f21343df539d8a8211229cdc17503354e66278850108214e5e0b8813503314e5614d82c6a6334c641d8526982e249a29c9c13524054e460b48182a71f1764039938d8f16218a9c5c469095d117620c845ca52f04dc94b51f789de13c48fb52cb8a6214bc1b592cb27130dac3ab53878e26184c39a538582d6109c2a3538382d60a129c0c27906aa0c9c7e547b18f62063a9bfc16b03054df60b7833503054dee42488988fd71c643ae42b989921fac15c5379a1563fac14f8efea6ef44443c953758fd646ea9b9c105027149d60049274a6e300fc9b7c5af22654db69b4936ba6d60d941ad89f6a6d7279c1ae8a8aa6d34d941ab836313d14d9e320908aa6cb0d7c1a9836114094d8e4ea9361944e06844c2535f8016006c091535d80820f329adc54b09914d662e085bf0a094d4e4e8935314454d1613c895ea4034d149ac92011fa94d6614d829f1dc14d16789934520e14d5e4d989fb0342257a9aaca01137606844b147f78fee21129a9c1a113014d462b0855f06f14d3e0848122a69b0eb4263534b8d7e1f3a9a4c31721aa0c4a61ec00b042d302e9a48c3d177e0a7c6055349a69230541588bb6a6930a6c14b8bd4a68f2f64621829718314d1614b8ff6a68715540c253418fee22a23f5c8430fd546ee19391baa67f0454728533da39e49528ffc6d723fe228a99dc3d5093a104a99cc16f26350efe1df812122ad4cde28a85eb08154a7e284929ea66b19043a25333813a008a998c46909614cbe3018216a2b717f48ad47b18f62117a996c3a90a8d4cae3b691d0a653198423853278d9648aa992c5bd23e54c8e1ad92baa64347cc3aa531f8bee161a98ec76b24a148ae389922aa6371c6c18b531990321efa98bc6650cc6161a98ac5a907914c4e0b980d3032d4c463798154a61f0f7c28247838e261e0a986c6d709ce228a985c5ad0789200617a880111354c2620f8450a60f04cc04553058e361d72981c3d508e14c060998156a593184c9648438a5ff02140aa52fd894e113a97dc6db0d854be6277850302ad4bde2a1844ea5eb16b41e552f387a24822978c0cf00454bbe2aa91e708364bb61e585a9089d4bae3b492e98dba1c2a973c13123a643d48de52e58dba1d523a0c6d70e814b8e2d883cca5c304c487852df8a06057296ec13102b94b6e2f58412a5b304cc93e52d787aa12ba96ac5f70c694b4e36087cea5a31314967d2610e5d4b3606a90f0a597140c0cc52c98a421cba963c04103014b162a681150d961322961c54108a10ef628786cf077a0242960c05101114afe1b692bd8e361d5a3d8c8310f614aee3208742a573104495bc4ff0e154ad601e844ca56710742c352b18e3e2052957c175033d11b6871846d084d4ab61ea8472a5571454280850308161c242d683cca553107c22552a7807a0f1a952c5a70c654a8e20e8546a447155491152a1a426116294fc3ad098e10e44148840a53b117c909874287df152c1d683ef098d4a6e0b4818091071dfc4415299820e065a94bc13500451d063888740a52b184c34752938b5a0f220e9c1d305223282948c41b08e14a3e321845ea51b164485c528b82d24a262a98180a4d304d4087525b8b920772425d0e30cd51dee3bd884aa497168c1e45209883211628fcc041079146ae20d8472a35319041b08744a31b10f42a351898e22476a8a4c5a3078944e60038792a2131ef43ca80b2a20700e401e84d6a1f7015c28243c187820242863c5a70b521c0c27f840aa18b1444378840701212d8e36691a8906f06dc41b489f8a2e496a449c6d7249522363b491aa911708a48844889834226fa443c2cd2189221628590c691030acc9344879893a47e2434c55d241107062ce81c090cb06dc8a4470d8b161c3242cc1b72319215e0d78b6283b716540ed485584864622429c5f9220521460f690fa901f06dc89c41d5835e0752104c1b1041108160d88204841706c410543b187460ec21d9c3a307650ed61d183b488b7155c22d44c9896a1322262c4b50989132e25a84ca8e8315643a0418f8ab6063a3a1c5590e851cfe2ac873e8e8f15643a344618aae118222fc55708bd11662ab845888bb155c22e4801901e20023f6c80f0fd9212642a88488eef21543bb482390aa208a003c887000d1e2644387889027223440947b9911a1ee2427c88d10d120a644088288faf22043eb47cb91021f2a35bc8890d6d139e44484e68fd322243f448279126209a3f3c8930fcd1e0e44f8782809f227c02747f9913e1fe23ecc89f0fb1200e4018878909b200c43248199006206241cc85310711e76429879c8f17214c3c545679116159a3b8c88b0ee11e6644587988d6f221435b456790ae159a425c8590acd149e4278526909321442934783909a149a273c84909cd1dde42584e6809f1e0c02740078eee001a0ebc1af03ad4a1e1849285842a15ec109801b05194a0e35e928182160a2226ac50f0aa2) (q (ReplayFast.packedGroup 6 0x40cc78582a320d5345e28c876d1a2d31a613c93be982300441d4857d0b0212ec010801f0ade0a346ce821d043244cca488721293a18e448b833104d2527ca508547119630445e8829f18d152860be93c4a93f05ec9e2549d8afa15bca4d863320a70e941d48555094e112a41fc6cb107e13226cec26311a52406829906b086e367246ac5112761232e46586130c362352465c9010c2a232aa4dc555291d526619a816f06d24c6aa4bccb90b0215bc368523f914222443974cb98aa632e268bd23f23b9329e68b8ca703da07cc748549585c21b743b584e4a9271c842a3549185c2146498e548f874a0ea4228548d894a112a7b3d3bf1cbe0a447194f038cd211e268bcd171ece079478154878952521aa45c297195d4f4e9cc90dea7a34f4c9e8548983764f141168d6a861b0c342a34cb98a2632e2a43c3a5074e021428b840ca90b128499453e18a2e4f82994c3a9074e4ca2a41c4a9010d4cde1d283a7266d5206288947f8aa6135aa3ec51109ad51ee17091dca8f308e431a533f8b0e4cfc47b8767122d51de0d188c0a8eb0be4146533f8b0e0084a3b88eb051a4cfc1cc947511c94cfe010828d11d64cfc1ca88e511d651d613c8019118e077446f82cf039e3c7a99fc01122a21d7c1d2801907420b840ee88c711ca09e4a3a891b0dba245c99f8757064e14442978f211d5e02440f386f71f9951de8d79476a67f245c45d80110042243436881230d964cfaa3bc91b28eb1d8448b54739182068445954518196108c239536d8ed24b92967d3eb0c6217e43aa52958a9a4b3c2644c4b891a4a5239cc4d307950bce3b191cc85e30bcc29282f08e6316f42ff85868a3b1cc428e8738972302749974a5394a627741b18a3c9523157c2b0936d15222e449b2835915892fee1298c4a9723157c2b08a9126ca4db44fe4b83842608540058bfa943f02ec50f4b75a8a22e0c5ba822d17212f96873840a979b06e40db831a975f1b0c2c34b678c12161a428c1af10a12d4e5a98baf179a07b45a84b5397ca2d4c0f38b6697cb07940f98be4a8e30154043546f89fa13ac0ab546d8ae6085aa35c5390a6e157c2b08377062d51a69cf85d69893068c4cb4bfb8ad644ca5c2cbc309f213ec27e84eb18922e125bdcbfb16f6088c5c84bfb844208bc5fd4bb396ea2ecc1148bd0a8cf30141108b94a8cb068c4d054638d4a1c22a30c2fb10b1517e1178c6ca8bb231c4629220a8b71694a2cc03b22655146a28822f045630e2a2bc07328ab1e2c3de54538ae618d2a28cbbf04622f42624c22f1891513e27d855f09d61dbca26c6af0e11512e2af86b30edd09d63548274a86344c468954298abe1584a18944b28562846a148a10a89750c42af856113f22b34a24c35d1581222e2ca888aa88f17cc10454458c7e2ac259dc64d1675510e2e4916ca883016c0ec543f957a1d8455a4951953602e44a8543d8be2187aa0fc35106c62a32548c55f0ac24db44fa941f152150ee22b90cca8731d8c55c54378072022a5ffc05503b92e7e02a81d8948301544f1c5c303b9276e4ed89e306be29024edc36506c2276a4efc0bb016e277a5cccb9f1732096c5ff4b9f84a2093c5cf543587c212aaa18c561286250ce1a8834b068a27daa18c55f0ac250c4562834313f950c62af8561067e0d24502542fa6ee02a2a16c795015150ae1b1835713fd506e025941aa8530d545715427849e026410454258eca1d9c5a454238b6e1762a10c04d04b2506aa0fc355152d507626993e4a83716ec0ea536d8abe15849b654198ce64faaa0bc6270b0d505604e866ea827176442687c8a8232784a07c9970342250aa06c5c92231139628c870a858b0a941548ede85870b1427282c2a817145428c808ca813051c9b9540780620ec488f80aaa80b00a485c540380c2016c23954018bfa08e440a53ff8b2e4fec889861ea7fb16dc2c893a127f51a5e2fb85c90d2e11a433553fb805e42e29fcc401225d4fde40c878c9c8f4fdc72382af1d594fde14c82971c494fd63268742a7e7140c92d8754a7e34fc472c8ec7053a3f029f8d3f11c9a0aa475a53f185220a4c71653efa7de0aa41498eb8a7df3b2c14e8fc2a7db11fc2418b16a7d717dc31853e980a6051c9eb53e781a643729f2c4070b4600f41e553e38a020fec0ab53e1810a227c0ab85e70a020f3420641078b3e169c381409b820e026c01153238e2a4c8a08fc5130102047c0ab53df823a4a229eec03d0b46101c1e453db84764ef29ecc1cf06c23cca794c2650cd132e608e84d6994732e47648e8d03d2328a65ccf2903c607bc65c4f2999c6079479c4cd59d6206346e24caf99aa07cc0f38cae99ab3ca40f28cd4a7af00e404653d589fe13bc24f840aa7a74f4c76b82211b294f4e112821f1a8d4f467ca8d6704563a829e7c10905194f169e793c51ac6088c6a053c584524f129e7cd991db608847cc4d6b9ad608941158ea49ad735ac10f8d4aa79b08a482c53cb839e28aa698c033006e00bc69853c9922623ec2418906a78f367c1108f9ca78b08bc74d53c3853e39f29e0d01505223bba6bcc6030429357e6af93c1044608846bc53c19d7208a469e4d5f9eee3a5c1178d5ea77f4efc9e08ebd055a388a9e0c2ab055239429dfcfc71c8e0ad475653bd8b560712958c175062e0c4c958819aa7771d643ad86e323e54ee606a80d30045) (ReplayFast.packedGroup 6 0x15142a095c9030d483e2c390e9241d57761ed88689a1b343477c81e51ec5576e2a18180abb3010420655d7823a0552aead1f10cb14b7e27792deaba720bc40f83f0a95352a43ab55d18b520f32ae7c16f17995736006856d0519572e87c80a1042d5726228873980821ce2ad3c3492b4d571e40187c8a527135c94991e8ab8b00fc0e152ef89364bba562c3511589570e0dc81b70625570601f950aab7f068c4e143f187a211f41f8523782560d7c91b55bd8b52169c0484883817a190c44147b189060f4405e87b0ab7716a431955b986de1d5a8d5c49b235556de2b98632ab6b05bc19a9342ab67150c0c255b18afe18ca3d8c3590c861ec2947c3d1251d568e19895a2ab5f0ca439a556f8a9a55ba663c05d198d56b63558636a5db145c2528412a593153c9644ab1a5da112a4accab101722562ad5c4a7089956a6891861eab4f0d3454555a58836126c22755a38c2a1472ad0c4ff0ea94bce23e92f2ab3f05bc8e4530186422bba1e1d3df0a26047465c816d02d60f0c01192212601567630a94e4ab3705bc9a155998676565e316844e91071a44441845eab2b153c39a85210871564e19694e4ab2332e4a6b811d007a0552a24c3632891202e20c880aab1f0eb456b558d866e061aac5c5a90789562628b811d077e52fcac0ccb9074a5602ac3c1cf156d561619b817eab070f5424f94caab0343849ef557f86e655f67f08e6d053a3bbaabdc7790f2555e63038426aaef412c21b8d949017120422d47d78fae202aabac5690cd545d61d39174a9cf0cbca735573891a538aab8c7910f0d55be08a883ea1f343e441b556d88fe27323e0c85100961f02aadc52f2ab555ae1a8834d157155a6371875caacf0d341a48a8eaacb11fc05e94e0aac719bca9f816d0a8d149e4188526aac3558456f835115e155861a1835d1621557e0d189b2aa0b1984a82555d834626eaaadc545030d55660d189d0aaaf0a746b95555a00a0abc7674e479c8e3b047dd829d1ca92006400922aaaa7550c29d8478aaa307741ed85c908f154c62b49530a92716042be83a929253c0e2bb83a70afa0ea4781554f95ba0d7c55c554d847218da4cac05101ad249e4ca806b124d4b8e02192e2aa970f1c020817eaa9300fc8a8550f807e543aaa3c56b0ada1c82a39d473117555161ee8504aa8707648b6805f22c955061758f8eaa7f028c10d553d87b245caa9dc36506c62a3aa9cc3390c6d54dea7e89d2a95752ac44b524b87fe492aa9ac7cf063554ce2d485fb0c6154c62b98630aa5f00fc091552d8e2620faa95c72d215954a605c845aaa4f01440435525872a1d5aa91d02b1d9607cc6725521848218daa8fd3ef1cb638bca8ec2911c9d546e389871115e15466275854689b7169c2d484daaa2f15b42bd8630aa2b0c9c4dd47838ab61e0aa89c64d01761172a88ccb70635543e2d59132a5e3032c978550d841a0c62a85c5af22a154261938ac2aa0f541c1ae83651529541e5788359157154162508474aa070f7423c55018aa6151aa7fc1ff135153f60d08982a9f70da486954f9911e473c90b54f78c4a161aa7ac3692579466e973919aa9e7034487854f186d603440cd52d788224b5c20754ef8b524d72a28c3d528a153b602a808aa9d74fac3f58630a9d3157c38d90f90631539e30d851ca97b144ca5e42f783fe0bdaa5bc16f066e0612562c34906862b12a19d433296e2812a72c38d245e1472a71c64329c2220c34754e18c861172a6fc0090016035a738d0a51ce2130c84854dd8232048401154db82da06127bbcf771f3e3f7417590429eef536c7cc82e71eed536e17682e91f9d53661d384bb0a094e1600d84bf2709535e65c8513252652f296cc4f125b153566dd829f1af9534e80f9035086e363a087c12f021d49b6277926ca9a304cc03154cf8a5e15140c054cd82da108c052524d89da4932a5bc343296d532e209840d2993168c1e654c7823a242448691bca98b3eac7f582eb20bd530e4bf81a514415306246847f12f501e645087fb05e901de03b800100f1484e3a2921308b91e0e0b38782823f32e4a5e811f252552fe099807f02ad52f608e9120a977127c95654b98dc20a229a6c54b269952de19f834513f952d64c481a512514ffe11793fea70f153c9c35479813a084a236c52d08d90fbe28483eea18f167c863542b8bfa51e2a0fc34b28554f8e1b2941ea3531b5c8d4536b826a065a162c2ad05894da627693e2a5fb4dac39d9368a3131d848c446b78aaa4bf225bc4b70d6d22260d28888910b0b444424d9d8abe367239cc5ad0e710bce38882f2a8c3090ca3053f380be4fcaa04c05328114f9e21193e6a96700ec0e154b18aaa4aa2962c50b258921e62af8878838306b40e041db8062076aa57c6bf0af615d433586c10eb952b60989202a74b11dc23a83dd274952ae43f8692a9531b8c37091f30cb21d628b9c4b922e5529e2a3846d813e11b2a52c05707f20f7aa51c175032d5286098815d23a648826cec4bb074e146436e85049a2f0c8c9c348d986820cfc46c4c11a00235fc21b8ffa923b142c4864903874a32e42c085770ade1b4428c890318224bfc68b81590bda140c384490384d205bc19a9343074a32e4008856f22a21604368857d0c62098c46588d79b3a235c15382b11d95235e800906b05563b6a465c8cb11ae240c30b891c9b3b)))) (q (q (ReplayFast.packedGroup 6 0xe441cb83950e0a5b3c53982631466255c72a92812d5a26a4b1b8a8f25be0b3c03296531f8e5b2614d9646ad5b0b740338fc7053633a4b2996469f8f3f1c66682b12ca63ab2940d6cf14e6098c4ab83952d925b4c94091dd135206844f88367050d39561c883951caa5b3c5398397072a0e4419e82412d9a2adcb5690050e4a4002b67c397072a1c141c8821d2d9e446c72ad6d12daa3954b6996d7adae0a541558eaeadaf3b0414f8fba9cab0e441ca96cd1ca95b561ca83912da2399cb2396d3ad921f3ab68c2c511024012b67c331156d5b2635e83950d7e0e5c38385152c6e26a438285750ada5b24b6781c504ca17b2b67c395072e1afc35e919d156658dc4d481150e0a15d42b683911cbe04240918039146604ec383919d0a2a2acc0918aa70bda010403686b10d52337c22683ad155558d60aa926d23ba1394b1b812f0b4232dcb1a8e46ad9b2a3cb65c2cf14655b2616e8a32aa1b008c0bb950cad8f54fc2d09490ad8b01ec042814b261d5b0e34e96a6ad7b0534b5e56c182de0c1c87c56bf847e52cab5ec03901ee549ab5dc2ff0519528e2cb822f27f5482609894a28e7f20ac8e7920909c61cfab5cc36707415ade2b485c30da21c22b5ac2cf246d5ace0e78f428137026c0ce407984f201e492a56b1989a550c7ae42f78e260ca417b56af87220e741cc9014a5771c4495d56ada00e0e5482456ab89c61182951d2a30b0d5aa603081dcad4f223438b936cad4b22743a048018e262002b51c71304f20c9c40056a1839e20143f782c2ad3f0cb4166838ca1bf0b84803407f826601fc86f569d8c52161a949d10325255a6e2cf8704ad331c6c19d458d8d0216328b0d16110ad5a5e36e875a96cf1d3c3364973897612f429d853d16cd25065868b110ec22c3a493c927128201b40338972924f249c4e056958b460f2ab49c5f3284d5a4621883e707615a3e11f81c4ad1b025c105c5f304155a2e2e19686ad1318b4226568783be077402f850484eb090c13a568595ea121458056838026002c0454fd3829a05fa728d6851fa65a0c15882971ca15a16b4296871dbe0a84757568785320acc75e56859c46389c14d8e32ad073f4c724829f1ccd3f4e15a82af053a3f4a9e2c0130016021a6b5d3c51ad608c41138d3aad0319e4a1e545580565154039567f8132344c061879d0fa559f60ea8005041159ee3b19604acf31d84625567786724752a96c54d2a5959d68e79322ace71b5c0958167064a1c5413c921ca60f184ca7152798bba49e20acc159260e055208fc5132b120f0c08f5671823a4df2b37d66f05520a747e4566f9cc20a44729566d94f2069c4a552d7acc64b5c2595345a68a258ab35d4b5137d59a6b34966b1c6a0a6475f566b855e0a5c72956699dc239a414e8fd4accf33ec1f59054accb0f5c20856638a2a12cab30c2851916042c0ab565f886e4ffaa2ad455038159763208f58acb7027410d565986da05d495e90d30a062e440cf53f78b1e0fac03b93f70761595e1cc9048acab04c48fa409b8a320b840ae815900a200e404d565380760722b28c8a5039e1f7ab27c6bd050d49e693c934cab2f059c0958355031d12662aa841b0932565a86ed5b50aa612e42b0816921ea475493b94dd0672032420f90dd2c5e151ab26c049004e038c039564b8b1616e41f686830bb159262c788510762204c3e142198c0a0862b23d6471d7a3f4c1518fc6ac8f591c76f82912009591e14782971d9d57c60aa815d023613dc27e81332be129660d98a5922a14cb62b081692659591613c82cf1e3d590e16781cf04f23c7ab20d603182d58fe08d817eac7b49fc9c8838f235958ee0e78260ac73004c0ee56378a321c1ab1ac03b22a158ce04a80ac9a6334c4b198d2d006a3512b19c02d006238aa712ce2505423b3ab18c169033558be3028214aa8f1aecaa386d0ac5b39f481d82a91e2558ae25c84bd0da14cd61a79334ac5305a419a8184ac4f14040cb4f5986c2073c7ac56258e361d52b11c16f125958861f583b0ac3f0c24337561d80b2017428281510a2249d2b0dc285050e00542ba81dc9cbf395472f82b11c4954fe17084e4a36b20fc26f91b48c0f181c10b54e18bd2178c8f943c18d9e14441e0543388fe5382562cac52865345e3b38d1688db150c23650c78a2a431aa99c43f2a654d36284934ca97f145ca5f536b82e24daa85dc6072a7d078618490bb03c2086a950c47d254121be0c4886ea397570c8e54d178a9e345ab0cd5bb0895585e20e8608ac2b1af43684a4580ce291295bc4ed256d584e2f183d70815074e0e98ce0ac2312fc091560f8b5e1b42b06c6cb2b45582e0108011024554be084952e94b300442c34941928201a452c545189a65142b04c5a70da1581e39782a70e6958163888734ac0712fc25e8288a487129492156018ed20b8c92855ff85ae224aafec51109b1514695284508bcf127ca2845e18bce1782afdc0e31a0957e61ac8ac08bc317842c355f7894e5662afac41f014957ce316844f089a1074a9f8875048d4cb625d932cabe343842a355ef8b8e19aaaf6c0e31b2d57ae228844d083612c2af4ceab1e1a08a46a84ae1864a2b82af3c5ad08a156360b7958cab5f1c4c30a95aeabcb106c24c844ea45b1574916497d817a25f2af1d05f0e5a429aaf0c81310bd577e20d8497260557262a0844f0946) (q (ReplayFast.packedGroup 6 0xd1c094806d0a9a068cb3689e5257e05a487880d114ee02d4a208a81009e1f843d48823028a044493b972914fd013e1e8855700da04a40e788cd11a2234c46786dd04c2097431e864b0c8e080c97285cf23e61624027814505030444a67404f896a073c3d087a30f4e1fbc02788470bba1f2c16186d503ee0a043bd80370066131a4c3ca870a3247dc8d782cb2a0a267c4ce89870e260d4c13c8327039e5de2a82d1af0a220b2c53a8a771506073c1a98279258a1fdc161438faede1d7c932838f14e549962af94432a861dfe29e92e4871f5dbc36e8a2b05961d7cbb9833d071e53d4b12836d14f218f4bb48661059329d44f28a81039e04aca8282610fc21f743d9877f0fe6063c16485232d550e3ebb98a2b24ca0e3c53a8a8714ee38e60e7863b84f20c9c7908287191618ec35e8e391d0a0ad47a75265aee65dbc3af8a792ed228ac53c8a75150e29dc0e783232e864b9438b833b050e4992ba1c6dd0ea2198432e8a79150e29dc1918a750abe0b8c19d8bdf04f25d0c79096c52cc15dcebb78a2b0ebe5ccc9d68a752ee629dabb8c1cf2ee15dce0e79772af0715142978184af0300e4091577f80820f1abbed24b0e055dbebb7976714f15dee0a690e708215dbe53a8a892ede0d84539576f950e2a24bb789e52ef629d417089a1025228ac53995ff0fe217749628a830aa658a2bbdc56114ea0b844d0812915121b5c51582cb14ee09e416387f10bba4b1454184b90a2229ccaa181cf072a4e5c1428f22aedf29d417089a102521b5c51582cb06c62a1c3888761150a5dbc53b921d84f2059c193921caedf2684165937d86c61c4409486d72ede2a0c53995ff0fe6228c3a3863d0c9a2a0446988cf26fa048408c81a11296128497893a4aedf04a4962883b0fde5dbabbcc1672437486c16155a1a2da510c2e5875aaa0b02d405b80bd12962a04330950510d21504ad0577782a205242825775833a066c281854527115dce13c977186a63c8abb7c89314e546c68d88144aedb10d49ff51df867e477abb5c6d702560d241908715243f09e490f5769950e1d9c5425767950e1d8c54457658b3e1a54319576385f20a1abb0c24b009a440405f879d0f8d5d7e2c783e50cfa0ec4af085d4aebb17dc34c92a4aeb717dc34c8634aeb31a0c1f681f50bb55d5e2db85d910ba450412688508f3f19e42dd84570186194c401879e8ee306c404c80490ee159262898090a82707b42dc83eb00561654b2488510c2e504abaac84d0bb145a601a916883af012c2dc81ed03ad5d4e029814b010d5d469f28407297a023a03ac8190f1a01d28cac6a923291dce2dc8772ae9f4f3c87e8180ae9b00f498a574b8af6169c19d86d10aa605bc89e574989fe1c0a4b8c43301e225c2ba3c7032e8b1b6c1444275873209d2ba1c757072a09aaba0d5e10bb5535ea6b83c6a573145495c5735ae6a4d32b9fd2970a095cf6416882f0bba1fcc94ed2450991491e326929c9b3b04c46ce48358dba491a0fbc1cf03ed1f8e3f18834ae7705a493b57398aa60474289963cae6f019428c8156ae6b20ec41592f2ae671b7495e573185c61c1ab97c6dd257d5cb63268746ae574d642f65729875a0fc241fc54d0a1220fab93c601084d4dee38984b526f64c9ab92c37124fd5c8e8de8180ae431454385571f8b461c0ab8ed0c10a0613c4b188169019a0344937866b2e3715a42de86d10e0549ae28a926aacef1554b3b5719825e4772b8bd2d902b95c562aa816925ce0602b89c3c32b12535ab88d2df2c6d5c3e1ad864d0e2a1d1ab86c51508255c2e234866cae131554a5b57078aaa56cc2285705a7564eba4a3c94512921d844a357038a0a0fec0ae4a3b94de0d6c1b08a3aae031d8453656218b1e5882b7fc1750e360db418c56fd81de02a2b3ec5bb0bea0934b3e56fba282445c880856510ad5be627c84ed0a0213cc9ac83fb0bd95bde7cb8f4904963812b7ad6f51d1607b468656f5837607cc68647738ee60752778c1f307d63bc285bc02b216d55a68b694432ad15bceb5386b4ade341bc7ce824d1ea15bbe3218260a59b04cc96656ed85223fc2b75c017003a0362b74d13104115b9e25e828cadcb0d54b5156e380aa50dab70c131032d5b7e36596a2adbb046c0c056db82de0602b6cc61329c9569e04f80d8a21308bc88494a293ef569cb6c89f70682279ab6cc33f068e27a2b6ac00510321e3403856d3a23e02c2b66c3eb280d5ab609990faab4f0d0cad355b7886e501a549c5692b6d2a3654989eb06aa2a32545c2ed04920b0454555ef8a0a438caf756358d6609c2a50d62f1af21d522dfc5bf26b243bc28883caa187528486190570cea4162a50d05b20c61a0c8344e55867a0e541cb83911caa528454a836906ce2ae44f8963514e6099455a8a33151e04ac36b8ab70ec2485c45187f3059e401c163829705323b44ae08e60ac6b2adc19896cd072a0e4472a94a1152a2adc519821d06ce27c41b48ab9072e401c3b08ab504d2255c0d089a9037a5ab4b1a54a1951e2adca50839102fd528617294a11ca95b4616b8067028952868a194a0ad97401c77081e31ea152861c88395064e09e4b658fbaa53304c40ae94a101ee4a62b67c69f2d4d5ab69b88ec0aa5704740bf50b1aa5642c2aaac1ef03d23a12940cf4703c63b5a72fc761156d220672f88812aa93f1e1588eac9cab) (ReplayFast.packedGroup 6 0x20ec21c872509894cde2a78167074a32e49bd890ca5e7153c1d28d17111e32e43c184b51219135e8dd88c111fe135c489905324f3069445944d7874a116c45d8cb9121a46ec4608167068615f42c085850aee15bc99f88e509ae245a8ddc45b117615841728d9d097605a48dd88ff0aaa524a8ddcd9d11ca0c841d28cb9121a246c2a589171e331b2c8df48d985a60e3226bc54d2dbd116e48383a508b6245c48687130646144446a85530d8a135c46c88e502220b6c13c888711be04a43f287ef0ff220ac16382c305ea0bc4271824b0a460934230445b922e16042c2856f237615f42bb890728ee4cfc489816905ca0e9400f80190ec6246c10d88df03ba069c459905311fe116c98688fa88b710641e8847d075a4bcc31e936d0a5e49e4416845b04a6096478c52f3875a142cb9a92f3027a574a8ddd1bb28ed47160338cfaa37746ec48d890723761604172857d122e1c849968553123a15542a48323121a23fc25a9375122623942ab91c507a2069c47d88b3261b12a499b51c582524c3492a51bb834623048dd89170e263d9a8ddc90d0abe1444bc58111074a0ea425d816911aa154c2a386c50e1e245c472832305aa0cfc8dd82790fca1fa43fc8895238a0bd2bc5c3a528fd3d9e285832d2add3b3e9df8f6705260a7476757898aee00640ee578781b243c2bc2c2e112055de629e85370a09444e2f885970c3a444ca024b079a7e35841118d888caf2ae41a08af08cab2c1c3218aa28acb19542b28656a9ef08fc8a3462b8c5653dabb9c8030fa95dbe11b826c8f3f17c43cf5769a27a4792bb3c5af2c295d0e11a9458ae5318dc2fb86330ad216a48f3866aa4a7090488d4a2faa161c0a4d2c3d1075a10641f8925308b5262e4d2898b00d228ba4d2c06700d62692b8ec16926855bf69f78e5aa6934d2410b857b0511586e7a0961b1f911cfe31f873ead570d5c36b95ff24a959ee452883125e55886232866cabff4d048ecc12904f24762abac11d2515492e020924aa27344e405455058a2244829bac47f0c261c44b3d863f0e7e223a96ac6132165481627787549c7317dcaba92d48c774edc9b7415f82be0c72164c09f1329013e5158e390c76013c3af9205059258dc36d926d25be29d4a2d87cf059e5414992cf3f1d060a7c78f521d82564872164c2c9151218ec9928a752ece29e4a3d813113ca0d8c902804f02aa516c0978a2b1c7232dc1678e4726ea4df4a82c1cf14e54df6741829d1e3d4dd61c88e5690471534411532585922a249b88a2b1c72013cbb38a7914e629d48ae90c8a40b28ac71c82c915125d9c53c863b009e1d7ca9f87050db649b453a93710f9e29cc864c1cf059e4f647418f1f07220a5c7984e39a1921d7c02782c90c7614645438a890ec22a144cf8e38a1931d7c02782c90c7614645438a890ec22a144cf976714f254fc28181dd00aa057271cc1dd148204cc0ae499f8dbe177c385499d839e0d8432680bb04c1261e2ae8504919b04a4aff463b9456268431d89e5024e2a1c1648a8914e6261c4668a82930f18ec16489a1150e5d9c53c804f0ebe14444ce870b14e60b744f282c915121d84542804f14ea45bc4c3499d8592144425c8a7305ba27945438a890ec22a14bb38a79009e13ec53a9543130f4df41bc93d8919b0b74962883b0fde224c53a4847822205fa31dc9a1145629d416b82c9151204a42b08a872ece29e40278a73039e57fc3f885dd258a2a0c25c8511108e550c53b93d9072218ea423c2c92ece29e41b381751512013c3af9205033629d43858c8f05a228ac9ec8a72905f1fbc864481f812a5bf2164c2c9150d1e9e37082868f4300acb10448586d60e8222fc019004204e4a6c43598d96045496282d126e90b26027875f0592494438287a7134229cc515845f2ed229e48d791f714ee27941ac82dd145645bc539804f090a073c53a44859e7e3ccc39383911e61117e027875f05921e8438242c98f4e2684164894b08be019c515445f88be1e9c4d082c91296211c0d38a7911a6233c36e804f0ebe23343ab87190e2e121454093170b421c2c8fb86d4890b1b74027875f08aa068433589e50b7a47dc385445f908e18f4164894b0f4e268453986dd009e1d7c8e8866114fa2a0428683d10176121422f882d105e177440f92c507e62a0c2e888d18a221c2a423c7a713420b244a5875f2d2e069c42389a0919b5da4423ca7906d61b560d089e485931b74027875f059215a42ba86d10a221c2c2de96250da90b265158a73228e0b2453c91af14ee211c53a916d1c71211e8a382c914f246bc5158a73108e2a1453b87a713420b7446988cf0dba013c3af83912d2e1d5cbae87190e2e47cc335971d0b5a479c4f28a7f06b2184c8074847a28e0b241348a78859328ac3d389a105ba29cc46988cf0dba013c3af837b2ed20cb48e88a7d00da0b2476096cf1ffe079c7988bff19b50b2636e969906764b943ab836d0c7a198419e82c89047142426447a78ebe013c36e96370f4e5da453c91af0a321b523d4d55519651b565158a7514ee29cc027875f2c9e1b523d3c6dd009e1d7c27287a191a6233cb6746d5839e0b3c13c92651e3d192e2aa8647894a113a1c7c6dd2d2e4c943ab42038a8a0662027c38f0a322684515838f14e61d7cbb7898714f2144428a87010a0e13c427686dd05962a1c53a8a7d1506))) (q (ReplayFast.packedGroup 6 0x2fac1cc82b117d95e5e60097752f2e2fe4bccc22f16f15e5e600947517d6013c3798c02a63f12f425d859f263d5e5634c97938bee19aabc8c53f0a560602a3ac4bd05460aa4155829117da2e9c6008be928ea4f3c5f7977517f22de41178337066a0e0453c578f8a7e14ac0c25475897a12fca3a55198a7612e42958ab1078d12462749518862b0ec418a8490af1b155422747918f2202aa3cfc0e70f3d194e2dd94212b8e194a3e3c45728421f1c3ce80c2a74316dc01481f307da4e8485c53ff83e24ffab76c2ab2dd95e2e2859294af0b10dc62857758b4e58aabb5c5690ad619a2bb2c43518a9540625c9500ae3f006400f80d6adaf0b1417c88c2a433142490c5647962e12344ba475389fe1d4c2384e339c6636a484a8435213125c61f3897088d71574279846b0a8d399e814905f054e42aa719ce33214e10cc6db4e33886210dc6d648819b0a5c7c6c442c5910238cc1628e270556399a57bcaf7075a2c2a7e3cfc72dae591ab8fc4311b055b2600a801b01ad3f1eb648fc6a2f719a48cb917aae0357ac2594e3391020b1415182a71c654c561f0931488a717d41268452adbf1b741bb4453a836114c104430d861e0c32b63c02701e201ca3cfc04d04b202543cf531b9b363b74117906892fb05d498d495992b202dc4be56b9878a4c2cb8f56919caa49fab44c3eb076559fe351938aace7094cb3f4a8d93ee2a329fbc02b27ed574e1aa9672a63300dc98c55ad86d65dd2abcc2cd2ed555ce19a96b8aac71654b4853358dba5b1a8adc76526690ed62ce83b4847708ec8ad54e98bee5d92a71c2432b5942de03290b6a2d316648b44f039e060222236c53b08d9527601d950aa937028cabc46078146181a1e0c55107814ca69948088a90b52140445497a23215cc40a54938c06558a9f0c4a927c1523623f94e2a91302ecab9547d82f253a294fc54b253d4c9e2a69326a8930d44a2443b5806e0ed2a28c6df0b861392468c8d10da14f262aa855307994efe04b96d2a633167498c81c0a76b015492d53898b2e42e29bdd33726ee528a99bc02f086a039c056410d86020434876532d9d9207b474152dd853a0a8478952d594d64aeeb808a6ea5430b0475652098ac2151c27b8198a37715ec2b586d0a0a724a44e8848d138d3de60db800b003e027420a4f59a8f2084c0b9819a9e3324a424589c29d9f165ca024e718f321e3a712c767069e4aea6efc4ff2e193776170851925b935ae8b69770923b1544a284907a146429c33a90a8918f12eca4948b7874a0e9c20580f908211d16326834f0e8922b68f68503242119c62a688b6811322b40448907003e15dc00c88eb0ce2246c46f80df03ba230447280bd0e36157c1d484bb02de151c2a9890d122e16042b786d10d96231c6ef4671923a1cec45688c1120e15f400f85770032237c06f867111ca077405e8ddd118f073c463491d920e193446f48b7865a3c62456c089116e23ac48e88ad1175247645b88b3034e23dc04488eb06ce05d445b801f003203640cd48b78112241c2be8577003222dc47588f706ce46bc48d88e511be19c40ee864d1eb2231a45bc9070112247445b873b0afa15dc47288df0ce21b5c1a5864d08521cec1bd857d0ade245c3b18711254223ec98689130c621dbc96a48b791d622dc47f491d8112246c48e88ea99131b743b4962498d3145420843f38ba60fca52cc55128f9247636e890f276a47b2487c6dd0ed24afa45bc57d0ade414ca4d97090c6522b600f801901b248223d8c50f2761117e7868db704423ed222dc4a72d110e4e19e927e851b059c3d84089916e1b7422f80e10726116c17280110afa16040108585074e15dc2b7801911ee22ec3b588ad06d64e2414680890a2a5de44878913267e021c47285770032231c0ee8067197e34141608cd8921f14541d28011074e4cac2f597530821022622f80e1116e116c47b8907072622b41b588e51176004400f8019011223ec03480d911be02ec1a98c88916f0e4c22f80e105ca15f42c089170e4222dc2a4932d28e522de1c988bb08be0384a398327265a154c472890d123a0b4413c86cb022a0ae2456c0e128e5117e45991bb115a246c13188b7072609a422f48c39d9e4efc14a829f1c49117e2be856f0c721b743b5855f074a00442c080210b0a15dc33588cb0eb60dac22f85110a2a048c36893c90956429c738933f121d22de82993b50ed64b94a4e854506724d0a45ac555291922b622d88ad11ed22be2a78916915b237c39d8393120e15f42bb864d0ce222b4457857d05ca007c10d858100420a3445b88b504f23de245ac1ff04c622d2457c90706b6230c47248ad872622b41ad8907115e230e36b95ff2e1d1316a448d6a872746ec17082e500421604472828d098a14641d280110afa15bc65c8a59067244cc36894910e424cdc461839326ea31a21c9c2e50042160414684fb0e0e0e4c13c8c0ea66f04c499b4a598afa15dc8dd88e526f60b8417280210b020a342b7827914b23f1eb2394871f8e5b5aa43d647054e5b5a9bdc3a5292d230e1aa835711854dd61d484bb227705ec89d5337803e0064bc352f38da21c128ddc45b11ed135e3b59696898b116cbc288f688b746ec460845b120e155c1d288bb09ae106448b81a511664bcc489948711f611f499b84c519722432262c54f096a0eb42848783104a) (q (ReplayFast.packedGroup 6 0x17841318637171e10c453dcb1914f6185458d45e1964623e457a93ed163a03449788a1303465b744e1400f8a0a14ac07d80f70a76003c206844b0bc231bc5c58b4d171e2e242188b8c98df5de4282800f01ee03ec20685e10a7614ac225826704d231bc02792db172e2be458b97a918aa0f9c5b457a9809e1d7c114806f17221d54bbfcb310ec62cba96dc52b01f614fc62f822f179257140c04c6f972e318c3578c6f18a22d8462e83eb162d31be6378b5f18a60fb458b4c6f971a2d941f28b1698c72e5c62c8b6d18c62e361f38b168bc303ec29582670ce603dc29f86ab0d325004354806f0bc216ac899803f0301178629d852b089617845c58b4d17122dcc5c683e703e6296a2f0c5e1009e08845a78bc9178a0f9c2198b168bc331645eb8b6d18c631bc632822107ce07cc9fe400f8a0a14ac07d80f70a7e14ec25c94d92ef2003c22786a90b52104c96383ca801f099c87280f701f65dfc0078ba725b601bcbd4822904422f3a007c53b097a12e434f86a90b464b6c1e283cd0c12003c2f0577f84ce439407d80f7009e28acbbf8413191e1abc51c52db897203ec29d852b089e099c07b88150ad64b6c1e257a9969a2e3c5b98223009e28ac5c981f30d5e2e32bd3c55f0aba19b23e0c0270f815e96b158702af472a7455a97a18ece2ada5d7c1b72c3e2ebabcfd1bd02fd5e762888504af3715449395799ab8205fa886c69f072e44328acc05922b15e5e6d680ef1a295e1628a840caecb3ea46d582211df509162d5824521794046a219010ae3f510470656e7858a4f3c7e3561999f233ec3928cf4ab173e741248f50a7474124ac58fd48cb31c5c38c86592745486e16782792435562e1768f9ca4370d4c0e7921aaac704440aa966f2ca652ae76882931d7d2f9e5f38cb2a8eb184c586542d84f22b22953c511254d4fde1d38089290a5c7c3308478a54f4a9c3678702a38309e48e05331a01e19d48084bfd89e22ff4920531f8e2e5a5ca4a93350e614a9e2d185a1012144c62a2852f0a22467438585bd16c5300e1548eb0980300340454bfd8b421c2a5fcca3f04f2291a5f3cbe71e912fde910815697eb142c15c4bf38d66103a5f7c03f03912fb612582531e992faeb0c863697d31fe44024be783e63a125edc4bf2dcd2ec630994ab1a2d2e5e5cb978518bd28e65f38bd703ca2db24ecca3906c627625d3c4b909e613a4ae8958b007a104a5cbc4332ec92d5689880ac938350b43e94973886e4fda4a3c4f709d20572037c4bd097e0a240378bb1128e08fc5f68be900de2ec414c829b174e5704600494780de2ec48a38c01128e01bcae28bb0928f01bc5d8853f0a56251c5fb85a52d1e061a4a3cba700de2ec48728bf30986251c27b84e902ae13cc27489470ba210445aa8bf307d612e409e89c0928f01bc5d894b300de2ec44b995c11802251c5f5823f054e2fb24b9c06f176214fc2958973128e01bc5d884f509d25164a2d8b798b5e1c224a3c06f176252cc0378bb1128e14fc2958973847e061a4a3c03b097212fc0a681228c1f00f4ae845678b22079c2dc85d880df51d45f5806f0c1e5e4225dc3e1011d01be5bc8bf516aa01bc5cb80eb009200a425d83e10ace515c953456792e64cc45aa44bb8ace2de45fa8b5500de2e5c075804912e6087425d8bf307ce4cc4a2a44bba8ea2fac4b986f7180212e4b4a8041056a2e9a037cb7917ea25cc5aa8029191e2f6c0f2804b254e1ef43c584bb01c201bc039813d07c20f9c5d38bf30082546225dcb5512e6323c5ed81e5128e00a495387bf0efa1ef440b8b7917ea159c10e853d0a7612f425d84b909e609cc354869f17f22ff423886090b2e558cb4096eb0bc22fcc2149148928f2de45fa947517d62d542b3853d09ea0e541cf826304ca300c3ab80f5128d2de6a3a8beb12e62d5429f853d09ea1ac45bc80fb191e45dc5ed8bef03ca09cc1cf83990eae0c6451dca3b14652de65aa856728ea2fac29f84f7172e2de41ca8263032e2fbc074818d12612de64b986b104e62d545cb897301c22de404a931f266307948b78bdaa63f2d540148567043a50bc953497397ee4c7c4b98b54a63f2d5401481f3254e1efc42687bd0f161e542c88567043a5e5c5fa931f17fa4cc4039804900962e5ca068bdaa6631a8c1f08b792f3210a40568095172e03ec998579996aa0fac5f983e12eff12e4bbf9790a63f51d45f58b55005216440f992a70f7a1e2c3df884d2f2e2fd42db9799263e2fe433a85d6af3316dcbcb8bf500e61764024867b172e300c07d839f21e55e5e1f680730092012c5cb8bdb223250342da8bfd0cfa1762353c59f0d4e17b298fc4b907c20fac5f984432b154a9e2b3821d28ea2fac85c859b0b22300437b8bf692e703bc5bc490b8b7a4c7a307c4b9097e18360a697808acf25cc2b386ab2f39159ea3a8beb2f3625cc37e8bf70c1e5e5c5fc97990d8e18342b392a68c1f16dc5fe86a104d9183630685f10c1e2ff43508a848acf5e5c2cd81ad0972159c365890aa54f51d45f5979b12e61bf45fb97970b3614ec25c852b0f6e2174bcf81e703e62f6c5aa93b517fa19d42ea83e12f421dbc3598bf507ca2fcc01e8ab1254d5e864b987692f395e7ea518b78af332fe4bcc8a8692e75e5cbce86c509d213d46018703247a1aa42f28bf90e4a1a7c48a8972af3b09b4bcdd79728ea) (ReplayFast.packedGroup 6 0x2f525b5cb6b1da20a7c81d538f809616e49c7523f875248fa9bdc52d0a62029296dc3a7075211c4044527189da5d22937cb910c0e11ca307c60f081548662a59218a47f0e9c91f8088a40b4814a8389f106b6289a923c73d157148fe2508472a40b541c5004c7f842651e405081968c7700eca2d936f0e09024631d80908d2b17dc34a8c7ea3df5474b7e5195acde52ac71a518997722f4c5ed915f852a2ed2886d62d1cc3398415582ad1c69398673082b51da144268098e57056a3b0a601d1091806392a884c291052638a27cfcfc3053e40ca731c419253d377635c8a2a98bb1b74b904c57a40a550a3fdc05101b603640b9925727891ebe8b28bfe8d73098c1328c5d0d720da4b848c568d73098c4a18c5d0d7228cc05b8a4702ce0cf451f8bf92b2e1ebc3fd8a6d1c721c4c17a46b98d7227824edc0d310651ae662e8e5506d60d9c13286b914d6291c5378a3f067a190438a86d70e8e228c3f991d9132d1ae662e836707220e5c4ed9739026243c40b4856104c62f8ca3d8ddd0a32046c028808b030a14ac7cf8fc71cc61ae4b8184e49f3f5704b2987049cc73f1c368856b0b4e596c1234c638aea457a62ecf9f1cc6317413182652e12297c5369411146659c42a7875f13c229ac53486130d96318c388923f23113e7e62e839d1cc6276c132939702ea3e7c3ba8239046a235cb3b8a5f14d6184c536477586261dd418c4f9f82ea4e5c65b92290309398e62e839d13b6398c0bf8f9f2b8228cc51f8a4706a609e47e58fbd054e3f7a7cfc03f279e15b48a84e6398ba398c3b58a3a9cc731741ce89db1c72317e7fc8ed318be0aac15490472286398a71cca4718df0c9c5364c638ed629ba630c3271ff1317e7fc8ed305223f2a62ec9db06720e82629c6dd0ead276e4ed826304ca59dc6298c57946629ac4a18a3f14de297c53692d518ab19048d492491895314e4ed8399073e28b696591d493b7098c170941093b3276c4ec8a2c98a302040aa4c458a821d4423c4c318176491a04dc1310136495a610c55126112f8e143964f0d7e58da5e4c0d12c612eb60668b8d82d249ba5c0c13102ad2dde6be8ebf04423df25b5c291052a3c4a5a6d66b169a2dac0d08a0a96d759ac0d38b4c96d308bc9bd4a8d8a0613bc07e815c93ef27dc4ffca8d16d20d4c1af89fe96d357e44fc4b6596ca2da474e82291a852da611782231ac92d966d18ee904423e7a5b0cb07045208bc74c4b5b8a2a1b743b49270969f0b641c64b4dacd625b40d1893092fb0db44be40f980a211a407c8a60955319d4a1e4a7b8b2a00c41d84a61813a036250ac2e323a127b650a834f06a227b250acaa9069a28522f0c75d0d421d5a007c5050a7612e429580fb001e178453d8a6116e64b8c5ad844e94c329845a680412f212d3629f852b16c20602530c0f7169a03ec295853b02ae0574020951914c2104c2278c8f28022ddc03781e5169e28ac10f8b81073209b25a7c53f0a562d9253dc5e10a0a14ac07d80f70a7e14ec53d8429089e50040378b5b2f220104a8c83e108262d8409d815d169e2d961218184969f323c07b80e10dfa2d945a78b6d0442013a5b2c097004e2d943c8c7910f0d2d96013807700e228e4025804f04422eb25b0c4b92c212d6e12090e4963316440f990b894f71784282852b01f603dc29f92c714c312e4a65951891fb17d412682088bc3003c07b80fb01c2141429d852b29b210342258b190bc231445b088fd04c6298462e83eb16b62e5c53d8c5e96b750040378b1b22322f8c0f68aad14563184110975b0b562f2258dc56928a52ab60f6824d0f81298613180fb01ee2d8429d852b089610345308b970b3e2d94bad8c6094c303ec6478be316362ab453081cf15b123f607b80fb0a0a17845b08c5129b2003c58c853b0a56112c20688fd162e0fac62e8b2d01ee03ec5b08c8f17c63144018853b0a56112c2068b5b18c22d9462f867718c62d8437e815d184205040f4899296cb323c5f1940100de2d7c5e4824124be15cc8ca4b5f812e0794110845296b703842de925f1792079488491ef18bd2c6e07d8c8f17c603dc5b08b1b0b7a497c5e481e514bd2c6e29d847118c22ca43218aaa91fb03dc07d85050bc22d8462894d9001e2c6429d852b0896103405a853f09722e5c21b88fd163623e457a8b5b16be033c06580d11426068cb9189c296bf2a9c58e8e39291a090c1c48c3096b714ec2388c61163a190c5534b1ba80201bc25c83eb075a31744848c8f12162f8c630824d156523f659183ad167d1786a6c8505001e2c6407d853b0a56112c07b840d0a7e12fc58d85e116b62d7c1f68c5311fa2e5c23e8489166a2444485847091fb03dc5af83ed18a603ec29d852b08962cb49f68af911fa2ca423880d11556242c50b8c55069a1a14622910d18b12d6e07d80f70a7614ac225843307ce0f945b28b2d01f614ec295844b01ee4fb457c88fd165211c40688aab1216285c5b4834d0d0a2d6c8868b6c9637098ca6c8505001e2c6407d853b0a56112c07b840d0a7e2dac5c68b1b18b12e360278b8d172e50040378221277a2f125c6cb2d14be23f458b85d30d0a19fc6298c551216315a5b5c0f708662e3458b83e516ca31bc5b68b2d11fa1a1433f8b6912162daa637c53f0a562c6e1ce8184963303ec29d852b089603dc206853f097e2e2c5a68b8907ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3c56f94750a9e4e1c836888f0dba58163c192cf0b52367c2179054aa43153cb024a07940e184c5075227b052489ca9082630c6d54869b193532a6218dca90920522f6412483786411ca9489ec14906d2d8a098cc10936326a648148248e550c8241bc6cf80f301ca417c9138e0cb05b401c77096cb03de4ed467d582b9446184c50b5821930625e43098980ad8b60845a296c5165d51d6a3a8af8b0436084542861314fd60a61ba92052091462e2b6918ab04f181439058259afe3b041108f7eb04735fc760822f2001608630a861b1659607eade97dab03b1c44ab7581b8c7e2abac0cd007072e3fe2c0bd4b3038600fc0aa5815a0e232dc7ea51b3a3661d02c09c3610e81604676d82911f9d2c4e58986150c2e2bf2589cb130c362beac07cedd1b3608847cd580d83760ada581c6d723524d04b5a4a49889e03fc20f922092d3148494f493b949224ec0368968949301a40338a48953f2a7c320863f15352a7e581864d153d30be5368adb156e0d840e78c2f20923d0c37f9542b017228c3f98892b0130d6c1b08ac2acaf098c1cf895f12ae0d84b2b55c785ba0b4451f52138c9a120405d9212a47f594c67d494f8112034491f8f02905f253c41745bb8bea012c2dd824d03aa571c328580783fe2b0c0e78a46b00b510c8b694410dc6065c2a28754afff002cbff5803a4621fd2c00c43720d95ffe20f8ab088935774224515ba2b60d3c44e4fc59bd23f141298f72933701a4035899aaffb01a4035898ea60f11fc983521d86aa4872b60c7692d81572631695c8a74b4b6c9d24aa98b162aa2b44c58f2d112da604a8b688caf08bc32b567f81f659faa43c2cb290d50ee33e943a928350944a0564b83da592abdbc71b2f6d2c660148b1894f710dc53d4bfd8a062ff2bfdc24127794cd63b5933488db14d4236577b81f6489a90fc355243d5c0e28b9702ad6f15d4b5b45bf8ad216fab58cc4f2d614c1e3b39306aeaf07b4bab56f382a25dea90ec71324395b0696d96f2ab9314bcae448358ed220d299bc3372d81195e04a9336868b0d1432b576181325d82a1dc25328755bd603296f49de30fb4778556f8a1655ba907d1750825194e22b82590ca505e60bc841f241d253e19f8347129d196e37095b8884349a45fb420f8cb6083c21057f988ce14125fbc13123a62fdaa22c3a707525112be1c3470ec65f0c17957c5a1d2057c2c35013a0263b0c14f8fbca82f0be464549f5a82e5f144fa42df8112128496d42d385be0b4abfbc5eb2fb15fd61ea9784afe72d0c3b18b4096772cec55d57f18d46417abf7c66126d959ee25c83c10aa24a8e87492a2a7eb1934b3d93f4a27f12e4ade913eafdb010c20757eb965a1d9c59757e9898a013abf3c1cf14d95f9656c8ab5039e29aabf1caab15a2073c52f57e188e6022216fc2d505be28fabefcaed0ece2bbabeecaf1157207fc5445613894a584abedd13d0c652696284847d13495f6604284a92e195f5e3b18a248c571b7c36d862aa82f0d3ca0b57d5859a0b6451f57d3869e0d2c54757d1886e3d1203bc5db271a01dabe7cadd14de073c55c57cda0ae3b5c0f38f46af9713c42818702868b0d3c1a28a94af932b743b18adaaf8f569c28251a7871a469c3a257c5869a0d1c4fe541786f60d2c9f189e6a56704cc03d815c8773505c226844f07724acab54c50522ca5aa28b8c70722e21c2abe1d1a7169d4a7640288070fde177494e57c18b3e4832a12d425168a1d8c5a357bf80925152bdec66124695eee29082f4a82f18bca0b528f87a211f41f7448389064a3a0e5c1cb042d08f611e8858840713bc2788202af730db486957b786da05d418e57b59456013ca6c57ab802a04bc987575f8b6e5d7a169c2d313654fde1d493f68407080c3ab42d385a6265a4adc5752f5525368f992e4905f256c1a0894c85833eec79882c11ff11f9629f819689c309e444382b90fca138426f882eaf673d243408f4aaf6303f422657afaa863cca5f4c2cd17d143be2d190ef2e555eb628a8702af5715ec33546918ba61a421f9c48307e55ea61f6938eae9328943b38a22ae472b643b38ada8d17184c34557218a824b92304c36d273510862108608adbb073c7ad56c58c2e2a1ab4ec5790afe19aab37c6dd2cd7041c967562d8e0a1b6c36856278b7a1c2aa54d6cf2929196632c94a8ac2358bc9724be9867e0c8413c838d17d20bd2b03c52f0a82112aafcc0850bd94a3e05e928eabbb188cb4e4b798b4a2de2a22c47901110d7636e875c80f30d740b3871500f1399e733905f20520a8c1528eff2b8239d203cc32700f14e560d3897ea38f471c9ca8ed9046235229cac22d045e365a8e3cdaf1e0208ac8304b3d83ce32c2286c7110dae04ac1b191c71142228c44887f30e5e1cd4b03939487e7143403683f2957f511459e8643157d51163209444ab4f0174279854708d6569a32fc65f2bb954760f38f30a9b333ec77081f320cd52ae6cf906d04523e729bec03901fd28f61148ce4931b28f416d82cd131928f651e82d1132138de9be8e36910310d44404e579cae3b0c14e8fbc96c309a406894ab0d3e1a8487884f10a0604c48e14b0796c23e2458382211d9552ae06884a108ea21a42a19626a8a714c418d52938a260534949415382a65b125b5cb6b1f923afc1558ff6976b2e8c5da82a117a550f65db8ba50542) (q (ReplayFast.packedGroup 6 0x4d8c9ab8641039e41bc328d4431ea110ae61f967108561ae43288e0d238a1b84a2084b31ea2417cb0297e4a38b5b240b783a128821dd47a8820d2f9e26546cf965701de33ea370c3952882401c7a896cb2fc607a40f592e3048233ec83384091c65194637086510966417cb0280ed13011b86824818d13e227ec1b08a268ca339541ca807f04de606c0ec86b930523d440e789fa885753d4a4c86e10f9e05fa0a1c42b02861944a07837b02d253c4a5480fb2882417c6cf81850dba3d442978755238a5f8aa54d2e127e70dec9f9540fa81e09a4a78540fa81e09a443c540fa1ea56b454e8ac93002293a9f9c2d327e54fb6bde808f19f652a4371c067281d194621581430ca253c413286e328f251047ce8f512fba4fb4c0393cb14e94fb654a8e55151e0d5c82446e39c1a43c4b1881371caa3c0cc0d46518856050c3718651095a417cc1b983a907b257ca20883d128528b64d99441107a265a328c3e10dc628b49f6956d0e761944c0286a30d325e7c82f906d12f260e621a8d9eb00b5104b7884c726d95e7e351983720bd19463398aab12ae2abc240905f2cfe1ab4358906f20da419c2c585f10b6e194443988610ba91b8e51693ed2ada198406980d50dc65e7c91397bd034e606abdec08f132e60c467d579f82d204c48e4954b20aa4e44bcf98052de15e7e0db965b0afa5e7a9c8caab154e0eb455946e38dc6237446f922702624e42ab6ca2d1c1a4b848789631244e140428181372f7a60e4256956d20be60ee4bc897b08fa25d2c1cc661188a1d52bdece0d2f7a55b4c0dc95f128660060ec883caadb069c05d89cca7db25b49f6887995922a74a20883d149d1b8e33080d510f2150485d87552de21b8c0ee5391a626035443c91bd0a5a4e429f6ce0d1e0703946cf4961acce419a2bcd0553002367a263c6052cb5050e21589611e06050c326905f141202242bc84c7165a2cd423e8b2323362744ab693ec898f28242bc905f011249749f6919b098e55b607b8cfb02824fce17190068af315e40da81b70afe237433596f0a7db43c427890fea4bb4fb458e8489165143fe82f8d9f01fe59bc5cf906d1ea210d4bf144c7aada271a0a1c42b1e06282487a80890956050c4888aed15b2466c43789d1167e0d645a241439e0619347818a0901f63c0c504842b02d243c4970819b09e20cf487f82d324ba13c407e838d1b3e05fc0c28cfb100e044429785490aa659bc0a185dd27e641b47a897e30c2610dc2638b40a4bb271c4e9966f24b943fe4b08b0f28ea59bc8364f03885625840b4818b1e0653cc068819b0a0243fc23994f1093e3834281850101c211546218c4527e61d547a88463009a5404aa58c3f20aa08746cf8031012a39c60548e7101815816b0284892c8d60262448978a9e30dc482493f7868a25acc048a9ca44f2a744ab81a713513c0e139896192c228b4326c64d0cda41bc4c8c9910c82606a4c8cb390c862ae24b0c99121ea25840b480d129e258c47819839093e4fdc9138ad92efa2bb29fbc919166221bcaa593f720a960e606894f30a0211cc29691d493232644504c4af20be2824c17cb2d1302120459a464d966a2d1c336906f0c9a2ad2504c4af20be5304c17499192c228b44c8905f30722824c1b8978b073264482f8981306f03cc6cf4a09a0a6282424689bd937a258a4c8ca2d12c2264456c8aed306b2d1cbbed6ab13a12646516816912c22824913904930122642913ce550c8241bc2348e0d032e04dc92d8f5104963e746bc8235072a60b435c4a0992d641241ca977d200d26f6b55895e93232a541ab8a8e92d72bc456e8353157125868dc82e11916401c7ea8291052a3b84ae09070885710ac913493992c201b449c4953924a26f4035899092a3254c0368936925f24bc4a880b7017a25aa497c92f141202ec4f5542da85a2b7a8e2c4350d3241b2215c42b23894fde5a183ad164d47169028379209110ae21591c504d24fdaa54c97500da250aa07c06914b54fde9fb94a90dba4d549ab83552092503c1ca91d0a81f503c0478cfb30620684c19c06d12e960c6494806b138552a628c82e1295249940d996cb1189471621593f7117e52a44c48269126227848e2982b93c227ec4f88b9f107960a60c69049016e39529adc1150a164d6ac10c2211b3d5df64ea82d115b95a8e9da8f50aac30a2c2a3522793ee0dbc824442ba44e10acab08c3f2a6e5254170906d07421ae472a916f1ea25f8c0e790daaac3489c21582e106f20e82913c42b244e60a4512982b2a6e41b2913d227085660846cf817f023a046cab0966b8dba1464a9b906d086a10dc82f905521ce5df2ab0cb2f15ce2cac0b383430a9a1b2cb518ad0aa6f1464b375227aac20dcc824442f92f2069457c442ba44e10bc2159537144a60ac8368a17144624c424692cf20bd10ae2179227187e098c215553784c630fe31b96c520d910ae9aa93532cd654dc61f854f0c264e1c836888f08561e0ab35c9790342271a967c6dd2cc659aa215c6dd259e041c2d4966320aa10ac82f582f92f212bc594848720bd58164bc84b3162e123c82f442fa44e58146cf817f02222894c15906d142e1b7496785a70b52041c82a88d50a2a10cc2178a21253e284ab02d82f244e30fc0d189c71376274c4e886dd1a2e184c2a7888f2c0a41b2c17ca0b244e608661f8af9161a) (ReplayFast.packedGroup 6 0x3e741da8f5103ce367c3dcd16b26ee4fea1dad06f017610a46cf916b0f1e445c689971e822702ec2148b1902261ef20d6cee10202419c2c8914b10da41bca008e0d035a3d440f394210f861ee49fd8d9e835b461c00981d882033b84436906f017610a40808f9d0bea06b4b788d9f0dc25ba48b541ada0de02ec2148c8f1c1a344c3e981138f2a4ad2080c86d0d523b848a585fd23c9001e88e81ad07460ed400384c10202044c3068e68a29721b483780bb0852087411c862d1b3e3e7437085f522d61e4c3c79111222e082468996f104a238348248c8f20ce164458c93fb19f607c407b9177200d21b6436914b043a52cc958514b90da0874837906d2bbe452c7ce82291b3d54ee1f69756a29733ec83680bb0852071c7a8911b20ce162c33a81ed2296367c01395e12a76383407180952af5578601381ed0aa21104896905f07c203c49c7553b9882310ca9d55df90da4ac68368ee1247f08bc6cf514b99f6578482a486da0de41b405d8429247e419c554886710d6445c88e92b110da33ec5cf8f5122963e7447e80971b3d452eba182350b5e16c4838905522965714734486da56241bc05d8429155221b43ca886b223a218443391411882310c3d090552bbe3d440f6964b10a2508482f96f104ae383421d8441046a41241869478abbf02ec21481c71f3a367c04b802701614ac6958906ea56b367c8b5c02f22d54ac605d8429155221ac8888ee125623d440f394a31b3d4ac67708b19173e33ea91fd06d256248fc6cf906f017610a401392b5046a446a958d06d20de02ec2148ee11b3e00bc95892b59f3a025c058878f222e344ca238e0d191e5bc2958cee1017641bc83692b119f6367c017842914823d4495a8e0d012a1e7c058905f0f2603f42049111011e528cb6586f7029a41c415a8e68a56b03dc028809d132a2984aef94370116023c95a86b1237209ca883d1072d015b4e170808ea5633b842cb8d9f256245bc7a852b1805202ec21481e5280a1ef43ca92b0ad9b0874a74557ba84255ec05556c990ea4152b35c21d03851a76204869cacaf009c04a87912c995816ba087a0abc3599c3d095e1284556de014942f163110be0458051085d21762ca95b68d3b1a7491341d58b2216e42b3885d10be45043dc81d5000242e2ac7c6b1081230faa11c6752845448e01387950f16448c054538dac9a4e342ec5125812e17cc734861f005a4492ab6c1e70ace4e7ca515551843a4392a9dc235013a20daa7dc5ab04825162a7ac21d2965537e04a94dea9e308d45c854df81ce30ba4e0c9c11a25532e01896d307614fce079905ea7db44cc9c8c03f02fd4ac607780b2a46b03c42199406a44f16f492f5123800a5b1a86fc52d2b653c0e7e9808e985f0f946174e718166448cb404c3f81fa12ca617c4330b1e501a43cc58b086e5b3241ec21d0c6d1b8604b80951e063e72217c0e51c1910ae200905483a333ec77094d903ca167c9068f508287168c8fc81868177050c21581d1017643d40ec8f51085e09a4326cac9153a073c527442fa1ea07647a897e302de4fcc8e492e101f6367c0bf94cb20bd02ee0e8842b028602ec1b394ad21964e5c13293ed09e24ac494185eb2e8d02ee0e8842b085e25b45648a9d10f2293c70692e1039e02ec9f68f511602510c91a442f83a210ac0a1816f121e193493f92e123920cf4a2097d5071a3d4440288072f9e5f8c8e78891085e2b6c56b854f0d96468a217c2f3085d19366208c4327da0b4c28a95431ea25f3cbe9838d100a473c326442f885e2ada326d2270dc210be0e782f314d907460a18c3f043a10ac0c5842f01c243d4b9794b71b3e1934296855308aa03448f5954b1c1a554482a80951ea24e4441e803103a239c2217c42f04e51b864af81a7136510be61f816f18860d9cab9939727365cbca208f512fca5f8cbe78c2f0eea184ca78442b828610ac21786e0945b57140bf46e18dc20ddc64494431ea228b4bf14f03a8023832217c143085609a4217483d95a2563c567442f907a1b841bb8f03085e3224516c6a30d32417cc1c906c907b0994a7a94fb2a763834a6f96c9107a068451681c31dc2437c1558291302954ee6208c43031a60a4824894312be0e540e790071ea20b5caa18519125153ee49889e113f660ac0e78cfb1ea203a4b8f54f593e2255c72a81a107420b844d450ff88d22e1a215c42b028630fc6cf816f1882310c13190ff01f60614ac2905f0aa6532c57c8a170346271c28c95432fc63d42a65c433086a4154a77906ca1ff050c87f842aa9532be48e2cb09075a2bd287fcc3f04c61b8470691c506ee1c6c87f94cb295153c611c906ca997098c1bb92e528863d44bf297e304963e7411c906d21b6184cbf354a9987e098c54e81a3135143fe61f82630dc20ddc38d8e0d238a367cac2811b295202f487f90072faa59ac57c50ff82360ddc6cf8c41188605240a896df25ca59ac87f850508ca2ca2a54d66b155547161318f0393c227c46208c4306ee27ec0e78f512886550c2779624885710ac0a14a09aad62c441b18ac88dc34124370956727c65ccc58846e193e2282c1a389fa885709cc5048c3f08564d4c62186b927da0f5437090491e063834a6f9527238a4d8ca4cd357281f54ec1b089f0a38b05bca7a94fb0e3613bcbbd846d2a02532a781c18d1e0624c2370c3691caa))) (q (ReplayFast.packedGroup 6 0x2bc67893dd2aed035e04e80d70bd605a40db92db2d4e02bc2f295770286154c1e25667815e17942f583c92aef55dc21a84311b25194e0f28652acaf298406b84710a02480a5f6cbed1e9a3c5c1298dd69c13416c7ca8253049a380c6478f4697db595c5f6824d1c11595e7cd82591bc9578682d82591c05577e33193172af74cfc4894afbafd62beaab8d7eb15f153c604a80e310f153662dc85d6a94744bcbcd912ca92710dc6ab54478d9a4672a1fc3d903b95086a8083ca941b5d2450654038aea1714b8d53f38a5e536a9e3c21d042910bebb5842ea6ef4394b834b5baa162d6a95fc51524a6010c95f52c1861a524a95fc5152cca00ec92952b58ac25cfa929d50b2479487e94b90f0a2d7246c48b876311ed067e94b819ea2d349d40ee51618026085a8a5c0db257e5052892d11d22d102ce01d9470815f5dfc57c4003815e000c05951018c8e1ce26dfc54526852aee43a970691a304ac90f486da87e2aea3fdd275010d1b8e01380728b9f173c99046e1a1ce1c0a34ec9410d2f5e0c97246519aae5f447a5444797de05fa217d54902fd0ed663d8cf5086e33ba1d8c16b0245074638292e50dba1c5c46841c18116023c28c96ac832717c4329413f8dc6265a089d1172cf9040667a872519f102ee09f8dbe816346f404340ab9e8a32cc20094d7258100de1f083c8800f0404003803729f609042d58cfb2236419c05581ed22663d44004925a8157040400380370482446c83394fb19f602ec2148d9f0dc2009c34e8f51009602c4221905f01e20fb4055957100e502c605d8429000e00dc12094fb19f6446c8338d9f0dc24154b33858f01de501a01bc101000e02ec2148ee10162064c67d93b51ea2079c833916307c21024203905f20aa044c01b859d07623e7440c87971b3e08848b541939dc217dc34c806503ca53640e88f510b7a323c86c866a81633b840038101017610a40588cfb0326417c0898f9d1b3e00bc110916b0f26444485c81c10b224154833840722c5044e00381010176310462182392802461c0898e0d1b3e024c22380e729d2415461790668327001c08080bb085231046218443088a41546cf81131f3a08848b593770381044e2fb869904722164ae5871b2ed618ca058cee10202001c34c80bb085201940588f510096064c82f83b51f3a367c110916b02261e4c83387890b3e16f4b63842b87c217b21dac007020208e4a008e0d1b3e53a41da419380ca3b8400380bb0852110c82a8d9f0b3a064c7ce822122d64ddca024193800e02ec6cf844502021a646208c43047250048c38e0d01425da41da40b180ca040400380bb0b925e5420d80b128060772058c00702021724bca869901761a5c24b8d9f1c1a5f041da4007817610a4836800720ce162c6cf80b1032633ec215905f089a1a0c2d890e52e86552410e91251f3910ae080819319f64ed47a880b1007602ec8368d9f085203f435187fb10da38347ce8095049608a4a2387d30f2a44540578031085610ba0c9c1930202001c83381ed0ca1064e05880bb020241b400390671b3e162c214819319f64ed401d8f510b72440482f844d0d0616c48729743043a3e742f991610c3e383443580f700a2218404583e10bb144069da8f5101fa1a8c3fd8e0d10da3e7487fc5f304524582436c23504dd1fee35180fd08d25decb85827306d61fea0c9d06d000e419c6cf858b004e21b47a8819320be1a0c428c0f12f51064e003906710da3d442dc80bb020241b46cf8027016210a46208c430326383404a80e310f202ac82a8793087611043bc8851220209547ce9049046a0c346bc419382021a8c05d906d000e419c6cf8027016210a46208c432ef65c2ca788f9d222a1e4c3bc911d10a21e841249055209210ec22081930ea2151a436c10120da001c8338d9f016250340e38e0d1f3a026407188792d9102c6003906702023b8405894d903ce5a8a058c0bb020241b46cf802f045e10a4a5187bd0f2a45ac05880b31f3a024c04a866f1c1a4fcc351977b21fe5c2c2e292be8d3b01942e4940d03ba4394706804720aa599c3d0802b10321e3403980e101d65fc41374007a0da040405d869f0b7a367c003925f0d3a04042d292b51f3a16f434f925f07c202ec2148027222a1e4c88e8a7b2d91001e8a580bb020221b47a88d9f0d3e41b42148ee1045e079467d80071f3a091c2f9916b0f1e445c42b8e0d01ee09ba003c86d1ea2452c77081e519f602ec0808d9f005e41b4117982d0b7a1a7c2148b8724a6383486c804d012a17b405885a30f26001c82a5253970e106c8cb80f700a243fc04e827301ae4b2c227514b817604044368f511b3e16f434f906d22963b842d2925f256a3e74929869d99f61a74203844ca4a702ec214804b004e494c3c99114a56b08d430181caa4a70f8488e878914f65b1c82a83ff20bd452e05d81011b3e16f434f906d085208bc01794a30f7a1e548b580b301623e7404a8b871c1a11a4bcd905f089a03c49f28cfa800f00dc0034ddd9bba09ca436d4430203452c833886d020253ec67d8241017610a48728d9f20aa599c370858f280e48d4070905f0d5a09ba8a5c86d24a604067708101278e3b848a5886d01764ac68c380a126850ed683380bb085233eca6c80e32cae0fb4b33844320bd06b602480eb0185040677080bb085204048338591035a) (q (ReplayFast.packedGroup 6 0x9a4b6587cd04ca013cb338b912e82013434f91c717be35e413486a30ce6250c3b982552e7e0e541b392b724de277a3e6cbe716ae3f4c9e2415380be510c003805f0f9a599c301869f0d4619cc9798edf0abe198432e86dd1f36099c6bc8217275e004c005852b28164bac0a982e29f371b74003966704d6452c10e8f9b20ae3b5c7a390651b293e6e7cd9252a5e7599c34f86a32f9a48e405786610dba4bcc133804f2fc65b2a979c0af22964bcc4bc5239a73e48e48b581e7086a3b6a9cfd061086a365a979d67d22d6039c95fce0503ce37228b5cd4103ce365a3e6c69f17ce599c3018edf0dba19843e6881504ce452a3e6c6a30d3e19cc78b821d0f993c5e5f392531e2e415c76b916b1e8d494e6938dd71c0a41946e44f1797ce3c5c5ef92531a823a1464d80e7004e5ea2929d16b1e962da46ab516ba0ca16e4a348c7a9f3703b44a14f17a0c23b645b48d9697bf162c2c88eda973701bc5cd824b17bd3b7e5368a4f0ec629ba724ce491bae09246f24e4984aa093c78b4e279c123abc1498e269c130a441548e489ac7141461ac1050292048a619cdff1e86092c7c84bbf9d363a141258dc896af2d5c8e24bbd977a3b6464d81f51d812ef65de81ef03e233ca5decfff03e6336a5acd0631f2e094c70243b5876a55546084b5783d6079c760490181ca03bc643413fad92355a02fc05f027e20de1328a2c8bb745b40ec8569001244ca2ebcd9b1aae09346b1413f80be001c2ed823504ce1a5c057943910ea04fc35895770bae413a09fc875287202bc35a8901288250e45ab96a3106e250c09f85152cca50fc2084b5780762ffc02a940b24a520dea1c96a303b245b400492bf106d24065f6817f2b821c14aa496bd0b620ed448080ab128629b407787251b3102ae82280ab29263d2a329d57720b2194c6cc45db945a017a2ebc6b52aee382406bc4331b310356bf98b08815741141da81ed20c210dc6cb405f8ce6001c06b86b525e6087413382650d2e02aca208b9f000e02bc02f894301aa33ccaf68e0481ab03542eb8dc901c6326a2ebc59127f61efc42685d70bb616dc1f0813f19ed017e02f8c3518663b6467981ef1ffe550c30ec51905c5017e06a861d03e62d645ab83b503b245b40ef95430012017c36f96570a2a0f1a30ecbbf177a3b6c76e8dc91936025407181f5004e02a476087970efa550c30e86f91dbd040608081f319ee321c12d8cec82033b746e4825b1da503566cd8d412c2231ea055d439015e02ac06a8f491e96355c7a68e85086e16dca348f451966100401e94d7011d0356b8f939e815702bc06a8f491e96355c7a68e85086e16dca348f45196600f405540d5acce0274a1c916b036e5ba40bf80b117ce03544a18cf301de365a058c051007202c206ac5b902fe599c04e915922d606dc5f3894314da3e6c28c91bd06ee057402e80d5095a5bcc08080ef28d23502b74d77b2dd2079c76e82571da55dee831825720815ba6b7482571dba41946cd56e99da641946c856118b6e51a29cfd6c92dd25844832c5b90b22175c9cf93fa97cf41945f3571fadd2079cb08d06304b23812979c0d72cce5c7cb08946d009e4c6cb6592f32e36491c72a973ea5e7013cb658b752cce181c40a94790ad615ec302816f2a025dec12b92f2aef7491c979d73f072a4bcaba1d5010da15d067038d27045e3722b9fced320865cbe1178d90ae3f035cb089439009e599c35a826b01f65c6ca3696ca93db27b457a546d83b245b4009946cae375b24b74822f2e355846b089666ae3741a412c8e06ade31d54b12962ea1a7434cb178758ac233224b0856cbad963d2a832d06503ce07b464d49f392b227cab63cb250ec62c9aa34c59103e651a458c55539986344c6434837895a1574aa9851929ae077caa1853b106d554eaa998331251554e0339830827f12b42ae813f0a32077caa956a3998633dc1298c86a8732a74a1c8ab69f37250c7cd8996a0cb3b6467981e51e913b7e39281011dbe07cc832565789725e72822d04d19de07b47a24f9b834e293a386d0450e1a3d341248f9aa08b3e44822824d1e851d6e3bf855f0eb613bcaa151c59e923a140f88f308e1b095c1288f168c3b17c430e870d0b2e3b6241bc47918d212b20a1d1c5075a5fca06bc6b125b6035c1338269009e599c5ba81b7028630dc82c8d990bca17acb5380af0866413c1e283c90aa6002c41b46538866413a0a1d667036e035c133804f04d21ac496d867322de050cb6386b104ce013cb338607036e2dd413492db102a51e42b5860502de05fca80935d2aee5a8a06bd6670d62035c132804f0c0e595c23a86531c0e41a482c8d991db6039c22b81bd127d194e13286b12cae013c339916f0286194c55596cb2d9208bcb74cedd04b23722b65cd57045e3a12b64cd9b04b2349ab2bc60728f20274b2b805900ba11c490180daaccf091cbf440d781ae09aaac6d05902873b5c1178d9481af06dc35892db01ae41646cc85e50bd65a9c0578433209e0f141e491f90aa61444890800d1cca563437b90ed27dd035e0db86b122de050cb6481b70d624b6c06b80092d4e599ab64d2db0ce65b1e32996a3ad4e02bab3ecd5701ce375a329d577086a4f746cd8d4118f6349c6ab85f10ca5050e358916f036e3b5c7a38d950286578406b805119e20794077894282874b6c51996a703ca) (ReplayFast.packedGroup 6 0x404ab880d701fa119424f817f229a168c1da87010ca614ac68885048d0b5e8454e4653a75e1a721fdca4f0ece29b206bc00700be02acb33827312821a5c2de8b87020255c406b86530dee16f430181b7074a168c99f85ed0bce0e3cb0f91f081af017c13980072cce02ac4a086970b7a2e1c08086030dba06dc34280d70ca6168c99f944726ba05fa080c5552b49035ebf58a4a81631dcc07d91c4815702c41fd80d7000e017c08080aa87f702c4055805f000e599c1fd826328d90fee00381019282510c34b40b181622aec02f80b1015621d45968653095e598c2ae978f2a8502c6055805f000e599c13980b1235e2192058c0070156017c1398b9f288645bca208100815702c405580d701622aec05580b100be0fec3708afb8dba05fcae08afb072a5e0c3ab4afba63a1c1428a92268dc302c402f842f07f71a5c02f80ab000e02c413782350d7221d44368b2d0e1a194c1ca9663182205fcae087050e0e563c96f8ad905ae274206bc263145902ae0588abb000e017c53592ad01622bec43a865301fa05fc5f780aa8163001c05880d707f615545d782630dc12ebe5d796668dc30fec00396670162017c4a8826e87f7035c00396670162017c1fd82630c0e35e45c891af0cda465c53583db297616f45f38c3f08e50fee06b80072cce02c402f860304de087478b91af0dba42eca0a866f07f64134a4a8757278a1b821fdc26f0b7a19ac91c83fb2d0548e636e8f298d72536c3d4852f2a493c5e137860318c63ca453586df0b7a2f9c826953f278a05fc3e7821b0ca348a49d740d7800e599c058805f0ca2035a5d7d3af1af119464a8826c81af001c02f8afb255a29ac06b80fd0ca64f7491c97cc81af017c00396670162250436e80d72e661d5c9f9866e81af035c003805f2cce02c45358be70dee1c042de826d15f64ab44a086dd1226180c3a88f17041a2ebcbf285a30ca13c5e535817f2cce180c5f385bd0cd6244cbd381b7282a19bc07f801329b61194437852b0a0a45f49af40d7800e017c57d80d714d51b86aad86e11e2d4ab602f82728dc3598c37092d692a31554b84869da9b619ba06bca2f0f52563c9ee80d717bd0feeac783fb08e502c634b869d255a001c02f886d14d602c4b3b813f2e122b649b296b2827f098c1ca904d0f5205fcb83941d2ea102c6003805f0d3a4ab4b338a6b10da06dc09f809d01620e840bf8ad92d7a073c5a38a610e7a3d0a058c263072a41343d4817f2b1e4b6c058413f800e017c34e92ad14d6098c4c0886d027e254482e963115b2073c5a394991e8525461ca904d0f52563c4a852ad8d3a001cb33805f009e5b2c98d928110da5c6c12b826f01ee5cfc1ca87a914d54a0636e96f08d3b001c02f869c92a303cc4a851c5a38a5eca937c9d30ec22752929d19d240f418433b9062a38b5bdc3408f990496381a8cec67b0d0241a28b4d4810da1452e5de86b8820321b45358101072a2ef2342cbdf0d0a3b6c7a581e320012f7e9408ffc9327264c3428bde8c0316f433686692ed61804956914ca0bb0b841d04993932633c2822c395208941462e38472a09b0e5451786b8a08b1ea435c4f9b9e8e3e54126905a9e0723cc3b389149c0b0aac82e4cef891e591a3d4ccef0f523cc2677ccef03ca55547604cef9936078c66d4c3394c219dc5efcedb1e96079467a4a619e9a3b740f28cf68ee71dcc82c868120ad1dce342868720c10c3e187905b0cee4162187c67f0d0a41a202fcbdf00bd07862b4916880bf1dcc003966700be0994a36405f80be1554af28773000e599c7028c33094e298425186a30d2e3b7ca1c97070876078401e94ec83c304040f0837710ca07648b6946b02d20c3c00485692841298602d8a609867510c35a47738ee62f7e55d805e8ee7017c2aa95e50ce6001cb338c3304d209948ea804f0c0e036cb65844f2e821a8c35884a3009a3c0c8e38bdf0ee62f9cb698a2e9867017c2aa8cef094630ca677c00700be599c7028e490d46129c6774f03ae364ebca3c4cef800e1a5c6778ede9c9315546194e05836e1554a4786b1089e11342a1841d030e17ac02085a30e725a548fe94bd05c64672677cbe71e0628ba619d5b3089d2d6eb638af496af0facb024a558ac22d32517d1c516ae3ffc0f18ed893273b5c0f28f46927b24f452a80691325277e8288f4504b238024c5ccf118f6039c6434951abc23d1a080c10120c6381412d9040906f262c4a8891e82a7554c67b405f82a620dc02f47cd93be2d6a02fc15300be1a7c35187cd276a503443a8a2f20ae442c82c8d951c0653c48254a2f881e035c5178b1716b741341f68cee945f103c06b89df162d1f360a9800700be1a7c35186732296087411a82670f9a00ec517905720b23e547a38b5b2f3241725adc5b90be6162c39290cf10ce21ac88b886110ae175470183e1240d28be01d8a2f16b621d406b4b5b96b602ba06bd577209e55dc06b4a2f8076023c045805125c2146451786dd2dbe50e4428ce4918651f363398875081e1f344289057221641647ca8d952096163c1f59577012e532a428cf9b209a413c6c98f4519de162c01388508f9b1f34822514b945a054a7cdc9df14b51f3620780ab162e277c3e6905693bf0f941f38cf28f9b442c0f68f4682a7001c02f815304ca599c30182170026496c132804f2cce180c10b869f238e)))) (q (q (ReplayFast.packedGroup 6 0x1de03b894081773b746e482531d3501de131805f0176098c027843f01c208ec02f916d22de2e7c2ed85cb16362ef43858a330a2a01da21fd443047502ee2fe85d70c6501de21496a3304a603c386867b16ae1a1c221843f27a211d41f68b1f0e0a01dc22b873901751a1e70082531f2517160159688892f31a4255410789da13fc083430b89022c0211dc6970476125c139423b8616038424b80ab0b8a157c11d805f2f4609b411c824117ce264c51780fd01ee5f344288bbf17365bdc831875103ce1a1c04a817f161a30bc01c814d1e8a2744a9985a92792068c2a381692e910c2e2e28497015602c42af805f047617dc2cf85bd2306458ca74890b094a0904bca95df07aa43642c0871701ee0e3c3d497850dee1eac18591f0957b0254adb4abb93022aec4b6498b8b725d8234ec98b01e61a724cacb23165a11f459a4787a29e1e1a24bc05f1bd609bc12085c5047617dc24b8c111bfe265455e4dff872a36fa4cac23b00be458c2de97950b8a09041d090d906d641144ca84072961304612086312a6e460c863808f1821125e02f8deb04de09042e2823b259e125c8268dbf8dba36fc3ab44978b7a458c24b97949bd7017c11d82632e51379636e97ac8217042c1424d419412282a0cec19d1699262e6ca80ef19e11dce82b8cf107d6412a2e2c69700be08ec3b9898b28025c2c2e280f71a825fec1318be7009e4f4453586870e193506828826d04822f9a2e2c23b0d2e017c2fb898b0cd2171433683db2e161dcc139826f2ff654fc4ef8c1197ce1ae24efc08f2a4e145401e840a93171a5c02f823b0bee262c4ef82630cda19a41ed91ab1635277e02f87730d2e5fec96a9063132603948b0498b8d2e25023b9c05f0d2a08ea34bc05f0d3208ea21ec5110d9a1c0a1d3c3a707525f8211dc69713be304421e805f280208ec4a092d510da28bc4c5971f072a3d246eb8f430cf61dca4efc05f087a4f6c02f843d13be18b495849df80be10f42fe82390c7216a4a0086ad1822431c6a08269015e3b7ca1c97cd132610cc4ef4d4180be10f411c8d412d06461a6a0c43d00be50043568c1117ce03ac4a145bf880e00f42f6951927d216fa608c05f0b3e10f42fe86a9047218ca5f6c5eb01152f7e9de805e8ea711c43a983db264110f602f843d048216ac9f64a6195ea11f458045cfa42a173a436c86d1cbe2ae23d8c9850cff1d8c4c145d78b4e5a6a21ec43d20ba175c1348263009e28cc5f680fb301e4f4433f8a6a8baf417421e85d718211c3676c8d9704423e5a353ced31f2208846c845d7887a417402f86ad04ca013c9e88a330bae03cc4a1443da2aa417421e8263009e1c345ef8be7087a4174131804f22aa1c345ef8a610f624f4402f859f0d4d2f7e07e980f27a21ec633f8ab48e1b2fb438680f7072a1ea221ed15520ba10f45f38a2f13260e5426b817f2e0a4584b5e8c8b01ca375c6f28deb151637fa21ed15520ba10f41ca86f705c2135c5ef808f080e023c0bf87b10ff700e43fd4bdf8e1a29840bf9705191635048b0886d24de019c67c829f199d10f68b587a922aa417402f83a1087a2f7c72a85d70cfe03cc4c0443d887a10241878051011e50dc8ac947aa2d73d3476e81e3200535066a08c9b1da603bc39e8984a2c326144c087611305455602f905d0d521ab41348a2f2f9a0e54386895701e6264a82ed05d22aa09ccbd180fb01ee3e6c96d80ab00be2f9c530859f0cfe24444a0894d25ca36fca985155a2aa3b7cbc1936ca2ab017c354905d17ce28bcb5e817ea0bb2fb4bd18a3300be1ab4354898b2f9a417422b9063a57e375a82ec05f0d5a50e4557972108e941465278a6b0eca29ba21ec59f2df210f255dc767130510f6ac78409087a2aea353c6370c6612942b986a693173d3483181e71db903ae075898a8ee7096c3b94cf38b9258e49974cc38ad215ac8b081dc92030194480415399e2321c6618cf302a633dc794d77328753c5e767804b28ad3c0e18482849c071d54b0b92149a233e549e68d9498f70f8425940d78716035a075c0eb1b2a038c70140eb81e203ac6934c3d80a643ea0e0c6ef0e025d4c93181c09867043c91046e380961b8a480c9011a4e03a463d4c118d7209ba5d7c6dd235e098ca504afb8b5e1c12560c1e920012af682683a0957711e42584993a2d6355a3b9c73d15791b86303866d232e2e4482841c3838a070c2b58c3c8d3b03d463d46858a5e4552329c52f258510be2de8b8687f714c497b413f9532073c56340f9857a0bb456040d781ea25b2058cf03122102ae1fd8a6a80bf017ca21800700be02ac8b7925280bf035c058805f01f22bec06b805f085e03e600380ab24a6111c06bc0072cce02c4055805f01ae03e48d786dd0cde35e4131813f292a4f14794413fa35e35e4131821d0cde505485d86dd000e16f45c3813f1e520c3e2049682827f11cc1ea96831326377207cc0d7000e599c05880ab00be19b48cb92bb0dbe16f4a9f8a2f17ce1dcc1ca80fd01f205fcb1894092f1e49ac04740d7800e599c05880ab01ae4aec35c928081af001c055830f24a602c402f8c332b1e102407e826f027e417404740b181ae02ac02f800704e609b411a86850162111c06b43b5ae462b2206bc0070156017c13983fb01ae2f9c07e877281af001c055966700be09cc1fd89410d2e1b742af85bd170e) (q (ReplayFast.packedGroup 6 0x2cea8ffd1ff064e2bb28ffc761064e2bc259dcb3b0672017c19382e104ba4d5259dc263167547165118aed00f22d1a59dcb3b22c70b8454b4b3b872a2cea895c279064e3f5259dc2e104ba2cec1cf83391a375e0c6294b3ba6ae2cec9b196ab26a92cee4c489bb00f2275254bc99913a5272e38989ca945f52fc87049d799164dfc14249cb864e55ba4e4c05f20cd234638a88d0936b4eb4bb848d18dae23424d5c05f1faa322c734492b9fc20bac7d1491fa6ca4bf454b48938e52346a3fbc36112d50f6e239847507b6465a199d16d22de550c2b486df2f49097612e836727364e4c9019677295a05bc1998b3b235e0e7c3ba826323fe099435c954d2d7a4754b1180070a5e48a402091cb2506318c3fb8893156e2b6c5a4965d1689224e449892b15b2257c5688761123d24ae49587270e5221b41b09086925745ac5558957123f019c40d4893930a5f3c5988b4700ce184c65d47f784ba0e7c13291af06ce0ccc9c9816f0eea475429791cb18c6480c914928323fe52b4b11804127365af400396772a9a1ae413181250596224c4e8926f123d0976131825c86bf142c264425d872a24ac2a98333059648a49d5827703fa46bc170825d28220d7c4f88a27144a27ec51088cd0fee4b121afc12729fa4d5c9b186d706c60b1c3f885dd034228ba12ec9b3132e24a44d4898913aa1b5c0e7835f246e02dcc01825c934f45b40ec857522552666a7e8a2492570ccc9d7489386ce4e6c05a9203024a4e4ca56816f06660b2c4da89d7135626640e7836111261fd43ba923103fa097248fc91f136203bc40d89cb1256269a4d8cdb70e5a36ea495c9b1238a272248fc9211256247c1b09163112548be1af96dca3ff0ccc0bf51a982560d8c8ff9216a2d723341b09163a6821d0252ec12b3016485a366c61314b9199eae1950c89ab17dc33343b9876e13548b584a50d9a0ee2600c0151801279e3a187410c82279a8a4d5c1293a05525fbc397200d19a68a481dc8c9315dc2be866925b504b6324812c933b59448d447e5933a48cc8ef417182e22fda322c6eb24c5139e37686fd0a0a077c6578eb71d0207b464b41978ac251043f2954282e304c42b0817124d2065c14380d10aea1afc8b143d385ba019c646412d8c8a1dec09683d309cd48862889165133e59ea8f1c49f2fe9477e36b83612e5947161b09366a36f550c8b684b9229146ce9a48774963722b458d96fe98ff596463f473f88fe1cfa32ac6730ca941960f39064a35719f4a9d41d583ce07528adc3e724691d963b2915a975f1dac5d74995a4ba2652677c0e119dd38261518e08903f009c40f471f8b16508a107c71f041d45ae28a9612887b1b6c21e51658db6511a0bcc01d02f1138619084e0a26314dc8985163897e5eaa8acc1ed271d057e38f815ea2ab1dac98f4bb18ece2ec28a7c229277d452ebba974aa2931b7cb5b50d9865a5f0a831c4f92b4d1f060f687c096970c848ef4b3ba882076409b92ae957f2afc59d8b4a80bf1d7c02f505d8a0645f43ab5051b04e151a826c62d094e0fea825c2291a7141160d18a169f630d848d94f97a97a530a4d1cd71045e3aaa1adc35706b6268a7c9c3712c613e4628c91ac9e8b3ccc74381ef19693ce628887029dbb1554916884a9ce3069c4e94e5f93a6069c4c14dff93a6068c5124c7f9af231fc28196f085ef0d540b380b71bfe0bda700c50b23c537fe93395969bd74c2c8a4870493271d844c9481d98b231ac21b8b929037342c64184371a391cde0f38cbe8a371cdc93092c488b3206c40e882b0bba146c22c4ac5958a284228dc51b09911dce2a68772990305a464090f09b93090c19d4d3386ee0c7250cc6150c362862640c181026a5e0262bc039269d22562a7934d253e46dc29088950e6930461678aca97eb439c9e94bdf99c640b46c38f871d922d7c79c4bbfa52e430221fc54d0d962fd211dc23b087d195654f865494bb153c2864a1194ba28445664b9b8972607a52ed44914b92d666a38d33053a35da58fc8ad06da5edc58dcb9127352976a0f89f8947b209c4489594945f4b144bf49938c265482485d22f1a2d2406a5e811d2621214627992908f9b153c8df47738a9e2caa3add16522311c3663c8a3d19811a5e63a8c81044631da33dc4351ce1170e4cd8a5c847708ec11182211b6510fe7d88d6d045e3a9a11dcf09045235320a1c0972b6d03ae2fe8239198618ca003c00700bf08eca20805e8177050c05740778f9a1dca02fc23b173e08ec02f85c3087e01dc35680eb0175054e2b4867a81771aa4356894312ae1a5c135821d047209040a98b5903e602ea34bc6a904ca013ca3685db0d2d170e21f944500ee08ec02f827304de08e4120870d0eb64b948bb85c322951c36436916112025a8a2e5c5d723fa47420a1c14316b5170e0da85c30b3e53842f640778476017c21f807704ce1aa435685cb0efe157c972852f0a8217e40ef916d173e0764aa185692e1a00242888ab10c71172e21f80770b96099c5ef804f00be1aa411d94391dbe51b434bc70d017607cc5cf96a28d0f298457c467b8ae618e22e5c26900ef10fc11d805f00ee172c13697a30472090405d80ab22de2e7c5ac81f32d45172e3bf855f04c6315c8b6852f0a8a15a4bed4077928201dc21f823b00be098c1ca804f277a45bca36980f0d4e1c3433d873d168d) (ReplayFast.packedGroup 6 0x174c24486929fcf06944f24f4983c63d221dfc3bf22ea45ca7a2d0f510dd179e03f92ff0bce46f21fcc3f9080a141279fc1eb29b1388e13597d904d9382668c81e51ed137666ec8e7f04a637026ecc259049a370a6ebcbd918ce07cc5b74d0dadea34348c08ca09ba307b469c4bb3990635440f98db096f72dec5d94d29a8ce2f62677cbd928be2e52630cc611a4608c46e84c61845a08ac6944c559a7635840f88d68967710742274b399526167cafc4a2fa1ca56aa048d0e50121170e2e18948877341349a142638aa20ee20b0c26302c11a2623f873f0c7e21ec34449e78ad6086a4cec9cd017a26a24ccc3a523ce02221bcc37912ea60244c049939c8e3824152828f1c45247e36f962691d7333414b8c988fc73b0c66e81e51e891ae62898875276e542cb244583a4322b3a242d45122d90c660b7831886f333bc591848b16590d5e59f89cb15d909961b0921284bb211c9a64161890a058412e967704ca2b6456e895f15b62b445478a0321b61234320868f10f6473c99187e3158509760b0825d15b50ce636581152f150976242816126ae2a3c56e871112be27ec19c826515b2280c8ed864111422294448887f18962b44b84817f158604749938ad682c312140b08b490dae0d5c1328ab7168a0d84320837913a6097457787152bfe1d1a12ec25d06ce55cc9cd86b90ebe247a1bcc16106ae2adc2428b4904ca2d1432089832cee2cbc2468917122a414ca5692e123722bbc645811704f24ee44cc435782c209945a28485169228941b186d713062adc32086b9016e5ad4c01963a82c30ce40b082652cee0de4242835711d6160c35c96ab247123aeb3b825d2ae61ae43af916b156a2aac30987e286af0ce412e816104ca59dc1bc8485168e2cc416886130fc6160c1ab8af1064e60623f1c169067209741b393932c521dd49148239046a32dc46b47e182525b420b0c265090a05843f08a2f06f2376c0d0899c8fc30de409d848526c51b3603c896282c30de4242816126c10de61bc82652cee121436687e113a224a44b589c718aa26a23f0c6d706720994b3b848520a652b4b4892e12e7246e42c18357022e1d0445088910fc21f8c90987f7064e4c9c4c98b3e8fef23ac47493b915d11f8e595932715cd1f864bf932712c51b361bc82652cee12144ea8ab9295a4b84b9c87f7016a1f8a1bcc26506f212146ed87e1145e1b344cec71113e2288c50b876113ce190492946cd933a2aac55a886d0d9926766ed8339016e2ce42c191c5133a1ae259cc6d70672097459c805f0e521c9c3b0896b0d722cb4b3882cf039e5ad459f87f10bba4864591807f03b23cfa59cc74111461fcc35c86d72d6928be498916113021b344bc47e186f205862428ddb06720974b8493430b06058435c8741114e1ecc3f0812b031e01e490147e19bb61f821bcc48513aa121448c891b130a289c19c825d1bb62ae405b83790fc6472451795908fc712145a38b310c26146412e8b430d961ae45988ab9168e0b3c0e787e3167215748db8f3e86f3289c2aa970913ae0de49c08af0933319b42578fe6923f02d44ce47e186f20b3c630891e8b0747fc02f4485867246bc3b5825d090a160c3f08b3b00be266412e83390ed612148d792669677160c12e83390ed612149ab8339235e1dac12e84850b061f8412e935507421ae472a82d7039e401c7a0961b10ca55023f0c9891376274c0b38b3b0d71160e12e83390ed6121436e91af0abe414c28c949529224cd45f18265074258ac19e86b922a245bc94086d10aea160c2c085ed129a01fcb81863d21c204bc9a180232cde0f340bf8247028e07f404e8007202239546ec87e11ab7542456d47e1839e097c3f087b31ab6289457780b72b2d356e3948dd701ca356a6ecd26f1bb25f8c074881aa50332e408e95d7080e0562937cf41197e07bc74a526b9e6e40840f68ce0a4cf0c9c9aa52639f8e322c1625261ac5a1c2a411c6cb104549760f38c98a023258c808895ea4a74924b3c523583c632aa817cf07205e07bc68c496ba4de27421abc96b0fee0d5c54a4ddba81e553c513499d86c219044ce47e3a8661f8cb774dd79bb61ca46eb4f3f9e763cfc919d5172c11480e54a8963016e2802808d64312ad2816576876115e1280e56c876115b927a628c91490e0a1c1cb2992de8c8b1914b95491f940627a4502891f0c8240449ec4dd99bfa37840f18dd29b9737d46ec81e31b9547de276850102b9414e19c963e84bb099412e4b3b8e2626a44d99515243528be08e83bf145d097635c82e104ba2cec131905315de274c5a28adb24062d2436b871506ae47643f988a30e8e190455b51638ed64b2a829cb3b2cee0ce412e925320a61d7c02f872923fe0dac8fb95ad275a135cb3794151eed414e170905315b2458cc1a513fad562d1a829d78f20a644fc4af8ad1064e12349c39233111e2b74b3a8a8ea27f48d40b485612d560d641938b311686184c2a98511227e550cbe78f4aa46b0dac3b593ad2255414e170951520a648d44e393872466223c99e89d4a4a72cecb3b82e1067209744dd8ac32472017c90191fea473258c5768ae7091a184c91c8af122d62a5291cc36b0ed647dcad684d72cde4e2c853523585c226ca919c36b0ed656b49d684d7282a59fca6252318aa64752901c33922c705a43b592cb03092cee131916304c6))) (q (ReplayFast.packedGroup 6 0x7c1b5899900320e942be856f0982004447d891311fe12241d68631122e184c347909910fa1dbc51e874f06fa41da008c36b1332022400883a905bd0f8e1b592db01f6511216fc515297603dcac1402191ee007e2bb85850b0215bc2be8021267e00641b5899902c218d40278011003e085c89988c912960e644818b0705ba22f2010c01906d626642be856f02c218d40278011003e5e2446f82172266252c26b839d16ca232c7da82491ed9006600c836b04d223da00cc36b261a23ec1b594851236239c1bd88df069e1564044836b11be0b7c31e9485129e12841d28021003e15dc00c88bb118232e44cc88c711ca233c0ee8377121a23fc0958747096a0eb428488a71ea641cc3bb81cf07c6517467e48e786d652144a79476918f1c4448b436b86d6268445d48b387ca3402390c0890aba0e941d488d50d8a1cbc28e870f0e2654040b788ef11cd0dae459836b034e23da324c3672755135e0b0839112950dae0b0836b09ae1924358826e8c934b6c34f864889af0dac0b0826f0d624ca21b5c4d702c2231c390876b22c60dac994826e8e43231c0b4856f02c2004489984d7134202242ae83a90afa160439095012c161b440bf89e5134b0e6438248c7934251ca26bc33502c20e9400883a90afa15bc899894b0c7218cc2aa86ad08950dae044855d02d2231cad6836b08d2135a4d0c56f134205840089133074a32e41708519011215742be858100321b44a4889d713ca49849208bed23ca2694a3d49e582c215f42b7876d0c660e744a549d78ade16041d28cb90da252440b0801122660b8428c80890aba15f40aa815d25be4904384876d23ca26964a583350e424dd24d0c9a1118249e447b49a1874a32e46ce891b11ca243447b8671122d23be190832d11dd252e2be801f042e091a469c38900bd233e47286d71235220e0c69760848f091c262804e8dab0624b8943f186ce46ca163c76d0741013e54382c713ca0fc4a328a790daa2a248d78a7714ea0d543b589a105a2013c4e58a830aa65abc4eb912a8dab0fc44d08a7505a20b1c4f2804f150e29cc52e8a2a858f0fc44d0804f14ea0b1c5c68a830daa2a2454396ab0ce229dc8298a788dab2a1c36a83f113420b1c5c68a83022a142c53a82d1009e272c2a686cb14ee0ae41b6831f16351b561638b8d150629d41f889a1009e09dc13c8a77150e29cc962883b239e604c58f8a88858f0fc44d08a7505a204a436a894b21ea233c469804f019a0cf444191d3004626945448a870dae1d0445088a30bba1fcc96282c7150609dc08c9268934b233c36a894b11a6220c8788a7329e62a0405a80cd067a0fc44d08a7505a2013c8fa921114f229dc1908523a3f6118613c82d10fde1fe441591d905860bc4271824d08c2148cbdd488391a61b544a588cf019a0cf41f889a114ea0b440c5804f032a220c1b6836b14e629dc0858a7904f20c841c688050fde1fe48ec82c305e21b640e79761049a37c43a78dec91070cf41f889a105a2013c5448a872d561d0453b88a920a6203453c832d07190fc636a894b119e234c1f881692e2a466c97392e102624f7c53f8a7d016a03445418a812e6e26921f8cfe714e628ac36a894b02de4f7c5418b4b150e1b2c441877314ea0cd453c82cd13ca0d2453f83f1063e013c0e78b4f29ca201c94e96c50bba044490c924d2fee29f2441ca7516960c7c4f286d51296233c469804f07862a0c7f3816f2b6a49dc53c8a8702220d24166854d0d9629cc51581cf253a2d3a410cf5b1a0607b484143f193ca1b544a588cf11a6013c042808100f629f4b898a2b07e215549779223150246f41e897ff08f6129c54285d3110629ca1f8c6d51296021453e88cf11a60204b898a830a12019453a8b4b14fe0eb47f3833514f22a1c33886cb1512486438d8841104221fc1f8904d20213f9e5a589e51fce0cea5a5c9e502fe0474541811b0daa252c46788d3009e29d45a5814d010a482c53e85490aaa28ac5438a7f29ae0b3c36583ad22d63fec53b832d236e29e25a5ca750a3227948b98a771fce598453c836f169545ce53a817f023a2a0c08b816f275e4d0c54385490d9646dc53c8349065a19c48c08a8922e64ce465b9046a36f2a1c36a894b02de4d0c0278269235e5b142868a88a303047454186cb009e0b34196900720e2571437b97b4a2e70cf454386cb009e45cc54491af0ed229e4b6282cd2b2545ce543804f0ce2143453c876d2d891b568b9918114e629d453c86d514ee013c19082cd04f20e3440287ef27960b0a8c0d17314f21b5453b833f14e945ce53a917313421b5453b804f23025aac54451818ed629d48b989a10daa29dc02781a113ca47d41b5810b238229ca8b9c6d514ee013c8b989e52e7259545418a75151249544508891264e2a1a8b9c6d51fcf29dc7f3811d15062a1c027854d0d9629d48b5c1672dc93f9e1708a77009e477453a810b04f22a1c03c8a89292a1dacab18e528dab1b544d08fe714ea45ac1b48a7315122a1c36b94ad13ca013c90b88a30fe65ad4515516ba95a2794b388a83066a05bc0278a870a9a46bc1708a89074214343b693432d893f9e53c8fe70daa26848d08a8902de495c19e8a7514f2013c1668a8721b70cb4b5246d581c259b436a9053866a05bc3bac36727261dd47bc91b2a09b5fbc5405011945610a40278a852d8a) (q (ReplayFast.packedGroup 6 0x34fc0d68e99160e1aa434c86ad1d923b3476380991b8e03dc64c83ed155a3a0c88c8d3f009e08947608ec9012e2eec5dc8c2f1d8a0cec0a9816f05fa1eaa0d6cd3f049e099c0278269035a3b2c1188ec105f60cea127cec304ce013c69f824f1d3223cc58382510d323b32127c24f1b8e099c0278bbb1772181c0d69479102a3b2c0b7856b0af6181411895011d820bfc89d86d11185093e1278ec71d86099c2498098849f3b0c13482670d6603ec3518ed11b8e23dc76690d3049e0e1439e8aa28927093c47d41ad8d5a1aaca008ec71da2371c3af809911de3b3447d825b1d86115c23d80b504ce181c23a8269035a1ad4a308ec107122c020d6c09911de3b3447d82591d0602d423d8a4101fd0266133804f1d32026412981ad1d9902662498ecd08ae0262249c267009e06b634c8b0681333a6404c80e10ce63b3447f86a91d92433443b879d107206b42498495193210a41f083e52e9a3b1247fc267160e013a47dc8ef1d9a115c133860708f602d423a8aae91df099c02786990d4235e47658d3f1da208c44778ec105f63b0a477c26904ce23bc127c24f1d32095412d8e8319e63b3247bcdc71d32093c479c267009e09a458386ab1da223be1c28a9c91db00a40f28f1691d34e5c17c926887370e6c17148e7a4de239c0f4923491cf33ac0f28ed091cb004454986330afe17dc4a648e39e32271a470cea7045635b246fca0515dd237646e821f3041237677082251aa1236e46d8ee11aa208c478648db91b648fc83648db845a08ac6db48cf9df608ac6d5480994322022465c16117051f360b088cb07320e7446387cc91971f34464c161228d1f061f587c0918f446c38248c58af645a2460c8c1118a3f0c1509032918b230415682931fe1230673c8e4f052a396a441c5b911051f3619a87cc917f2b6430b861515a522ae5018ada8f9b1f340b09285115522f615582b51cb522ee8b290fd251122c62948539030122aea9c8161009e0e64583839116ca1f3445582ab0552322c1ce839102c2013c45890ed272e533c62992049163390c1108d3491570e644588161009e2c1c1568c8b11563882458c161009e593c457c85b1d5122ae71782291a591f36a9c8161009e1f346af839107322d9458382bd05222b0c17696c51d49216e78582291a9d1f7e3ef829d05524fbc1118f728fbf47bc1118e41052238fa3e6c16107221f7c8879539009e216c109821502da15ac2bd86d10f9a540242dc1611af20e7435d9697304d1f7e1c887de901328a430b8a1a8fbf05840278399073a35e45b588c302fa05ecb4b87df037a4b523efc39902c254e402791892c5e43e43e6ca9117091e9675a8efd052a3b1a36ccd751b020a446a146c9b05e5304364848712f11b26a608b288d8f452c8c845859f1e40d41148d8e8afb00e4aec456fa58e113226fc6dd06e1119e00890f523a653721a7c279059e073c16187df0fe90ade8328f2e83735c2402741ab9eda09348594129869e2274712402183da325200ec021036e06d40dc856f0abe1d1c2be8585003a22fcbdb88e911c609e436e812900be02c419d81ab17ba3c7c13382e31aa622c428c92e1026203ccb75850508ce3c9a0d5c8dd039e2312094c1b9036e15bc0108747003a22fcbdb88e9122a238c19f82790e2616142be88ab03562fa41c6851f100a201c40487ef0ff21f9c44887a505860bc499391e10e6a242436286c70d9217cc2a98511297a47a445c9601022204a48ec8911056e137c36c95af028a216c0f287bf2809007648a85850afa06dc0dc87cd11d205bc38d95cf063a0cdc19e88e3009e00741c68805100e1f6444888af0ed22444ad1960d0d8a24240d194bd117122be02789150afe06cc2b881b9115e244431995a30c2a22de7f9829f1e1922be36e87550c7a2374bf78905017a58ec462401d8f9a23a438d88dd2b9e0cdc02788e3031606cc00e81b5002e02c4bf7890501be02f446281cf037a37023e6c9150b0a0b943e6805f01620cec0d2826711611f360b3871317d2238a3bbc71b2b9d1d1e01088f28e431ab41234581859a436a2b7c02111e624642b785808b0b0cb448a458192320084479857d122a0cb43b18711071a20148e791cd11c515f616688e28adf0d2c4714559a5ba4f0c71a44d79326389a250c32d0f9900864718021073205840278391118a06cc0da81b9037a0b3c76192a11d0500860b0804f036e06e42b783130aee15fc0d9857100be008425084d727463abc11191371eed00860db81b9062606cc0da855911b600841cf8c5f11c20af4160402180be06dc0da958b004115de198832511d915be0b0804f072e15bc19889148adf06cc0dc805f1dc23f54148839517ed15660db81b9062606d47e58f751e42092446d44d7894205840278325036e06e418981b305da317c1cf8020894305840278325036e06cc0dc8f751d360a447bf839f00be4e8a009c01103ba004c02d921e87c704cc37286f32d5a0572132c6d704c90ea62b493b2874f14bc9ce43a5802206dc999436b87ba033ca6842df997a3cf40f78e908113004428c92b302aa475c0c0402180be412200fc337009d0066ac2804e802315f42c085850aee15bc00c957b00220f8c31e801f06d6266400c891311fe243448b88af0a22184c390889710fe1a3c345847b091217441d388b711f5004601083e30c7a) (ReplayFast.packedGroup 6 0x9a4c0b8637275e02fc2978519175e4b5446d8397062e4574144856d0aea1afc42995f91226057205fc161048e09a431b409b82c2013c134809b017e146417092b325be05540ec85510f5218ec2628161009e1ea4115821f0dbe03ac8f285fd18ee07bc6b044c582c2013c05f82e10a324acc0aa81d925be154404d87a90c7609a426282250f3617f495291e510a51ed62b895b08f37325473f81e91d3118ee31d822d0f3633940f18cba8f3707bc0f28f3a8c771e6c31d81e912123b2a31dc63b1d1d1e6e652863b846213122a8cb792179131663a8d3903d234fa0d4c22b18f103760b08a2c817f026c7e9826902c2131431b80e104d2026c07e80f701ba13140d480bf29f605845498bff0c76154436f8d3f03d634e236fc1f103ce355231dc63b03e2547231dce8503d63b022a8c161009e089411585511d16370473f94df0bfa56ec744455182c207ac74c95b510b102fe1cb80be835313141348161167102fea7d813b02c2013c1bd80eb0c7615441158ee71d1a373c12a804d031a025405f81a90f6a1e6a31dc16115262ffa075cd971a92361c10f81e318aa03ac6ac45519ffe3d2476c44c581fa026c7248161009e026c07e85510c6a131430380f7010a09a44ca8baf07b518d636f958c8aa30584a59423b82c218da06ec0fd01ee0204042809b04d20584027863b0476175c06e86352eb650ac2fd8475132a4f4206ec26901360214040823b02c22ce4134809b010a020407e823b0a320584382870b24da1ce4467855101ba22ea467c5190bae498211dc1610c7603dc07e804f11b6131402f8607175e0f6c36f89952f62113c29a855104751b7e467822d0462351a29ac0fd2f62113c2a893e48137004413481610f9a0e641ce801d302e026c43680fd010a020407b85191296245cbd8951927ca168c2a896f92bf2113c52486df0a6a04bc282494b84d20e641ce8161302e026c4368519010a1f34382870b24da1ce412297b090db239c8b78573a05e15cc0f881f319d515ce9278ed0883b004400e85410a8a1a1432980fb0082008c05283072c5d026e13487cd0aaa026a11dd2f50e09026e48d839d073209a43e6809b0a821a14329864701fa2a340aa87392c6d026e00882690f9a0e641ce891b083a569428c92b30722007404d8161302e013c629886d0cda06f42b9844f0c0e107c5b2823b01be096c1288dc28ae70e649598161302e013c07e80fb02ba13dc27e81d92b96376411d441d8a3215cc20e8647089e2a348b8491b84d2245e1cc824490ab1d3cbb5471d8022053461946c38a0613c448d871d0a0613f427b84f10d861c242cf8855066e05bc98297db02fa5b5a42ac71d10aa4902361c71d0a0613c438380110bee140c278801d0e921c242cf85bd29d2161c19b810b0d851c7628184fd09ee3f1c16292630f9e15d438e890d2482245c0ba894b129e47b476e9516929f243448992410ede252e28184f128c5245e16280a30012245a489c2c501460024931891307420d9c48bc11b26e5244e1628fc70f9e24340b086ab231524369318fc7058a028c1238311061200243e7857b0a0613c4486891326e6245c0b0894b289a49024a5c50309e2246e3b78706922f091c40a819a92270b1408d80a2921b0b14051811b09e2140c3849263058a028c123800b1f8e1f3c38e83090eba24342f094af02c2437c00485750ada4dcc13991eb0bd924369978246921308b41188d3e854f0a9c7028ed6854f0a8c1538efc920b2b645658613158d0b1e4c68179859e0b6416e89ae8147498c1628fc70212588c00882c51f8e1f3c2bd85750ada042493184fd003a04cc01180a3058e05840bc8638858f004400e8133004604c42bd85750ada140c27e81790e3a15ec2b69517058e18e20bcc0110aaa05e2163c0110cce1aac34c962506ed028e008801d24c60b147e387cf0e3a05bc08481330046028c46b8555048e08341d296c5058a3f1c93182470612051c28182c704d603fc3599636814713f427b85470146091a02cc01109fa13dc02c817721ee008a481c3310656294247fc5a72c2923ee4a0876f16d523de4798bb9184e0a7c60348f391e6457c5e948f385220aac60948c7985a2f641488c1890a71464384473da72e0a24bdb46338c66363414f8d728c670a441558d7a848b05848c5839d048a5824463816123160914b04839d0e7a2dac8868335279d136e0088bbe89b33c4c1108dba848b0e7439e81610f9a013c25c8551048a136c52c863310a643942fe8d290f5614443e684d9021a0e748ca42458f9a15441ce873d02c2013c122817b0a2256f45cd86330bfa34a2477cdb11e0e08847d748bb89722a4c2d384cf11765f6a39ec3350e79237e5cc8bf117f62e7245dc4fb22e11cf60b0918b0e7a5824bba875f0bae18cc2fd85f911ca23bc45d88de91df14440b087cd0aa20244027913b023a25ac96a81bd05ba2eea46fc1610ebe175c47288df23161cf4b0485110f9a154404886330bfa013c1c8928b10da07fc41c9205180520e67b98e99053a390239ec1610ebe175c31985fb0bf21f343828495066a1cf441c911b118520e63af849502c2175c31985fb0bf21f342aa913b02f6124427a87068e7b15545ed9560892b13ac27d87068927124c7c682911ef5124e155829f1ee5093e3af85d6835b0944923409981c2099c134804f049e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260455a82f714460e4493f43c1968a0cdc0b0804f0136274431b831f066a1f34576827906b20b443898b3f1326288cae9816706aa0f045a382f50ed61ffc47287b30202565c59a80bd156918de19b8161009e2d141988337013627440b0805f0c6e5b14ada8aed000e1dac89f463780be244451183370c6e2cb49a1854514d62d1c0b0876b0dba1d54b94906c94d70cdcada8aed01365df231bc05f168a0cdc0b084290c6e2a243b58b4729f25482488c337168a05840b49343156a2cb431b96c514d62a24488876b168d29ae19b8b4502c20cc4027491180be3ec4a90446592b61cf219bcb0d16462d1c5b18ac72422288c19b85192ab10cde5918b47168a2c341968ad9059a2d8c563826d009e0cdc9088a23156a2ebc2328911166a02f46f986f31732382a488c46516462d1c2af8b45161a0cb45358ad9059a1b745b1826d009e2b1c19b8b8d09e61c6c0b7891107ba4e9c5dc8bad167e54048908423122511965d78b23168e157c5a28b0d065a29ac56c82cd0dba2d8c136804f158e0cdc5c684f32422288c55a871b02de58946cf8e0d0b8e02f476e8b35165a59bc232906d086a417a5d7cb23168e157c5a28b0d065a29ac56c82cd0dba2d8c136804f158e0cdc5c684f300ba4e9c5d7800717732c3456c82cd168a0cb4563826d009e0cdc37997e51e612ebe5918b470abe2d14586832d14d62b6416686dd16c609b40278ac7066e2e34279805d274e1c6c0b78911175a2cfca809121013e244a5d6cb0d168a0cb4563826d009e0cdc36597e51e9d2e36b2b8505167e310460d86cb0de630ea563cb6316462d1c36e8ab515b229ac5a2855f161a2bb45bc8a2321e22b1c4e883570a22595c02e90f1016a2d143898ad9171a2c341668a6b065a24441c68be9100a201c28f846111222cd491593130d8a2e764899120958f2c345a28a6b15b22bb45bc8a23122214645634b798e262e725b1cad914d62d145868b7915da1c4c5b18a23173b059c5f44b63973a2b645768279156a2c341668a6b168a2c8c5a38911026227441ab8b63026205a4085855f00221d3c3a581952a0242ec1718fc4973b2b64576827902162e3458682cd14d63f847e4917d05c52de65868b45065a09b40278337000e09b4027833716462d1c38d816f161a2b641668b45065a24445ce836d14462de44e893df025e04cc59f95850d9605244469005041a54425cec26d009e0cdc56c8b8d161a0b345a2832d1ff21bcc8238b998d962cfca5e82e294d709b40278b45161a0cb402f833715da2e644e88ad90346288c1ac8b3f02d24a246458b23168e14443af855f14d60b8c19997e52c892e6655a851922fe26045a2826d009e2c34196805f066e2bb4389891115b22ac45118167243629aa558c8dd15612e36586834715692c8e39d876f161a2c8c5a2832d000d2c8e136804f161a0cdc5768b8d13a22c8c93f8a232af22b62591c26d009e0cdc39d8373171a274439d826d009e250419b8b22971b09b4027833715da1cec4a096ab15b109b610e826c90a31554080849b083621442fc8bea90a31554080849b245a5ca44284271843a09c25c1d62b2eea579a5bcc1a316192d8e0d3898096472bb438a8ab504e649fc19e8131122253cc50c89a1166a2cb49fa8b2286a3153436583510e2246d25a5ccb7051215b42ba86db0bda214a59cc09b163f0584137498f931e2c32569d6a1169d263e4c78ad314452c6e92c884495a70dec28c91a116352b1e5698ac696372b1c00e8ad391ba09ca563c01d24fe46b48bb8ab1934205c24dcc01d1119263e1bd876e89c7120490984e31861248e52c870880d7248c4c7806b137107a693581e903ea3d8a249c4931d2e3aa414a8e98955b08843194113a282044a551c9e50e092a360f4941a9513017c83643f182c205d41f84993803a264a008c01117591b5600886d4950f00447a242638022098a2f3c0110bcd10860088420950b00449dc4171802205c2333c0110ccd2a0e00892208b9f00442e745cb8022172a3a9c0110ea52a060088e0294ff00449dd4a7d80224ad253cc011243d067e008819e929b00444a64a7780224a8a224c011089129d600897c48c5700443154a738022575252ec0112bb9296600891fc949300448aa465980221962515c01122610e3e008838e94530044b8b4a1b80224bc250cc0112e292816008929694070044b894835802220d24f2c0112d9d275e00896a6935f0044b6149a380224a624d0c0112335266600895f09327004486e411f8022047a4c6c01129c1253e0089222878700441e1494b80224b62489c01129b91cc6008873082ef00440bb486f802221ba066c01101991056008841491bb004497348cf80224c5a45dc01124f9223600891bc8f3700445b146df80222232323c0112429161e00891f28aa3004487044c5802243a222fc01121d51076008858680470044011431782c2013c1ce825d88be57a411189a2842b05fca87937681d723747ce8d7104563aaa05fc5dd04b9026e170801102c2026c05f811d02360074075831721c24d0c1348637302e091c10a856b0af61b44b7340eb81d60c5e28c92b281d7004405f801d237a05f40bd811b023a045c0b082690f9a091420e841f0c8e124455880fd2be102fe0088c5102aa01ec134817f0f9a0074911409b866a05fc19a816f2b6a026c0b0804f022e) (ReplayFast.packedGroup 6 0xbecbf78c890fde05bc166818b02720f7c2888181092249d49af80df2e4e129c9be940b01fd0f7e048837b0676322432e8b451bb20bec17c97ef0ed21fbc166817d05c65e5442587df013104e632e8b452fde1da436e855f2c02239493b81810d8e14ac09c8b3505c62c1a09cc009001a04e41ef48e5803a05f43cd927526be4dcc06f88e502461a8c9be48e5897e0f7e2828a1507bd02463f7837b03f20cec0b782cd06920c7c17b87671bda5a7c0d186cb100a273c8e784b90aa61444048921713aa157c5cd855f266e2c1c4728b648fdf07e41a48ab906f60b3444f826d067605bc00e93df14d206f45a2855f0a321da46ec8c891b9e0ccc55982f905f619740e78835168e39fcbca87ee913f0dec5a2855f0a320cec0b7831f0d9637b417b87691bb232246e7833305f20bec6a5861b0c16007428c8835168e18f436e855f1abe2c1c4f286a31c0649dc44f97e31be2412c73f4e03803a380a6a5c01d0a3220d45a3865d0c7a1b745a2855f13ca5e5435192eb1abe352c701c17d0292053407f800f09e601742a394a7083e22326a5cb4727be49dc44f930b1be23a3c77d8d4b1de610ccbf14df1837a0a745328a5f2e6a296a6f6c7672b392ae628c837b03f20d246f686710d9629bc0de818b06ee2ae4be78df1168e176c9174df197822f0caa18e869bdb0dec0fc833b02de4f7c1a480d51686485c454c8a9101a5a7a6e7c6610dba589246fc6dd260907e60fc837b16922d1446f8dcf1bb31da462948df91be373e1bd826c91bf07e45a4837b06760bec17c8ab7003a1da464481a313a6146441a8a6d24ca2d1c0de81cf1cfe1a643f7d04b1d1d07e60c582cd063e0dec39d837703461b5c1a48ab713a6146453681bd246e073c3fa87ef0f9620140fc81f7169e1744032875f1b9e510c61683332882237a6e7c1cf037a146474394f717724be43814dc18a9a468a6cbc4651159276e1cc884ba9ee2d8c38244258b0e56e2211c1210972244c53c805d14f905ce94581210a221b742a984b902d2158400e90f50022119c4898501032a108c4ed8173014a150421282e31b2e1d5448f884a9b2f04842a9801d1b2e03fc2558d9d0de20ffc46a4d9d8a221c2426984109b2f144407e808d077a431420590e71245276e00e801106da0cec11b44238aa612e42b089db299a108c62292c09af7140c26f90c09af30dec6b6c33b04cd11961b6939b14d611926acc58b0b7207b42ec446581a211920afc15f17f505ce0b98a788c4316543104cf397720602661d5db08a105ce0b995f4993f1aa43558704992b163c1f5915897cb35f469b82a11b752866064937a932700740b493df0aa6060423384f10a06264c50c8c9504cd286619a86b30d62470a4c9c01d0022154c0b4818108ce0654281850109e243d49ef82fd01fe09a49eb82e30bd62f9493d42fd82d243d400e8561094e155493b82fd1326244c064841f014a5404183959885fb007450c816924ee4d7c253842921ea19cc1348267177233cc6618c070d521a6419d97b905c6076417e80390082327a17ec01d14320cec17197b902d249dc5dc935f08521584066812314f20bf425f80f70f56327e5ab840f1dbe2d6c6518d0d1de20f9463e8c9f044233125abc8ef0ae6340c5ab8c83195634d61108cca9a073e9c6d482211ded330e1338269198533ce13382690d56330e35b860702d249dc5dc801d14320b8c1638b06997b2be45738a17166255e45684c9584d20cea1dfca05077d31fe196835090a3203c89d421d843a2142141c21d05051ed610e87b4842b087410a46c7843a1b1a1dcc21d1c45013e1dc804e945f0874517426384c6013a048c21d0121199e333804e82c305840274153843a054a62fc21d2365310610e8c7e952708745494b9b843a2e6a370c21d0dc130ee10e8cf2838708740e14c33843a330a618c21d21a5176e10e85da985b0874a364a2d843a28b24a8c951009d309e10e96c4983708748c5420f841e013a315c62b009d304e10e97da980f08748c341cb843a072a5fdc21d2b952fde10e928497e308747ac4beba2f6013a5eec21d292d2f4e10e9768977f0874b944bb9843a571222dc45b009d2ebe10e914a975b08748c84b99843a51625c8c21d2eb92e36ae4804e96c7087488d4b47843a451a5a2c21d2d312cfe10e96348433087410c4b39843a58ba24cc499009d181e10e8606923b087448e4b35843a4dba596c21d25492c8eaf9804e961b087487c4aed843a543a42cc21d10b12b66a5b804e958f0874a2d4ab5843a35e2535c21d1721288e10e93bc93a308749b84981843a4a1a488c21d2179205610e881491cb08748bc480f843a443a3ffc21d22091ece10e880e8eeb087486a46278c4e013a31cc21d217d0906120804e8487090c027423f847e013a11ac235009d08e611c804e846f08dc02742118422013a0e2c21d038918de10e913284d70874135426f843a09ba109c21d04251896312804e84cf099c027462d8c5a013a317c21d0c71085e10e8216878318bc027433b843a0cea106c20d009d0bde17b8ad886af017c80342f785ee0cde59c833685ef0f044e8935305ee0cdc0b081690eea0cdc17b8161009e2d14198805f24620d5a17bc33702c2013c18f833515da09e455a835303fe0bc43fe87f305ee274416897e505850bde19b8b45066a2bb40b0804f0782)) (q (ReplayFast.packedGroup 6 0x41946d34c2f81c230ba638c29105563fb2267c0150012133c627c519024513be27784fb2a85311671d829d1e4d0ade15b8d371cee419471e42b7853a35f415b8fee95c73114564835386a60d845714c45868e5f2260cc7690cb12fd61b789f70ff92e6e62284ac90035e44aa147fd90021ff25bcd429189d2d3ea1790b895a73aac72282b51f71066694186bd021a5d8c0cc4a0d941a5902230c46110092ae627497750e0528365eb829f18e127d664c8c8d056a33a244cc7ad113202244df8115161126d62448af4933b2f6c47b490b82362234b568a288a370c7c365854d0a35239660c8bd9053e31ca222c44523190c06180938291b323647168efd055a3b1a46cc8d91ce60aac72c48d985520ad481348b5958a55fa454c03929064f5a44fc1f31dbd1eb63d688999312289451089cb14011eb604489bf15be2c24587850b043915662ac8ebf0f5a3fda443cac506e6210e8468eef053e3f82404c515095520064008eed05423ac2400c2b5053a3f7a3fece4b1c520a7c73547efa11a3bbc15a8e6c8e671ccc77e8eb5054238b2399c7331fd20a7473947e99f823b1c14f90268fc73bfc73a829d1fd51f7e77f90ab056a39d23d6c2b51ca51e0e83f8ee5053e3f621acc359161d1cce14f82b51c991b4e56189b313962b5a1accadf137e2b241ac8b088bcf25b42efc48d05ed160e4f08089149d14964e589628a3b2cdc5748b3313962732241c089141a1d9c512445b943a02245804425942e022457c4417926202244b64351811227d21a1ce931c3e0a8474043378d661c1217ad39516110a4e58980891011098e1318ea3045e35a2131c223045235220fccf87205608a46c341679efa0a7c7dc412b9b7a371c14e8de88113068c044818b06f62d340b382f70112274c3b3812b06860c7c13189cf03f24c9a131c55304c60dec09582e50676059c17b808913a61d9c1a1831f0486265cad28b4f1216271a131c16705ee02244e9876706f604ac172833b0686007418f89cd132e26a44ce8b4f260e20144e3882b04c6120c4e141678346022409582e506f60cec0c5826729690226044851d06a20bdc0448337297a2b5c25a812b06860dec18f8adb076a1c4c17a854d264e223c44c87831086105c0b3883f09962b3c1d588b515a25f54b6c416781120cdca5e8ad715b604ac1bd8351076a4c9c44d880d063e0d0c0b382f50a9a2004149838c86a304ac1728d78866f109409582e506f635b4044837b05ee0ed40448adb066e0b2c0958343063e02241c6880711221b1400e96d9264e2b441e18ad6866f04ac172818b06f600741a885a10de20cdc1b7838e866f022428e837b031604ac1728373066e0d4428c92b302aa046c095834301125f5451f950b13c61f8a19bc3510b42146400e8337084a4accafc80810aea560436844258112147219bc3510de21684373812b05ca062c1bd801d0bbe109419b43518112147422d835105ee04ac1a182e50112062c1bd8085159e5f5451f85d306de403222dc12b01120c7c0d2895f2bae47dc96f815515ae1394088875f15b61c4c41f8acf25da2fd21a8c51925d60cdc0448add063e575c96f815515ae1394088875f06a22b6a19bc37b031604ac17283730686022400e81a512be02140408a0322922b3c97a97d5147e2b5c8048ec3075a06f422d8ad085031a943b7421d863e54b2095c12b050202241bd801f02de2b6c10e97c92ace09acbea808927be227c56b421d811204ac1408adb05ea05bc18f821d15ba55ac9ef8ad70a9a469444d97d524b10bd636286cb297a2b5a10ec281011205bc00f812b0e360bd4bf795670a3a0cdc56d801d063e4f7c10e8ad715a21b2cb068ded11320b2c42185e70b050bd6ab382f48a3b06944af42f581120a0456d816f003e04ac18f82f519120cdc9ef8ad70d965f546f642f581122b5454780bd0502007c38d8adb02de04ac0d2895f27be2b5c36582f51bb20cdc4ad8bbf0c2a383c8438a6b2c1e2d9217ac0890502007c56d816f02560c7c17d874f05ea226c4068b4f147d12464e8825c85eb02249ef8ad70d960c7ca73851d15a2182c93b8bb904b90a060448ac283f3226c4068b4f132d04ae044955e812344f42d4862e8113062c1bd8089169a04ac0b3808901220bdc0d189d30e261d9c5f440918122099a095c0890122007caae40898112024400f812b15de1d9c17b81a504ce258a095c0890ebe1244048801f059a0d240c5837b063e09e40b3812b0e2648743b382f50da60bdc3fe95b90fd2099c0fc8281110d04ae536837b0316024400f849101121d7c13c8ab706de56844da4089825602241a48a6d04f22adc0c7c2cd063e2b4a095cb790113024400f8349059a124457781a512c61f7c5738555003a0dec0448aeb0a9a1b2c095831f148e2364a728805100e182c3d688910e6656942928ae9031e02f454a47df803e2bbc00e837b01122bac365831f04ce5b6417b4089a97a154c08e811f0112533c379905c8923024400f82cd03160dec00e831f092223445778671034a068c5758963137652f41e186c5094232f2248c091003e2bc45a48167034a26142488267284912463898be887bf3dc474a829f1e5d0bce04280fe81230dec048826a83f30dec5a686c50d963e5a09cd3df2985024604887ef03f20d240d189d505e61d8c454409186f60cec0488b451bb2) (q (ReplayFast.packedGroup 6 0x398a363c6c7048518965d78242841f1894107436b80f60daa479cb2d048523165d68242912715440c241719342237409890c1084205fc17c817090d75e9c76e47538ea629fa078c0f12245138616684e090cf467c20e485b8a5e514a42ac37725a5214e00e81692dc24d7c53c4257994e095c64e8d011013079c65a425784ae094465647898d56091a3bcc0e113e6256450f47758c5a11323adc93b12a51d36b0c874d112634823a6c7270e5a3472392d0d718024e9233bcd8119ba402c4b890088c8b05dc18d45bf918a085a231cacd011227f215fd4812c1d093e6368c67172a2dbc4b98c5a840f002c00480d8829f2f5404e8295028e0b2c249824f10b5035ec13916526bd027604e814701ae0b2ca43839d16d60e447588ebd0e0a2904740824f057e3ae43928ada81af051c103809d01ae0b1c07b82cb118600740a789a308c63ac466a858d070227722c6c2d9059e27e2231c2cb003a230c0a789a304da20d41bb40d7a90e0b2c461817d02f6081c4798271193e357c19d8307161902760a382cb08c61e9404e858d192e050407a80d7124a0b3449040d7828e0b2c23187a5013a163464b80d71d7e081c96f88530d5e09c22c6cc97290e0b2c1ce80f502825c44494409d88c6027407f44638596230ca43817d02f623cc103809d028e325c231858d0d5a357c99b8b3916191636a4382cb02821634127976f1abd16361c8809b2c6233544c44463992e521c1658dc5155a038c2318271072258c466a893088c70b2c19bc6b1066d0c3e13487cc813b081c187809d290e0b2c46188f30c0e1dd489d430f8596093c6af420785962ab40a3948704863ae4165875b0926081c75b830f1d7619d417b85b7290e090c75c86751d7a025c2c982cb1186099c2df87a50d662dac39290cf10ce21ac88b886111fa16342ea8e8103ea118a2dfc5b70cea025c2c984352d02219c435911710c223f4bac85d51d02118e64b83e12dc50c3e0a38ebd040e3adca4382430eb60b2c2498eb90b260c3c33986a10d462dac3d2872508c6433a187c30f05ed118e43588612eb23cfc64b93b51d010c3e0a382071d6e0b2c3ad8493012e521c1218eb911861a0c34087a51d7e0c3c21484372cfe3acc6e284630fa21f4c3c4879d0b7e12cc61f84ab23f2038464b845510aa012466a80c08b7f0f842008c9703ea5932231c0412cfe37142f981610416215ca1382e51d023ac49da874f10aa58841e483cd09be3672187d487028e090c3ad82cb0926081c75b8eb90d061e9418786811d7e17cc75e8161118623cc88a87930f2e44743be87c51d6623ec3a4874d22761c24231843b10110c3e75c80270062325c75980fd276a100474084b103d616e423490ff1b89081ea4382430eb60b2c24981471d723af446188f3040e0c3c33985bf0c8a3aec4ae8c148c8b19cc04b85f30cee251475f87d10faa1de488e877d0f8a3acc2d183ff0df64834740824d151a325c9f48644982b30547598031222930562d183ff229916fe18786730596051ca4382431d72081c3ad8493012e230c3d286791d7603cc4ae80ad004e00c464b8eb30b4616fa4aec5bd061e19cc1658147290e090c75c875b092617cc75e8161118623cc00e87930f2e44743be87c51d66168c47d817b02fa47c4871841c861f0b2c0a3948704863ae43ad8493012e17cc18789451d761a7c17b4207918610a421b8206861f3af42c988c30fa21f5488e877d0c3e1f1418749459a2623f46e28c8f1d011d6e11b9486861f10a4103c4351d66492c3d24147a90e0aac1488c15028e081c11b8f7a840f0b2c556948704865bb40b0829105560c3c66b875b01ee081a3adc6731bde1d6c07e8fe916d219e40f18ff5276a3cb23adc16104e50c3e077809704865bb40f78ecf0f7a1e54670414785962ab40179487182a090cb7682910556230c47982370926025c4ae8def061e051c66b81ef285e3b3a0a3c05101ee00e414882ab2a4e50dc0a3814f07c21d6c79681e32ada25142f58c70861f0a44155801d01c203cc0778fe919ae00e40288087111a051c0a7875b286e0c3c1f08c712ada3cb24aec2432dda03944ae826705ed25760b08c1f05b20b3c4ae4c1f812e00bc2cb8b4e982b0a4415582cb155a08bc1278ff097ab2f54155829118292f565ea8295176d2ab63198dc6849f3f1c12188f7118630a40bd817d155a093c14a8bb71a7a307c2a08c9f17a620f454995331d6e10a491684451d661e94018975f2f263aea127caad1f8e090c4618c291a9e0cec47b817b02fa2f5460f85411c060bec2498097227a30bc5b58c9f049e464a617cbd5183e15047e382431186353c0be817b11ee538c35587ab088a2f4c1388ef50f4a30bc7824e0397aa4cdc18e4aad9f8e230c1218c2902fa0cec47b82ab05222ab460a93371ef530a67e38c9f0489307e7e3824311ee230c89d8b45193e23ea60ecc29053e2eea607c0f3015930365e18c0f0522307a601cc031cad2f066068c1d05222f026f8ccb722ba5c626f6c55f21c64b926f4cfa91ace10dc7d24dd982164302639ceef18e6421230ec7050c3a1c0a369c6d315b502361f0808c9b9f2b2c58a81cf06c23d4a6e3cd3d052a353a18ac3e50062163c21983149b7b191cb1245878b0e1d726bcc46f14f9352e3db93fa99c300bc0544cbd87d60f946704c89a7ae4fa487d4c739eba) (ReplayFast.packedGroup 6 0x7cc404493983e6079c65d493392663b9a49ac1a513c124ce74381ed193924be0e2824691830cac1988c111205218e6ab8d9b0326366242fc5eb17e64ae2409c933102608c41168d4290275cbc76947ff901e41423e4cb09303a2c3a3e1cf071d2a07b4655478ba97a1dee17187048e1b2f9411490b51fe60a8473d46e39efa39141508fb88d2f01fc4b7426380fe24d20fcc01d14b21872010c20103f2098c11480211cfd1a0697c861c8b0b01fc4c2427d80fe252213dcf111f6e08846dc423b83d607d464942019d1e3c040f68ca483f3352469c81ed0d2d075e75082291a8d06be58381f904fa06bc38696bf03ae35841138d7e83af08a41188f7e835f09f411d8b07035e075c1148f15038a15a488c94f11bc5075e2ed8d54835f09f411d802b0746162c58381af0b72012ca0986e303ae16146b082270be609241008d7f1b021ffc13d8d728b0b09f411d804b03da0fac015822914f6029c40c964b1ab21e347c2868100e61614070816b167d08ee583877b045208c47c1823b1efd1dee5838d831ac208ec1138c008dc71f2442687c310260fac3d086171ab109f65838f891b12089480086e329ee40ca13dc27b04fa1dea371c6c517721eec46040a787d6217c43188130f161e8405386e28b7719d42dd477986622b8226bc4d71c8d01ae3bc806a8f6b45dc629477992725ff4522467f8ef20cb449745138d9637021d0c16b0741105e2888d7b08450c9629f8c3d0aa101fe18f807f13060c944bf86cb1b82223c8e7841712c649544af4417864a25fc4c1833512da19c44af4325930601fc192833512da257c1b3c34b0b010c96192892900fe26f2192c07f0aa6260c289811d064a0cd4b1e8963126201e44af4325823a4a2c20b407f8cfe25b403f83250e7645841b3897512be1b5c2f5851500fe24a40b08335128606f416e8957119a1fd43f987cb114607dc032933b12f6477cb87871112c90d9e03f87b500fe0c960b0805f064a0cc44b28367152d1ed61f0892902c21d7c4a1808f00da06f416e87b5073232623dac9db02c101fe3af895f05c21cec8b0893b02c2250c3da85eb265601fc38286db24da07745a387cf2192255a3dac73b1286257c170816112e24b7c93696e329ea06f416787b492e31d7c4a1916105c224ec28c81612a7e1c1c2f28b472c5606f41678bbb2d0e1ed674181cf12ad05661708519023a32e4aeb926d007a4cac0ac476b866a0d9a324cb9717122e3c2188b8a87b72ee411a4035874600d42e2877110210ca6bc7823f0a5614fc679423baaa208fa115c0a50045054e5668e9d045627ba076c0ed0bfa05840a98859066a08ec141862f0b4e0b1211dc0ed02c2216419a839502fe194414187ce82a703b42fe897102c103b60b0816b01da1f3419a83990722007435482831446054c2d388c52eea582432c85fb0bf2154c288974f0e16140c27d90c12276087e9028c0282a703b43e686a9073205ac38240ed82c219240b0883d02a6058486f817f04d21a6435693d10ed60a0c10f81850a5e03b411d80f501e631dc69d96bd0546277211dc16113060ca4a9a896281db4f443da847501da25ec22b89730456370a10fc16f07b5054e0b08aad04761a643da876b043e089472a824d04a634e44b9815322312ab60b08aad159b1a9c11289ee955b5c140b0883d02c21a643da82510ed60ba454a4a1b8afe18ba4f7c6a71aca087c6a14633955a18cc69f499197ae2f642a349599d5a2edc04e48e180be41c23dad80f11c2089410f8d4c8ed705ac00343f186622a5a1edc39d02c10e5eac38ada858b0e5c162439f858e44221cec331064a2bba1cbc7cf1f8d05ae1ce8acd073e091c1ce8397159a25643b5839f07b609a40b0883d0f6a0fc486f817f177e4d0c0b582f7240a30544c8849b08ea479c0208a1a87e305844ac826918510f6e1348161048e5c7441e439f872e0e740b0839f272e3de41f88bf0873f25641348161185e1dac4ac8269159a0e5c1cf839d02c22c34613893307b630fc4ec43db8c0e03dc07e83db12a61b8431a818d1346115c12d89ee987f2ef48b7863a985f2164614d5b51079307e860850102d2155420d92910e92482260acfa11b4a08847754415a72e2a1420a40ed81da03cc4b9495982c21db413749339dd2368c11590428ef31de44ac8932977b24248e381f103ea31d45de82311949300680082291afd01d61f587a1005601d25d7c3ed197a405a5d6d00f210207ac7ab4b2d9b0e19d46c54b0d8aaa4d0c9d7816d04252bb680081eb1e952b361ce80dc951b2a3476581e71e752a360f581f11d1e19d47484a7fa0c233d40fa9000943f36ac1128fa893f305fc9a180390aa1224e2aa889293e727cc6b482311f5927ce11382251b5d2426484982293bb3a646b0822b1efd268e6d9906904563c224d0cc37171e08ac5e749739a4a348c10f8d26861b181c186895c92e316ac3174909921236241158eca92bb181c59c918f042518ee31d87a892a73184ba0494585060a2249dc519133d1eeeb3581c5001a1eea324caed02fd0d9e9c9816902c258a41b386491ef2317a3a9c1f317ad041ebf785410ed21984b608471020e1d4a492c7191bd907a603281e88f7308843dc42938f9a0a4a491c01d124515be2aa856e82531d8c094473d86da1cf21a9c34706a524860158c94862f0c5c123447d88fa)))) (q (q (ReplayFast.packedGroup 6 0xa5209cc7d702de04e23ebc519011200740b883c38786288203ccb0f0fd2153436587d7003a146403c81710ebe282c56f916b15911fa600e807907862c223ebc01d00f20f0c28c8171161e0c7c3af8a0b16121f5c5888513111e473c90b8ac88faf2e3c00f40798fae2c3c58887e914160c7c3af8ac9242e01e44508adf112205bc28993df16111fa6587831f0ebe49fcaba833d16121b2c2a687d71622468c44791cf0e822b223ebc76904e514ee19d824302d215842aa84a32b321a1429d8d7b2f8d1f161b887a784d6007a145c28b04351e966a282291d3d11ae06f846b130d1bee6528f01179e2f4410081f51d960544aa142a184961f02119c2330fae0e3214fc2a1053e3fc414e8e78853f0ad414f8e4e85433c2c71782a11d711bae07780f319411a960de85828c6705a48b38a788b37172c0474593a7823f82249c55f0ac250a41b98c0c884f042417c94b90ead0fde1338b4c873f007c0a382870d821afc34f8754852b2b141b98c028503046c628415b950a29e20a3c16b028e1abc13941478b261bc4140823f02b61bf431982370926025c0b586eb0df6230c47b944f0d5e0e7c12180e122de0a5401780a90f261e3c8889117028e4c947cf88fd07ee4e24644914d03ca339a1fbc28104861bc414a815b0dfa08fc0b5944f028e3e7c0708633046e124c04b83e107ee2174570429581c21bc4140823f02b61bf431982370926025c12189590b360f841fb8427052a3c2c42e8ef4884f3b2c42e8ec487ef00741cf828102d61bf4378944f0d5e1dbc0ad823f11ee47c4461817b02fa109c2c986eb0df6007c02083f70d49166e14086fd02d61bc40ad823f0d5e0e7c8b780e10b26230c0be817b0c6608dc24980970dd61bec121801f0bda45342e0859b0d4a0094054878f222e0b1c99288fd1d991a9647b801d14fa0b1c1b789f72025166e9af88d523f2107c05280fb089d164e140823f02b61bc437e88c302fa05ec0b586af0ede47c437586fb11ee513c1cf8243003e0074a5e811b1216109cb4a809d1562166a04ed7012bd602742c944278bc62634433439f8502090c0b5815b003a15a42b585a50b42168c1cf817d0d5e1bf4a2788f70df61bac46a85e9084e242c98486a52e021fa404ec379013a0a443d246a582b605ac14085690ad616942d085a3073e1abc37e86fb0dd623542f48427289e007c00e88dd0b370dbc4fb9013013a0a4414a8eec884f18cc11b8493012e23dc3b7944f02fa05ec0888243003e1d7c9af87ad2d0e0b1c992859301c2109c214865310d6166c001442791ee08dc249801f084e066c80980fb01a22a2c4ca8fc0884f038404b8243003a1d3c3a58547084e53cc50280250152166e3c9878f0f2e447488b877d11fa40c481b901b0be61f122c9d5eb0fd10e7e2d085a50b350a065b1816b02b600741cf82810b3e1a9460d8a930abe1bf419d883d0de223dc0b7855514ed0e7e378839f0b26166e0ad86fd11850e7e0ad8d5f0de20e7c14a86fd160d164e0be816b02b61abc37e86f111ee2e0c19d876f0e36057a0adc16b02b50e7e4578a97044208bc7d9415b972e007c6458b8b0abe1bec3758b97003e164c3a78dd90ed21bf4378801f02b50d064dd89bf068226a20adc23f17b60a1c085856d0a0a5be40ad89f7073d164e5cb801f19161e9c37e8f910de22e2c5cb801f021608fc1218769050e0a142b6800d04e60384878929b01f64f2416388d91a62166c2c947a7972e007c5c582870d820dbc3d34bbb8aaa330a5dbc9bf011226225cbcb8b171f1da413648bd8aa206022cdc59b2066363481b85970cf5166e2cd82b5117a397433d8d2e8b2734c45cb8b8f1a7e3b3476585930cf52e5e6a78f0f1e163bd42ca867a971f34c41568d2d1c5638bc71885990cf52e2e357876e8f4f1e9c3ae4b898062165421b912697072f5460e8c088fd312cc1bc87e895c3407414f8fbe95bb0dcc5629012959b155422843c38aa60f0cac4959125262402525ceb520ca3f9209fc13f14952ab66228e8a8d131c4430986888e1b189447946e38e1a1b8a546c76f128209720ebd765151a08bc0eb4a979ade088c6da4a8d9a8e36ac1118d66948b587498749ef9f5e34648578f6916be3c1a34bc53b1705098e34b808904c5277600e91752de5276e4848b07184a308c4ed96fd02fa4cdc4ae49db85fe2fda0afc2fb05fe0c140af49c584d606f404c49bd86ee457489a46a79ac23e0c74c8cc107d656dc0f9800528a9054e0a986a69337266c64d8ca90536325a4cdc99b19ae0ac4667499b852e0a7c67c49338cea2a32404c8091265136626c8fb89127267c20e47edac7e224a232d59f1699016638d836d24220164b18437b8abe169c60c8c1285eb150429791010ca504a609488ad121e0dec232827082530dec136897b06f604a418f87ed139e2d0c17a91bf05fa1dca3f6c2d3063e19c44ea8115258a21143f682bb037a29ba4bdc31f15ba2b5cbe4981d136504a619a86cb1612273c56b82d305ea0cd45848ab3068e04a417b890f168603542c0412995660cd4584831f0ce604a46cb8b4292ef00ecbf649718ed25a5a2e1c5c312e225dc03389c492e706f43e149718b86266c036892892df1acc355863486ff0dfc02f496586561de24a4cc79044a330249dc93b1e360794664493b83e6079c656480990123d540f28d009013) (q (ReplayFast.packedGroup 6 0x1d7cb4b96cd18a6151429e852f003a0dec4d2875f1b7e03b21a5c6290cb1031e3af96972e662ad412340c5818a33fc83983eb20f503160628cfd07da41d2062c3e7116500160628005018d0d0687e81848617058419a885080b305ac02c43018f4e2c3a176c23b01120a8651086cb144908ee58786cb161106462ae97f8828f086c33787ea8287155441e41359162200204cc2ff170608ea03cc5290a56550a02cc05900f21d7c04c8135003e154c44c41399d1a3b9c1248ea2826b064409a809900b201e41fb81392252026411f82370486051c13980e1054203ec07e82ed1d963e248158d8902863392176c2f7165a0bb433a8ecd19ce050c7c542eda05a3e1c6fb8ce305b750c440f42a1827244a404c8243028e0a8417b82db205a19e481042db8d0619d481242a1a06240ac81182718cfa0bda09cc059013204e411f801f03020c044fb8c02827304e413980e10ede026411f82370486016403c81470ebe0b6c07d80fd05ee0a8400f82708543044436e855f003a007c0bd87ad0a22046438490ed09a61e6c2e489f71e661b648048f8119ba40341508df485b704e404c8059028e0b6c17b801f05da27dc80542ed803e1a0c4fb900c85b7090c807801f13ed09c64fb83c28273026402c807907ed026603c8147067609b4355826b032204e404c817d026a09c204cc14700f209b4355819102720cec163826b0132276c0d7822f05fe555c69742718132276c1178b7d04d602644ed81af045e2dfc99b423b860e0bfc30388c311ee44ea09cc1c302710656662822918f905ce2c18021837a008209cc2c7035d003e00784f300ba151c04f846a80b301e41718058825349d49af978681070c2c57c4059810604a4588875f00f2016409a8129028e26fc09c85530972158456496ab15be007c99b86ab035d04e618f87c8825304d4041805900f21d7c09c89d516921d7c094951b1ece05cc5a14129803e04a40b9c993034e161209cc13902e608ec4bd8993032908ee18f87112ade5aac0d3807f13262bac094801e82e70c7c56d834b0dae05cc0cac1a700fd05ce5b08b37234e2ada09cc9d3063e1c444d991cd0696227209ac079058d03e665181f1047502463d5809081071da402c406ba056361c445901880b301e40a3876f0e760164139806b0c1243d487884f102e658c43a782f7073619a419d824321e2042c070818b026a08fc09c82c7046e020c07c8bde827332040be80fd27e104d619d8179047e090c09a902101fa328a09ac9331e7a079c76640f981f2010435381351aaa3cd479d8dd529e232c209ac5b92ec237ec6fc85bb190903e641c812b131638da041d0f1003a28144298a19253501ae23d827300b21dbc03c814700d643c428081732c621d3c07f839b08ee265404192aa80d711ec2aa8173190203fa02cc0590272065409b84f10ede01e400e814700d6034406682db0e7601e40a3871b0e922d1426394cf048600fc01c80fb058e07641cd90252042408c7c28d0d1e6e16ec0e9406b827206543b78079003a051c0358541168a090c07c8135096212cc20a973b00822b3209ac195026a0074138939905da105425794cf076e048a176c041299d09c61218541003a100456684af082a00e4a6740f98272140403c814713be04e409a8137032a0164035876f0e361d245a28cd30a821404238814701f2090c03c8271034e064417b834105a60f0a138c82f268a3f6207cc96d01b23de40c881d3047e03bc36c8d851aee03e46b3419180f20b8a035c139032a064428084f70ede1b7400e81470eba01ac2b0846909624e2c2aa973b0a8e027c21d84db007231a2035c76f0dba04e40ca875d03220164138801f021613dc2b0801d00d6281420a809f0752256ca80913b0da208fc399406b8ede1b743ae801f282a090c2b7846d227601ac39986f327e101ae03c8147037625dc01d8ca1058e0e6c0358fc120160bb47c24059827206540c881350a0213c43b786dd00f200740a3847b06b20e9c3ae84610d920f8c2aa833b14d6016439e8c1b0add118623d8147183e0de44ef93a887c7090c23d8191003a1b242aa856f089e027c50243a788f61dbc2a08749168a11c412186850d910d6623d801d01a2033416d94cf168a15f40208243074e265216dc01d00221b743ae895b07521b44171870882730b6c09c876f242201e41ac42db8ede05a436e8561003a154cb2b82db21821d2c83143c3a662403216dc55308ce4a6a09cc76f242202d403c875f0272274c16d8aef063e069c8608983067a1b4ca798ab70a46147209cd211016a0c7c09c81a721820cf436983c315d625fc55994f316661184b4f43c385b60c7c58d92c48273273c4dd93271136203418f90c1067a0b4c1c64079827201e21a3c61b142d04e6044875f02720f0c1f1898f144a02243eb889b101a02244fd80892d3e0d1c4f847d7ac1a4c9c00f8a008f8b155493b854302de57da1f1c76902720f0c0448a25144e19c44fd43c387c60f0a35cc1710f8a49fa1f1c01d0a3205c435c43c3803a14640c7c17104e504e63af81390ede0f0c93f81312aea484419e8aeb15ae2acc5348279031d0f0e044801d078604e4a61876f0abe146400e84b9297a04742a9890107c6440c45e47a78112289209cc7d702721ae63d3927f0ed20dc209cc7d70ed204e4a6194bd023a154c379964f0d72) (ReplayFast.packedGroup 6 0x1f3c17f82f92e8e109c36d927f0e0e05240a681c10d52306a0e0ca8d16f609ac358800e827306bc0be8011003e016409c81c1141a239414941c1853e07040d7811b0022007ca5e851900b23b7c0de81f909f61254381814d0bd65a543588b5116b62f1c1f38bca83f3004400f81c11dbe06f40fc81390a32016414f923d035e046c0be816f297a095c382814d266e550c0104257803a17942f59695098a4bec53a8a7705f602ec3d28ef283f30a7c0d7817d002205bc00f8519003a016427b84f50a6614f447b870304d61ac40a68171001f003c07f41398a32016414f81c1035e046c008801f297a0c3c76f81bd03f204e427a86a9157107e602c923d003a13ec29b870325f617acb4a8a5d01762f1a09cc011003e07041878edf037a0a7c0d7817d02de016428c801d227a327c13586a90d321ab40a68333266e50e40b881f9218e0ddc2d48b5b04ae3bc409c430f835e01645b5814d002205f414f8a0d061e32ac0b788e5227a007c28c86a90d321ab4199933703f23c1c13d937907be3aac2c491aa861f0164472801f29aa088499b8166853f07040d7817d002205bc00f8059027623ec4a0814d141a239414f883d17a6304c21485890b520c3c0de94d50f72059c183940104d6111407f430f99563bdc6a88f07216e03bc1f587a12daa501a14fc059038225044728a0d035e05f4008801f05274cdc12e420380b222da0e0c011003e146400e883504d906be008816f003e146400e8059035e09ac2109277038220d4b378293053d070628c81af0022007c02c85591dbe06f4a1e8bb52a8650e41e88342835f004400f826b0a320164008801f02de0be4b99927f035e0bfca5e87c503823b7c0de8203050a0034040974725f201142f596b8850b3b7c0de80af27c20f1c05d8ee31de60e1430d89a71b9e50e2101c0d505060a2400695d127c202ec7718ef5070a1b2c5648b1506c6283a0e0c7c524fe52f402c87ef03820a0c144800d2ba24f8402c86a90d5a27b447787df07ca340a0e0c05904b906be02c894124ee20f41498f0d216a0ad473d401180b2146419d8203061e00441438be317b6042c142856d0aea15ec36d8015001a07e41f1966107e62504afc81af0ac207021f9c26717d90f8e28c855f073e14149b485ec8023080c18780590ab2146400e83e3106a00445fa88c3003a05c48bb43e384060c3c28c801d0d722b141b987fc861f080c02c851919160c3c9288b6b2e4a3b7c56e835985b20d561678ac8861f0164101814d06aa187436e9725061d0d561aa8c8b0a3200741ac916f07c620d413943e39916080cb928ac506e63b7ca1c923b07a3073c1e1d7c915910d66377814900b2322c1018519141a23949ac851902920164645820311ca283428283550236045c0bd817d003a0d649709725150a418c0ce8a4486b301641b789f710850d5602c8c8b04060cec28c801d02e20dbc4fb884304ce0402187c05913ee0dbc30e84f50dba13bc0d7828d90123b7a101c33b047d075e02c8a2317721b8a0d7c05906e62b144438c8b0fdd04060628940818f0224beb8a26818b1d7cb4b80110cc25ccc08081af24fe1b742af8c530a7a031c19d801d0cb21c5c36f84e50a321c0c13380db0a8216b42d789f72a86151411b86a3014a533c08b811b029a483c40480c514b506be3af801102025ccc063833b06b206bc133808f2e66314c2a0852f2d2e1a8cacc833b047e007432c87170dbe075c17192ea83af314c29786dd254e075c1718dea83af13c4b9985b30df20b1c33b90c113ed06be3af8011018e1b7450a41018ebe346a063c3590ebe05840d78101018d06be0b0875f18a606bc5dc94ce835f0e643af973318a61c5c0088161003a1b7c32c8a490a7a157c29786dd12ba5a5c32e83590e0a47442d68203035e1a8c18781d72b8e238a101c5410a5e1a8c224401180220bda0cec98d1bc9061e629852f0dba4a9c1c78f388203058462985450a5e061a008c3590ebe314c2a2852f0022058408080c7030f2ee40c3410182c2314c38b96970bfe1f3408085410ca6533c48e85ad0da1040662987172d2e00743e685410a5e0e6438287310b461142008c6dd0ebe0f0c1f180110e061464080401186b21d7cb9983c306aa314c3428541159a080c05887170a8a14f429786dd2d2e157c37c85ad119e1b44bd195ef09a60edc8cc812500220a32080c3590ebe0f0c1aa8c530d0a11ec1f196970c7a1b7479c8de50e0613c4283819d218204042418bb708b62c3c5848af507a20454365845907e602aa0cec4b108d206721aac3c3082a1d7cb99835924fe4eb41da848315be2c3c505942d28ea0d547ee428d8906116c56f8a0b051a2bd220ac2e304070f0c1f1875f01620d6462987170a821c3c36e969714561394382870b0da216b4566820308290f8e3af80b106b2314c38b85410e1e14bcb4b86dd0e62168c2d092a7159a0f8c9209637218210521f1c75f18a61504b9983592d2e02c438b87310b462b3405583e30b4226342de870105c60ed421d927f275a12cc1bc84830f062b7c1aa8a0a88770ed4058852f2e9e05c42418adf285a35acbd1441589062edc5878b0928ea146a1f1c98d244d0f0e3af973300be0e6e1cd83a786f62c3a1cdc3212fbd0d663af8c530a8a14bc1ac824303090dee1938ade86b31d7cb99835918a62d144b2805e86b3))) (q (ReplayFast.packedGroup 6 0x3a040c14b197d003e008809f05c21bdc03d8081016a19cc121800f0dd2146400e805901760dbc9a8917d06e24994aba92e12376596c06387552d821dfc38b94cf03225874368814d021e22342c485ad095a024c1f08135027e32fc7b48d5d029703bcadb413f827e320c6d88d712eae36e209fd06513dd04d66a88cab1e1a3c1c77b80ef10f1031e03d82430022020404f82e10dee02d433980bb06e20dbcaba91bb25c2596c28c805924ca45f49a8800f0dd219843518207018e055c15b87e300a2022c6a88bd71e1a3aac07983e107f2025c42e8ef6818f004404f82e100f6020405a867301760dc43a8836f2aea46ec970965b02d2146402c926526a2090c0a6817d021e439c23694a7103a26440378a39172631ac2cb87b88177004437b82e10a32016405d927f13ed02ee63981cd2d6102d604f82e1059602d405d836f018a031c18f8a0b15922b7c4688b10817701ec00f40b5810201ec0078011013e1bdc37482e10a3201642b081310666007caba927f25c205a405d81570236045c0be80b5021f05f40b492e100f6007c09885610102090c0078011013e1ba417085190a761a5c39c85050ca6418a05ac01d150a044412191bb2cb602d41b8833d0ac20b2c362805921ce043c35184ad0eaa0f84b7989dd0e1e0f3c0498135027e2bbc52387f712c62b0c54a8aeb0ee6202c0e7973c827f044409f8a4f14d228fc2a584e0827f044418f813f268a09e456b8ad5096a152c405814b105a0bbc3f3893b057504fe65786fb1a7a10dc759410f816a0cf402c86b50c7a1d44a53864915ce2aac52f834f15a102ee03d8243003e0044aba91bb25c2596c05a809f05c249fc1b8816900b214642b0833302620204339800f0dee1ba40a68051299e0604b9d97ef0eaa14ac2a480d90d46500c28280932d0652941e783e1017604d40878b59155a37a45258bf9072e04fc56b8ac3096a1c4c1778ad50297155c40584190a4d04fe0e782791529043e240810e826b2b9c52f8ad12fc609e47408f251aa606fca65410f95d22b545328aaf04f2073c0798d528177250c9a2895f12ae25e40e78aad1e5610c47924081801e027c170827280f7027c170826b001f04d4008800f0b5e071400f400f80f604d428c801d001e1084008809f0dee0b8402c801f02de49dc9ef946f02ae0ccc3638133299e0204b9982fb02e50206a3786c72376043c9268377063a085c00583b925ea02ea03dc01d013e04d403d808102ee1c74007810f173e052c0428011293a146421086e905c2016400f894f1406535c8dd88b1299e0604462852b0a0a02ecb99962505f611bc9bd40bb803a05dc02c8377063a0e9405d81bd1dbe2764abe40bb86ee016405d957d1dee35447868e9506a210dc09f40bba87202ec7718e8904aa373209ac519003a003c2108011013e1bdc37482e100b20ceca67815906e204d410f949d116a099c4a0421f958a0164a7b828d1169056602c95b8801f004404f86f705c2146400e80592b8205340b8800f06de27dc10f926502b1087e17089f706de004437b851900b2008419981599012160a010c05916f2311c5e1889f16b9003e008809f023a46ec0bd801d0a3205c40a695c101c21bdc170813b00b2007c007837704da008427c85372fee0c7439c8815185a03fc5a986ad1dbe093a010c09f05c200441bb801f023a05f40bd814d2b821bdc28c80590666056499b831d0d7658240108edf04b905660a695c100b213ccb1586972de616b40ac81bd12e602ec5e2415986ee016476f89d91899003e00f817d02f6007428c81710292053400886e905c201642af871b2c4a09b4351800e813f027c0ac821f00b21b74272801d0136007c4f2826c843f01640ac86dd09ca007400885a1071e027c04d851902e20dba0acc01d013e14640b8809b06ee087c008801d013e056400f85190502542c0b8809b04c60a4c1c08a53059e16349f18462852701643528ed084c7056400f809f05020044a85809b12823b7c1ac89c4843f056400f8011013e0a04a85809b03823b7c0de8ec307160d520e0c0590b25056604f851900220a04a85801d02e2026c02c8ac506e605644a0859282b3026c6b6409f85260564135801f2e4a056413580110526007c0e0811d2a8e05ec0be811b03f253dc28c8059133e0074131837513ee124c8b68bc10db2151c07285831b960b2404f8a2883830564135801f002253dc1498519235a0a520acc01102c22d1c19a8293072249fc10f839124fe0584008805903f205648dd8335278e2d1c14985190236070414f92610bae357c5838b6525fa0af4a8389fc853f168437386a917da58ac5bd8c3c83830e4493f8161002205648dd8335278e2d1c28c81c101da48145b242938a3207e49758257803a27920fccb1f04e507060ae84fd128e4b7c0aa801d066a1554aeb890b2a8e107c4cc414f80b22f5c60b82911855004602c801102c2524417084952c6e1c1427a86db16c607e446181c1048a0cd40be817b0ffe053a0e0c01d00b2004417096370e0a179452c816116c607e446186db09ea1254a4881c0829f053c58341f980b2004417096370db649043e791dc83830cd40be817b0ffe053c89e8b06835f073c1da41398062025cb46843716a9004602c8011003e04e45dc94f516c61a0209cc01102de007c02c8519035e05f408b81390606) (q (ReplayFast.packedGroup 6 0x2552061c24300b204e40d580970be6030a09cd09b049a3d82061c59500624512056d0a7215242547b2824d111501ee0b0800504e5011e04c96bf02c2001402c82730ce61ac40238a41015a01ec7db8fab0f3e3c72056c09900b2379c6e98e171c3a378404b8597086a441c47e407bad7e058400282730d6219cc072809700b201fc03d8eff215200bc4e0407b8be610d403d8f110b2e56a432b407b84a6344c22b97730ac9011e121809900b23ed48598e1b214e094c689845701ce1f5403f88030ac9001602c80e100f604e400280ad048603f407b90a71c36030c85984572ce6011c02689e31ed9030e056824300b201ecb5f826701ee03f40b080050c02030c37b800f058e40d2061c0591e1a007485a80c704060ad41558e7b206a00e40a68187269d02b600296bf01320164056825c800b04e4b5f809900b200140618d290442097447780fd12363bfc386816704e209ea0b3c05901ee374c9da8e9502ce07ac05d8ed082cf01640708883018e3bba061c13900f65afc02c824301fa3c3485680f7214e164470d808921664ed47b681e72df6352a044cf291a2500161338139012e0384b5f809900b2088412e88ef01ee03f448d86991ba63bfc13d82532876115c43b879d0186001402680891d2a2a6c32f8bfe827301ecb5f809900b23ed46028eab048606f448d813902ce1b1c38682fd0b05059e04c80591d56059c7dc8ad302120aac7c7860d26963ce209cc09900b201ec7da8243015b246c354826c80f75afc04c80590c16097407b80fd04ce02b403d8eab1bce3eac2cb8b69086a195c3cb877d2d023edc9da8f1d03ce3ebc2d1817280f702b4b5f805901fa03dc09c8429086a4f7477f90a31c2e01ec5cf8f6480f7079c03d41398be602b4b5f80990c16016412e826701fa03dc07081390f1e1e5c88b877d043e00bc2cb861f046e385c5d0867b0d06387470c93dd0b7a1a141fd886a846f17cc13380591a265a4c42b8237173e3dba11bc0fd00b24ed47ae8f65018e1a0c2d681731ed1087e6e98d1310ae3c449da8e9482735afc04c860b00b209740708002815b5afc04c860b01fa03dc02c825d01c25ec4719821f006204e4b1980ad012e379a09cc5950132182c02c825d04ce0c5c07087930f2e44743be8a7b07c204e47558fab07ca5a047d78fb7229a18042d086dd018e059c95e93ac82731e4c88e81db0f2e1df409c86211396109497089c6843f0164b5f80990c1609747d38ef71c2617cc01796330f1e445c689885721364ed47b0421980b234dc1568d8e837f025406b4173880e45320afc01d082d035e0178b4e814302841454099846e035c04c83350479026606b85fd06760c1c04c88c52eea23cc2aa86a902be13ac27d8059043d035e06b81bf02e655444e88b350b5e002c2df41738c0e086406b8307060a0bec17f805904c6003c14395012376205410b935f02e60b8c8ca417381ae0c1c30383052a02003c17f824f02e60b8ca8f4173860e0bec1428ba302be1554057963102e50a1e00780d705f60c1418386070432098c02c82872376085c677935f049e2dc45d4822f17490a1e1318059170a33bc143828517a10a1e02c8cef0ac214a494484d306020e14228861b15f10a160de8ede84c701646294219866a035e407833b07320e44465826301ae4f1c1098b39043215ac2bd80a12e862a44606426386760e4455a80591861035e06b8219a78e084c2bd801b2d75035e1cc88cb133a01644618b830616003c06b8218849f003c06a8115040f26fc4ea876313a5070600e805922ca144444941bf866a02660df801f017602620dfc01f00b2003c5b1877a82e7186c180414f80b206fc8ca4123801e058402c812305c60b1c0a78d8f01c203bc0e08cea829f048c5f7851507c2003c00f824302c2016464582e3058e2dac0a788c7206a3b446c786e72d163d044768ceb080e407ca698a7b223e000a091c1730a2a058400e805903d246ecae08123040e087e05d870a840f13fc52c85ad18d107a600780590ef5048e1218059001e05cc3fd80390246315c0be8515003e46ec0df8c5d24c21c2c463954724864e142d693d4837f058405d417382fa05ec28a8161003a016425c8173087a0ef44928de5083a134c1eb8c69081603f40df41c1801e058452a96530382101c0f480390ff6021c46a80530dce54f20f4c5e922ae02ec0e6c059232a585488641c1801e023a0dfc00f02c229540c081af8072003c0b08087011e1fec029953d0dba05ce00f8371003e016421e800f00420a1c0b9823f05c607020b9c01f27ed008600f8511001e12e4a1c837115c60f0c11f8edf013e0b8c01081cf2f5d008676f801f0aa6144400789410ac250a41ba8c47178600840f3910317c2099ca38415390b2054a0acc17f076206120a5c639042d04fe6888a1f0462089c6b34135867a27dc38d85e0823f07a488540c7872209b400f80c700b2004408f8705001e0e4426f87070a2a04bc8b78287058e4c9405581af2f4504be2b685750bd9047e02c910d282e2daa087c059097214443c590ef11a9031e1c880bb801e0b8a05ac9b505ed027e0bc8ede80f716e487f4011909608fa007c011001e593c02c82f92e66007c19a826b2c9e0cd400f8cb7001a542c09782f905fe457435e810d003a047cb04927700b22a34142825c801f0044a7b807b003e) (ReplayFast.packedGroup 6 0x5f8a061c06f02c2001436e84df078650e41a98c02815b01fc03780ad2e76030a091c05922da510c086c56903a103a60378161000a081c2c2809f1dbe019c1e98c99053a3332061c06f018601fa056c0ad0187058400783f6815b05ec12185552bca099c00f800f02c2007402c80e91af64d7c09484f1140a1c2c358856e80ff01bc0b0807f015a030c13940e9803e090c0b084d31842057a061c17d0d2e05ec0b0800512821b742af824300b20bd4ad292e510d6256c1d485c7123e1b442789656815b007c00281610202003c12190e72ae209cc00280ab2f460dbc1da82c721ea073c0ec80919aaa3cd421b8f3a8103026441c812b049638da03fc05900de05840028941299e4b94bd1801f001e02acb2783b5058e510c0e78e3680df01fc0378099160e003c163407f87220014062806f0722020419a809900fe49fc5838a3b059e0b744db835b1359020604c8b6480ff0cd41c8806f00fe09a4007809928224d540de8081240a53fc74e4081837a0b749028ec280ff001404c92d5001e25ac16e8b0680f7069cb42406f80de09b403780590d3201ec5a292e480f701bc03d89c5001e05e403dcedf000901be1c8891b00f61aa4356869900b203b400e834b0c4618a40028099066a01bc0de807f18aa350c0d68d4c80ff01fc00e8059001e166a03fc1bd0132007402c86eb00fe255c00785cb1252259c2e182dd03fe3302037c059001e070493084f121825042002c099003a0164002808102c20244037831701da246c1cc8391048a1aa4356834b0ae609f408686ea80df02040b08b470102058403780992cd60714ae681d6812302041cc809100b236ec056808102c22ee410c40ad8122020402c8dbb1aa20e641558d8e8123024404081610132016418b8d711aa22e441c881bd04f6369c1288a3281232324040c09900b2030c09c8173010236ec2488091000a04e402c80811906030c6dd81231b5200ac03791431afa05cc6db80e901ea5e5c695823f1aa20a440568d8f27121bdc3de87bf1b62205c42683eb0f421c7c214967f1b71024611f8081027201640618dbb024636a403791431afa05cc6db8b93172a00146418d510522363c37c86f71b620fac47695431ab902060b981390186026402c816701220974040818102463ee478980970b2e03bc06b81ef017640ea0c0c081004e016409c809902e6024412e81670222030c0c38fb9213a025c0c080ef07d221720c3c0810272024402c809902e609740379143030e3e9c77b8fe3012e0a44077901f2b6e1bdc84b41878102016404c8173012209740b38437030e29ec40c879701de000a0c3c059027202640b9809104ba01bc8a18081004e059c08883eb07d206047558f7d1f5e0a4437b8f8e830310dc04b85f3222a2e243c9878f223a445c0ed821d2d19020602c8139013205cc048825d02ce030c037800519962dbc5b68d211956025c8a181230b2e336440d82910f7233ac37b86f91a32550c0f3808082cf001402c81731a3a02647da809702cd05ce0378dc882cf04e4061806f0132016485a914301de3fcca7b825d1e1a0a44adb90350dee42b20a7d6fb0f1e207a0a1c4370f7104e605d806f067608fc02c919500de593c88640c380de0cec11f80bb0d8a01bc02c8e6119162daa048c23f067601be0a7801f0272016404c825d0bae01bc00f8059013204e412e80912326053c64f406f8272016404c801f018634a412e817d02de17e42fd913d132201bc1108b928123007c0618059013204e4694825d02fa05bc19a80050c4a1b1c3869775085219cc35481430d7602445ab814f866a02ea0a1c01d00b2007c5c88dbd0d5a05bc19a80992c12144452c811909a652c4b038423196e34ca061c1390186007c04c80591c8a38d41108d368273030c00f816f000a026402c955116c604e47228c911cde39dc2c78d3717560ca411480971cf6456c2d58e750d5a050c60941399772007a061c14f01860444007801f066a026402c8b4701760b1c8ca8ed11f1e23fc11189da8187044400f809900b204e406188e902ce075c2ac416782de06042aa8944818704e40a7801f066a288c17680c28273053c088801f066a026402c825d2aa204e45dd830105da059a09cc01f00b2026412e8b63022204e417c80592f96432a0b3d0b50c3610920a7c55302225b6a09cc09900b21b8a086c005013201640778d34815b320c5d981e5191e3572002d6bf000a02b402c8d8f172a043404c8d5105560aa41488dbb1a6e35f408490ed0272097400f41398c4a169c0b3870c821b02b40028099003a01640b08b951b1e5afc6a8831705560aa414880ed1b7634dc5bb8109021a43b447f8a83048902b61cc80ba808f05341714005808e02b40b0800502e5011e05696bf0272011c0028561035e06640a7412382461ce20b9c00f169904e60568161008e07a2061c09900b21362056c0592d7e026412e80ad018603b431186290732001409c81c1001e1fea0b3c1c12c2904e60e081cc8187001413540ad80b25afc04c825d000a01ee48b826a808f0014b5f809900b2011c12e86a904ea09141354047800a0584023869f04e5011e002804700a201ec01e8407011501ee04c82432d7e01ec3588673008e323c0028059015a3ed47558fb71e3a3e9c2f8965f03c63e3cb5e86f715a502b602c82431c66113405680c301e6))))) (q (q (q (ReplayFast.packedGroup 6 0xd46cc80551c0e00ac0e3916f1f3241841298a35233a41b40b5826d05b503c600280471cca00fc01583a922a10226002807119ea00d46cc80551c0e022411a814f1f310226002804712223992038c071006a28ca038c00501c201547038d99012a00d407e905900e23d2c02690690056092c12a8f99208608d455a86e106d209b2026c04d04b21f1a038c00501fa41646cc80551c0e03840e3916f276a3e6483090692186022422b9551062a413a023c005108d00d6002817f000a00d467a9653000a01c40b080f11f3200d467a80fd20b201547039061011241a49da804715d901c6002803519ea03f482c8d9900aa01c470340f1800a00d467a80fd20b2366402a8e07046a01c6563955120c2537c8274035800a00d48308061800a111a01ac0051b32009c03280551c0e02542e881ed14fe3d2c0e38f9900c200d44d38fcf10ea413c1d1858f07d601c41d98811222e1dc413f820480e3001443a904f0746015470381c71f3230e461b9543134e3f3c0d88d99004e012404a80e1098201c4732815103c25522038c103227100d60029551168e2ee4827906b1cca130c01a81030f763f3a030c00504a6092c83494431e95016e37e8a8880ab0014544800500aa3b6c6cc80fb20b203dc67a802b00b605ac830826d07da07cc58c80f10f79016e00280551db6001437e86f120020aac835405580aa08d440a856b038901560028d991f32025c12380fb20b203dc67a802b00aa0f841f383ed209e418402185b122de489c31b81391e9641a422986fd158101560028d991f32025c12380f719ea009c07d905901c20154030904f081e10cc8b785a51e96016c025879100e101860028875048d016e002813d2a92399202ac005048e038402a904f1c9244ba02ac0051b323e6404b824720b210cca03817f0b325704835402b800a00ac02a826703ba15a402d8bdd125d016e002802b00aa496c834812302be278c830904f20b219cc0708e0708ae0c546cc4055800a059c002805519ea048c827905907ce00ac02d8e0700c219cc070826904ce04e43af86af0d424184207906910d2115c18a8a57154a2bcc0f981f504b608ca091c00502be048c0b9415f800a059a091c0050056048c70382672aa22f741234123800a015467a905907da3664013802b0ce6038402482672aa23b6c12381f30b2230ec03990690f1a16dcbaa4055800a00ac0da81230ce6038402a826701ee4ed44f180fd03ba3664703906920c241642b484571732091c3d98315209e21bc1e6402b800a048c7a5802b19ea057c82793dd20c2099c07b80fd2aa2381c82c8edb048e079c30381390d4241a423a845704b228c20afc0051e9600ac67a815f20c203dc07e8d991c0e537c82c402b800a00ac0f6817382864182015c005005605cc0af906107da41640b3c6b3151100ae002802b0052059a0b9c005009619cc07080730f1a21340af90611242159c0b3d04f10ea3b6a0afc00502871abc5444139800a2a22095c00507c20fac1e4904e824700140918267048e181c35b4129800a5c72091ca2f04cd043e34c86ab0ea90436002959a81f300141bf8a1081d30cc41958b0e818f001402f88d30175030e00288da81770cc458740ad800a2684116823116e5027e0028fc6813b00140c140999cbe2c3a040c2e104d501ee298853f02de257202cc0590e0901be00288d280b300142f28059038a091c4c08fc680b300141d08059000a179400e8c190bd6204c3588909048e18d413586af0d3e30b430388db07063b7c31d80f708ea298429a80ae80b317940e2401f803e3ed41188d70804300149c8401f844a089c6db401182fe00160028399003d001600280590176004200fc005047e2d8c02c8afb2d1e001600f83990009007e05d8004801f341c21b8d0e800b001403781610042003c13380c70201003e037816104e601bc010801f001e007402c8aa2801f0584002805912823b7c2c28499001e1c1419b82070bd6019c047807b03a5007e010806f048605840028059003e026476f8585001e1c1404f82070bca17ac033808f13ea47e40404099803e0084037801d013217944eb839f14e5007e010806f048605840028059003e25043829241092a494436e810f0a2a598c6f58379025e23649e7817d0139026602c80210e09011607c804480ff3b0c79981e7201901166518045167a3262022c1f3265900860378161000a0164007807f04ce02b402290e70132217c8e885eb0ff61b740104099815a0114873806f00fe099c007824302c2007402c808f010227949748059003a01fc03781610486003c13380ad008a439c047808113ca4adc00280c50e76007c0bd817d022219cc362809909d213c42838511099e2494061836f058e04a422a86610b9e2f7c2c480e9021a339466f8c791932050c660410d858e0c7c493893d0a962fe415c40e9aa46329c2db85f10c9e21cc438911110c2447442785d5155203a458c932c81d3337c63c83ad03b5030e02c81dd24b60432040c005040e1614057809f1dbe019c035cce519be10dc63c4045815a01fc037801f2c9e01bc1338673003e003c00e80590186474404780e913ca01bc007808f00b2030c38585111bd6011400280e9018a090c0b0809906de0b1c09188391c6e04ac040883714664974035412ba4d201bc121951f003a2a1425693f11102) (q (ReplayFast.packedGroup 6 0x144094315800a2422189c0050c750c3e0028b0c861700148ea4307800a2152182c00510b50c0e00286508603001432242ff800a1e2210ac0050429013e002804e85fb00144b042fb800a536a17cc00516450bd6002877685df001431a40bf800a02fa051c00501450bb6002890c85b7001436a42a7800a0a9a164c005150d0b0600290de857b0014b7342bb800a1ea215cc00522550ade00289aa855b00147cd42ab800a199a02fc00500bd0aa60028950853f001434e429d800a0b0214ac005238d0a4e002934685230014733428d800a4eba145c00517d50a1e00293a2850b00144be427f800a5e3a13ec005171909ee00296fe84eb0014b834273800a3942138c0052185098e002966884bb0014af14255800a570a129c0051799094600284d6849f0014aa5424d800a51f2125c00511ad091e0028b74848b00149e84243800a4b4a11fc00510dd08f60029200846f00146054233800a472a114c00512590896002845e844700147a74221800a410210fc0051b2108760028f42843300146c94203800a3fea0ffc005207907d6002905483df001482d41eb800a33da0f4c00520dd0796002900283c700147e841e1800a3b820ebc0051da907460028ed2839b001412341cb800a3b020e3c0051f990716002903e8383001462141b1800a39a20d7c0051f7506b60028fca830b00140c241ab800a33b20cfc00520ad06660028f46830f00146ca4183800a3b5a0c0c00519e105fe0028f3082fb0014659417b800a3ff20bcc005063505ce002831282cf00147ca415f800a3e720a8c005190d053e0028df28287001466d413d800a3fe209cc005074104ae0028d9e8247001482f4103800a419a079c0051ea103c6002900681cf001467d40e5800a41c2003c00502d605841ce8006803f001400f94aa81bb001418c40c1800a4d0a059c005000d022600287ec80eb1a845b34071800a0cf418989f680b707b403a40558e2e196a024c00502fe06142959776807700143b48006806700147428f4d1e8e355c2f8976c805b0014a95402b86da067a000c005151205ac0028a89000a0004834802b0d4209ca001c02f251900060388005011241646cc80f3000a00cc0158c371872000c67a803b00023d2c05994ed0a2e550a000c005006600040158235005a3e62001c00500923d2c0028033046a000c7cc4049a88200146cc808920b20004019863d0056381c22b80e700aa33d4024967301e101560d9803b00b500b61268936800700140008453012e3662000c005006600ac0168e07018201541358d99046a02547cc8d130fa61e54000905901ca02a4001803108524fe482740019a261f4c3ca809508ae039c05480012ce50306002803301820374078c2351f3103760028033005a381c0608cf505b63662060c02b011609aa016c03300c200b2045c00501b900d60e58234805b00140168cf520c207b4091402da88200146cc8033006a00ac02a826b046a3e6404b9059007601440458f4b11fa1f4c3ca802d15da4184203904f006210cc607402d800a5af4732802d01e602a201ac0051b320014019802b00aa09ac11a8f99012e510400280330056015413582351f32014401d808b0802413c204906107c23d2c57688fd293a5af43e8906b224a3992019c089000a00d476d863d005641640608cf500a203c409580552d7a040c1358e6520c2430c01985910b6e4a343df884d0bb20f841f2808b007a413a095c0051db6040c83081e7024751047a54103800a0154015814304e503c600280c119ea00d4800800500a23b6cc0882a91cca00e408483a5048d03060028edb00e2030400290590c7a41848618591274103060028071006a3b6c6478f4b03ca001401581431bb901c60158070806b001476d8247006a0226002802b00aa43cc544407184d6015600280c0809b0f8439c4035800a06dc7038d990c7a00ac82c80e708ae00d467a804d20c2430c18a904f007a015480081f100b71c9449f4055800a00f40158c3718725d4c392893f03ce3d2c3d7840529d90136002803519ea381c6cc905901ce02545208f4b009a078c02d4035800a381c82c8d9901ce025401a9061000a416403881e500a901c60028e07009a01568b78f4a806b16442db867d03e60fb49c6402b800a022467a80551c0e01c48308d99006a3b6c04a80e12b6e0014015826d018305ac5444089800a03f482c8073006a091c02a8e071b32025401580e101123d2c0269069018203c48cb40c1800a038402a8e071b32025403980fd20b202247a5804d20d200ac060866d01e32a24002807300aa381c3a7904304aa28ca060c0050b8e437c2394089800a03f482c807300e20154703802b276a2ffc83490c30b9a115c23b8a6680e700140389061006a3b6c0f981e719ea2e7c7a5405b80b64002038c005006a2a2437886fd11ad00d600280350b4a45bc0448f4a806b001408180f11b3201c467a802700aa381c02480471cca00fc01a80e120c2030431b8123209e04e403983e10256528c22095a4827302543c34123804e02541f587872c990306002810302460154703807119ea012401a8d99012a00ac07085b12ed6413c1f5964d0f0a1e640608a89031a1d3c821412388aa03c4081c00520d201c467a8d9900aa381c07081031e96022412c85b10b4a413c3e0906082070014834807119ea) (ReplayFast.packedGroup 6 0x47ac03f81d90112017c0bf80f1151e03dc03a814f04b20792044c007058d01fe0038ac9065a2b6a010c00721ea28fc03f963101fe0084044803503b20aec473876f06da356a04dc0071591022e003826c8113099c35886ad0669008603f801100420f6c1b9407f947e0044164812901a2510403f808910ea2fbc13380fb023e103c4ca4089800e0114133803511ce1dbc04486f1013d022664587cf12b622b203fcbb906260a0cb0482c48097012c039c01d0115012e008811b027628fc039814d00fe2ee40e4887522a65524a8585690ada1f3c8b6804b15b208d4182404b800e27dc1b7882100960a6c0d5821d03da0882025ccd11fae3f6c6ba8f231fba10dc025407f802201cc28c801d00fe022437e86ef0136322c3e79603014605bc060857b0ada007408d8117147e00d4318812f01562b640e68529041a45d4bbb40ab837a22fc78640a3800e1bf412b83c30d52030c133409b800e08f41e188350069022603f801100e605240a68519022e28fc04486ed01462d4c1a880ab069e026ca4584f309ce0a6c74981ed1e0902ae003801100e6053451f851900fe045c04486ed01460d4408d8c8b0f9e05bc2b6857b0d82030405586310ede02c40e6830905560daca5740b1837a22fc10040ab800e03a413340a38292077c4d3809b846e028a044c0070c3a5d1c36e83c3047901fe00880730292053428c8a3f0de61ba437b915d00fe02240ef809b0526028e13f85048137001c93283c28113001c1a8948b0f860804394803515960cac133407f800e004408e91bb22ba01cc37b86e90de605240a68519147e58242d38575097a1aec03f80350c62306c14981b92d0e27dc1b7880880ff001c51f810f04ce0f0c19b836f16f25aa44b940738a32004400e811d0236045c95980890136028c03996092a2e0a0c13340738022047408b811b003a026c05191bb0a324acc2a881850a5e22340448a3f039a01cc37886e701624744042803510d901ce00381cd147e02ac039820d10ca27dc1b7807f175a0b644824073800e28fc18a88bf118201ca055c00704ce4bac05540b1800e46ec00e85a10da204bc13389e501570cdc9e340a38a32027c05187cf244a15b42bd86bf1696248c35796368137001c008811b177207248a489e9230a099c3b7408b8a3205c202dc5711435012e025805a806b001c01a805f0656022c3bc403580de001c587803500be06e41bd408b821a00d60378007161e001c04d82e3000e25043af80350dba1c2c04d89bf00be1ca4b3783b505a245bc3268f3a806b001cab880350a22145402f8389161e02d411d94a9049e1ca48499233212100d6003805f0736001c4a0851509561b743af96250cca598c0458101006a17b43824035800e598c4a0851509561d7c36e96250cca022c080816f0cc6144405886f52c2a089401a80aa8203001c3af89410dba589428a81010dea16bc055c0070ebe250436e96250156510c07e8044820315b43829227058902de29785450309026e003805f074e001c58780070ebe5e8c17b9571033a2aec2f389410dba589431e83b502020db419e805f0e52282c05b809b2c7602aa04dc0070a32250436e875f0fb221ec34685d101361c2a0cec0070ebe250436e96250e361464b3795710162017c016816f2806026c92884e505024acc6f891bb0b4257e41e688bb02f219ac8f1820d24be0cc418a8b1315ee0a8c779418f800e2c3a09cc5530519026e00383b501561d7c09c97a3039e1b74b12863d0136040438d86c5067a0b2c0b793df161205ac0c781792ece23fc0e6418f800e0ed405597a3039e040419e81fd04bd05ae003805f0fb61f742ee87f3248a0b0c14c84c90e562c3a09cc00701361be408080b1031e0dba04dc00705c6001c04d870102721d7c058819d02d6001c08080b10ebe0dbc0b887b482d7001c04d870102721d7c05885e90bc6253436e855f02de0304b37826d003201245f783d502c32e1c0e64139800e017c1c4809b02722c3c1bd8727066206e48b7864d297a093ca548f5e8273001c04d87010dba1d7cb9840eda3620d7a04dc75f0dba1c0c045c51900b30b8c003c08b00b205ac13480072b6a03b4147813906d24b5404d896b02c20c5416b88aa851f001c8d7839504d205ac02f800702c24b543b581bd06622b6c13480072b6a03b40b08c271bb63ba2134c26900b105ae00395b501da05ac0b080111772030a03bc479092d01660b5807700b2017c003816105c21dac1f840778116058403b80c284b7096c1944077800e04340764059963e1db4003808b02c2016414780ed0bae188c354801d14b2139438585112c2a09449af821700ed0a3e3b6816100b2022c1c18df101860c5402f82a3051e34f41188eb8870702cc003957307e205821c0c001020619d40f4436986d2001a1adcdb71c36038c68e435986b20d6a02cc7050d52016203bc30505190016002807686ff00142bc4379800a1c820a9c00502a50d06002834082b300140ac4373800a18ca1b1c00514590626002818886b700149034359800a46721abc00511c10d56002835686a700144e442c5800a0b121a8c00517cd0d3e002899a869700144b7413f800a04fa1a1c00510c50cee0028464866f00144de4335800a2ef2194c00513450c7e00289f8863b00147e9431b800a1d3218cc00512a503ae00280ea862f))) (q (ReplayFast.packedGroup 6 0x19d400042238222153436584e082af258c191805f268a0b340ab89290a4a25fca82964f05721bcc0d7402b80220cd4142810902220db446f895f234224a416a82771306580ca5c832d005610fc4bf402b850a042417a836d0ac2154c0908511049a0efc0154157826214647c8831d02ad05fe079817f0de6088a19ac95f02d2260c4c283350ce225fa19ac5530309034e96692e10163034c058431587aa02aa09ac61502690c4e23d8489020106565d79020827f001409f89f307ca0fb40ca8d08800f001c1e140e9800e03a2038c00700e10c1e0038d4085f3001c19b42f1800e0c1a171c0070d850b8600388fa85af001c4ff42d1800e3e4a164c0070ca90b1e0038ede8587001c53042bf800e281a15ac00728e90aae00394388547001c326429b800e2822057c007015d0a4e0038b12851f001c54f40d5800e0352103c007040d0a0600389f684fb001ca254279800e2222136c007149d09ae00388f484d3001c4784263800e2b2a130c00715fd097e0038af884bb001c4b64257800e2c0212ac007161109460038afc849f001c5264245800e294211dc007137d08de0038ade8467001c3b7422d800e0dd2112c00706e108560038aa08403001c54c41e7800e2a720f2c0071415074e00389ea8393001c50741bd800e0dda0b5c00706dd054e0038b10821f097485540f98aaa03e42a180c081f300ec316844e807700ec060853907f611ecaa8807b02d500ee01d80c10c461aac10a80070a7214fc2a2853117f603ac0b4816f01f20dd40a9403b8182043c01d816f0aed043e0608545037a16a43118647021d06f600380c10a8a14e429f853107f6129c59f86a30eb20c340e685b1150106c6003833a833b0a541a8819d045a24e20cec351052a08041188dd118e905de28096a882eb154c89082fb084505c602f82fc82d70de412240a5804605dc10680a4829f02140554135865e0002097c47d2e6a19d4947411f8a520612086c40f0155041e20d8101a60602aa078c05f03e900ae1b6825502ea35e401540c78e360db41428bc9295e08ca062c0070ce61dbc05940bb8c260002058c88d002102ae00380c515ca2bd40638b270176284c56780ab138655d40588b2081572c9400380ab065a2bd2055c00711f22bd40628ae5018e02ec50980f112ea0b245908acf05aa2c9c36b8aa70eca0bdc055883b258a2c92055c00701e225d40638b27159e1b5c57a8aa7018a2b9405d8a130156473c3a28b61163903c600380f0818f001c36e8af50032041c4ba8101000e1b7400c810712ea2bd40628ae506da49fc0634107954e0314572871b020e284c1b691ed1792256c1194107800e2bd417b8035164a0cb40628ae511f20d340868b170c26068c4e182db16421b2cbea94e4818b001c0628b2715ea2c94567801905ee09e419f82cd0646017c389969f17d22014403851f0ff21f9c448922b0e6a0bc499393870d8a182c0fe8b21162e57f4088980d039903c60d38af4818b2c940038af511f203144ba80f114260b245908671159d03c60038af52af22b3a062c00715ea04040038af5018a03c438a95751642041c44793271649041e0038af5239e47345674101834a284a078c00715ea031e0d389c2818b0c8402f40bbab7e2c9c567816f164a19c49ef8b20816319c459240ab800e2d6a051c2730de6094204cc1b1056a0d5a02ec05d00a9020e003877a8103001c06340738bf65404b04405d85620abc73e40559e2607841598e348097017c0754019800e1da400c801d13ca157c04c8333016200ec025826700aa0174039867f01b6374c6f08e1903ce028a039c05d00321da436e801d13ca1c0c04c804b00aa00b48dd870b25c2243cb2d964f04c602043b486dd0abe00749b6877f0a5e587417d888c80bb001c00c87690dba00744f287030132012c02a80ab005a46ec133803b01620314037896d010601cc09892e1121e596c040936d0a5e5de494d82fb00ba2232040c699039901ce003806f161e19fc06d836f0e521c6cb12810f0d463852025c0070076007400c80990162157c3b486dd13ca1c2c19982cb0e061b140408b4706561de4198890300e60b6c0258aa12c4a2c145858a0f037a04d40e7863d017a09840b58e9480ab001c3b480190dba00744f280990e0621d4ae085af046a5274a4082bf2c2a2e042ba8055016b05bc11240b1800e1b74bf781070cc214f438d897106de45f40c892e0815700643b486dd003a2794381862d04fa073415492e48147001c527832d14d9020e00380828133001c3b480190dba00744f291c28033001c3b485190032028c1338099065a023a051c019065614643b4808f800e0b1c171835480ff001c135404f865a4c0200cc5150a3214443b486dd00fe243c38d96252fde18f40478007169a013c00c8af90222028c58497351601028e0038af4811f001c05d803a80ff001c03f8779007501fe133808f00fe155417c407f800e0074133808f020e1454343807e811f00744d785150a3213b405586a312e24db4047871704fa028c5cd40ab800e00744d787690dba1872051c0070a32144437c86d12c1e15a401d9119008a02641938a4280ff099c03f80070ed21b7400e89e50c3901fe00385150a321be43ad808f03a50086003804b05c6001c564802113f6012caaf4021803a00840088039019a0b0487a804b27ae) (q (ReplayFast.packedGroup 6 0x8cc0258007002209b407b80a5039a06dc46e805911ce323c2b940a581ee001c008812900b654c446e911900b2239a00fc01102d243d40d981850aa62374a97803f019a02dc00f83010449007e0948011000e08cc04c80c9046a20f40a5801e813305a40c28553002202bc0b480b705a2094c0cd833d21e25b849b582330096004408881850aa6001c16090f50252038405180a50072010405681d900b20f84473824f01320912025c169030a154c1608129009653cc0688b6117921404098847905a25dac63193eb0186073418486d100b20b82061c04b02d203440c28553002202be01f88528097006c057804f009502be0b48007003608cc3368011016e094c46e804b00b2022481c832d157d02b602c80ab2732278c47380891bfa33ac76897bf203d028e41e80c2813302ac411883b239e054c3a0809a80df0424037934b0e1102060c781a514490156003805500ba0262037c511189d017e28c894b2a8a22ea01ac5170155001e0e38007015a01bc16380d50aba017c0c7872905560d840e780a300fe00d43af80af040e14641998327010208dc0de80dd1ead020604080d2815f02bc09d805881ab028c01582ab00be063c12b87230fc902be15582c7039e028c03f802b0102017c01a875f00de0b3c0c781530e521c8c19387e5046e095c24c820f015e035410384851e761aa431584e481ab017c037818f0e4e054c01a82cf0556073c051802b01021d7c03388cd0fe21fd42ee87cb26b607dc0fd80d503761744288843d058a267c367841c815b01bc0a940a381ea00d2042c01b0055020648a87470ec6246203dc5c10b7a11da01ec16f02f1006e133801b0d561abc359803d00f60bfca7a813e80f701ec0e1826680f7006c35086b304ce181c35586af007a01ec07b8475052a0bbcad580e90102000407381e307ca0bcc055408184ce006c35586af0d6600f403d80f706320bbcad586a101d20204042827703c60cbc194845704ad020600d86ab007a56ac133832b06620b0c128407b852a0bbc013840f01560fb41f280ea807b006c35582672aa200ec0e682470c0e00f440a856b0c0a01ec008950126b900f6133801b0d56554412381cd00761acc35080e9063205dc0518317031a00f404080ad04b5063600d86b301fd05de00d86b304ce1aacaa881cd048e00ec0748027000200f4056c60700f602dca8081e305e60f1a051c01b0d56099caa881cd048e00ec35980e9015a0c34051856b0b5a085c9e3800b061209cc04f84d1078e03fc376940907f1028eaa88247039a02b418693c9001601041098309014502061be818d03a5006e133801b01020d8c0e640eb98fa08c468440818036099c0e180810185006e07a80eb0bfa099c3568c0702ee18bc2d3828300364f6c144823c82ef155401d92a881d75fec13380f501d503b628580ec827f103c09f80aa81d3099c0088bb901d205dc18585530022099c0e681b7102a23742bd91bb00b20b12074c0110252016c46e80e882ef05dc87a90f103b2140c97080b70022099c0c986b30d6222a435187551772030c0ce82c683274b849b5801102d24df411441778d5a03fc35686a901ee0c2c87a8129002243c4970855327ae13c4280860e81d3099c07480f726d605c60b48011007208a2074c0e9004d03d6040826680b715c42bf805b04ce18c2079cc69015503c6160844a814f1444663891280670d641c0402985ca4f3a013c08b005200cc01386b3014d039e10c822f03ad009e0148033004e001435780a780be030a019c0270d5a1aa400240299446022c0138b63000a1a8c35980010bb600a402f80f5006603c41a9812b01e607a4053871e805300a401380e7000a1acc04540e78d5e022a014c05f01cd009e03f805f02ee554401d8029039a030c35781710326067401341938f6630cc1e6417782ee0606020801082ef05c40148177225a0f1c18781cc82ef00a400082c10c96309a0b8c553005200440c295510a7201eca4f404b846602ca014c08b0d5a1aac01d86a9174e00a40b892e3009500a635686a90d5600a402f83530382048c07383ed0156377c2878177082505f620880aa82a3128c05540278d66009c0a84029805202ac02f835301ce0fb409140f580be0d4c07381ed01e500a61f080050ce603d407082672aa2017c1a981e101ce00a40794171aba2002c6034151853e00aa07ac02b00be039c07a812280670f840b8803b225d00a62c8802922b1009e13380052aa2038433986a10d5607341a58295048e01ec0138815002206142b580412791009e00080330b16054418c83ed0686009c8ac415182fa07ac0c0819302a103760b7801904720bc40de94cf01b9093612689c6850b09b462489e0823f14e408f42779bfe063a0f7c35d046506fe6dc8e1d037e3c420f1c1ef03c5097613681a7132d0936822825e844724d413641ef83de068c1a38a2483df274c30d89c683c7097c30d818e800b103c00280aa836312a405541af83de0e1c81241ad803a1542015c1ad035e0974015898312be261433881b112fd06b60d781ad0056260c498895f0d9a26120e3c019006906be00c81f8835b09744c187670f62055e00c82f6805709744c1895f066a00ac0ab811102d215844b18323067e088c4bf957505a64d1464582b7035e06b43a5874f0de61bf4a80936d03c623540e3953305ee) (ReplayFast.packedGroup 6 0x3d4035804500c653bc08e805880c7024c09f8875029601ac5a980450022010400d81b101ce034c0e682330dba018c29585531ac501ae43a8093029603d400890e7003606c407380d300460734119827d0dba1c24031852b2eee0a12031c2fb051a05ac0a34023812604fc07d80110082006c07a80e70b5208e4a7793c9023a046417d828d003a008c031810b00e228fc044805902d601ac14e40a1845a481409c409390ea00440208181039a028417d828d043615ac04940a18882154c0bc409390ea024c00880410302073402680b7010a006c003803701820aa4050823d02d607ba0c0c5a9042d04e67778da71c22421455e8d048127024c0e586ad0272060443a81b50399060609c81cb0d5a024c43a81cd0312154c0c94139812604e40c081788127072c22184410d621acc049818502db05bc0b4816a812721d424c84290ce6001c0c281cd02de05a40b680930502086c0e8831d211240547778da7210a17bc9ff41938ad60bec10d4189806e06240c941bb9b6238640718d18836b05e40c9800b13cd014602880d88357081c11f41a98aa208aa0cdca59198d05ce38291850465050e1828018826f0db400c406b80d63e0206dc08505ed024e06d809280d707f40b9801905d60ba47de404380d604dc63c824119ca08d466085f3008633a40a1872d012e06aa09bc04319d204dc0a1406b828601ac0d48c9880d706d40a193db00d63392021c14303f23394021806b846231e2021c043198208d40dd404383f207f40e681f90086337c035819a8087010ca85419b83f233940a1822718f2025c018914f222a076c3c784c1222e5d9c0cd820a83f306ec12093db036906ee0dd8c9902860abc8ae8c8c816b02d400c41ab971221d466f419b85d6333209bc2b1193104160d583eb03fd00fe0b4819b040600640fc90c1026e041493f83a5060600fc8ae940100b20bb2101c1f9036e001c10f90c1026e041428082e52c620e9426394152cb608fc085803f040646ec11e86b303dd07860f081f506fe4c620fcc00703f2087c860801b003a4f9c502803f05fe072a0fcd0c102d2090c085801903f20a1a10fd0c1026e041493f8169003658c406c800b045107e610f81f882931b940a440dd81ba05840f14203a176080a10ec21d0219087e49582e905ce3df20cec2f70bbe121c59441498dda027a053c01d09721b74053413382920672027c133009d024e140816b01250876247805a8433171c0be4217888600da109c48b04bd083e2de842a840f034461e80aa83f702840fd4203a82a11c2046cc3d011907ee084814d045107e60b9801882e30c54075817083ef069c00d41f390ea51fcae093b083db106c0eb41eb8a9a4b420e7c2f701ba073a0f4c3eb02f9013e06885048033013c0f48019039507a611b800715e22bbc56183450b01073e0b08177862a05da027cac3010a08dc00d8a010692291c00382f7016e2a540b58b03039e2bc4ab4804f0439078e06683150155076696689b883af0c5423940e181c231ea043c0e1010d074e07084ae81b3038406c41d181c212ea0e5c0e103f103fe070826e81b7038406d407f81c201fa015c0ff005503d607a802a81d703ac01541b1836200aa03ec07d0055053e0a7802a838f129c01541c3893600aa07dc0fb005503f607e802a819f033c01540cb819600aa07bc0f70055006e00d802a838314e419241bb91d6050a0dac949004d06ce3b18c7e833b0b8c176412b936204aa0cac7610d11028618880a083270f841e2418d87c20f2a0bcc3e1078d02ae20980aa82ef102c0554171881a02aa0b0c49d0155052e1ff80aa827f1004055412d876e02aa094c3bb015503d625280aa81d7127c05540e9880602aa073c3f5015503762f580aa81ab17a405540d387fa02aa03ec07d015503461ec80aa819b145405540c98dae04b2009c1b50025031e16d802a81871f3c01e405b80b63452057c7c31c1207cc39b40ad8902544a052d79302c1024e6d395fb1c21024677c82b1214101de51089cf0346095202dd0a307d64252025d0ad1a3a0fac84c402181fa01fa00fc16b0502086c0e88221043e024c2c880d6803703a40b481850aa60044094801f01a2006c0d992e311ba03ec07b805917de103c0558995221602240ca401b8036007c0b481850aa6004401081b711ba031c02c965b0af646ec15e4021803604a40b481850aa600440e6827b00b6545c46e93cf00b2582404f401f8116004400f81b3007e08d41b9401f804205a487896e1003e073402c82e2804305a405b801b21e2140c02587550a0213c4b708011058243d409486f121ce008407f840b27ad008607e8076803f007c11c8169003643c4281804b004243d40ec819b06da13c4b70936b030a154c008812910a605c402c937d00821c2423d84ab0ba20f84048409984ae190c0f3409185ee0264048825703ce0a8c136864305bd024616a80ad014a29b45978397012102b65238ae7152a073c04840a586462ec415d82032632072a04cc9d30476271c5d889ba8097007c00d816903360db4b7081850aa60044094874f0752012c9f581cd26be19ba00fc01b02d2066c8788501058211e43a7801f0097006c00881b3007e0dcc6208234803f05a400d819b058243c428084790e9e06142a981290cc600441b684f12dc259bc0e6935f0435006e00d8099003e)))) (q (q (ReplayFast.packedGroup 6 0x5602b801504aa005c03180570086019412f80510d8a4d6c4228781110a026a00ac08902d2010c031813b0aa6005404e404380ae063c013806700a201a428884b900ae018c00381f304da0b7402186f30dee2dbcaa180ae80cf015c031806701b501a602b806301b6019c02880690de6015c031804305ba09b2034c01700ae063c0318255258a20ec415815702a6097c00380db03ce02b412b80dd042601a41d68d150012342a028c05700a209b2044c05700c604b406d405180ae063c031805104aa4b144228781022a142c06d87e10135014602b806301b60144033c06704d9014646a9505099a0464090855300ae1d1c03180db0342079443a817505f65d140ad8a7900a20d3a02bc18d00c501162798b6d18b207a4632401581b607440668561000e00e40438045002a015c93a81f32cae5d14044805902923f2404782971da1024e008807f82624c4c0ec406380c601fc0ab89d480ff001c03189d304760d9c4d9406380c6055c00e807f031e054c3888011002e097c93f833d25c2001c06d811b022e2a1412b84e303cd01fe031957500fe29a403f809314da19c451f409382ae29ba03fc0630a32055caba8131000e0b6403f809316922d0c36581972f9e05fa03fc06300fe2b6caba927f067a0b64003832d071a201c448851315ad02c600b8ad080ff018caba807f0042018c00e957525c2001c06d807f156e099459b92cd016101fe86c86711565018e031807f01b602e436294bd034a0a8205cc06302ae01fc06d81a5002e289450b8a27094227ea03fc017000e036c135825f04d207942ad8157031e054c2a787110536026c3a086d71142228c45288a70bba2244418802d04aa12d40cd850d0d96144c0c98619243210c41d7842d00fe212412b816502c602e4a94845d09ba13240648299096d066e00b800702ae054c0c787411142224401682550bba097c2a783ab03271b2c28984cb054a0a648d4406380c6036a0c6c1a701b5062600b9314804f0cc4013407f819a073a010cb2f002f01fc010814b002d06163a7803a80ff01fc00b412d8342079207cc55f0075008601080f902590346068817c82e719cc26a416f8ce610ba052c673014905b6339817282d719cc21540e18ce603820b0c6732869037606e82f682b319cc0e941518ce607ba061c673033900660618018829719cc0e541338ce604ca01ec03d0031007e172801e814719cc05140f981f20bda0a3c673075104fe17c8018827336f400c412d8eea0bda094c30300310476339883c82170b9416b41078ce60ad2082c6730525040e339828e81ff0a3400c40f58ce65daa078c6730515039eb99801881c719cc8c140df8ce6553206cc6732a61034e33994ea818319cca9940bb8ce6545a050c6730cd9022e38d8018810b19cc335404d82de0062025c309003100ee3398232804b0b940b54023a162040a010c01703960084004862d04e9008600b80ff000e00ec0a886b10d661ab40108027009608c46d88c8307d636a200bc04d002e1554146801b0046001c0e380fb01fa021400e802504660282012c017001209d42aa828d0c4e0f0400d81c301165e540b580248117005c00482750782189c323808501fa155414680b70036008c07a80bb0b920064140816b0116202463740bb82d61d72049cb49065a054a045c1050441008e0268023010b005c004824104e9008e00d8017009a00240e3800701ea03f40dc80c104ea167c11c916f041e10ac140857500461bf437882bc804705b4011406b9e2206fc2ce909a809b005c0e3808a802f005c042808b0aaa0044160806b0895005e0428555009a030416083fb089617dc2d48129019a005c01581ed00fa5a7418f40178a7e0214bd38017035901362aa8093083649cc22585f70b52030402680108127024c04283a9018200441fd85f70099024e2aa80f0811b083400c407187ba033c239406b80125e342d4801b00d6155417d80c10a7e14e4026810700e200ac06f80cd002f005c0cd4071825a1554020814f02b1013629c853f008201340c694bd099a00742a8819b00562964046406b8aaa189c59d4055803a244a029c1c1030901160298131010d009632385868047369c8458d051eba3bbc5af8fa280170c8c05d4009808a008c004825d2aea088a004c009008a088c011400980d60114049814b027e21d403880090b5a002c00380250ce61acc1a990b1215a346488986a3215d00963598f068017024c03880090b5a15ac03580450046001c09f887500160de4359965b004a0c2401f8054804b001c11e400b8ad219cc35186b301a60d6c8b6800b1aba36e4695825903a9002eab693fd1edd0026049816102a219cc03580450046001c0a5813f10ea0f34004800b004a1a8c35980d90376034c94687bf109a159c07185910bb216dc85940e38b16176438f85b503ba3dba069cdd31956038c6a84079823a53ba035c09300d60584038c1cb004501ae01184430d5a074a022c023039601ac0038093029604fc06988750d660112035c023000e024c0a5813f10ea02bc35981ca80c726240d2823a808b375caa18c650ea62db2011c09301a6008c03c81850a7e14e4aa1402381260044003814b01ce04fc43a80fb008a02cc0578023039a018c0db94d1111a083471c40638126052c02280f50022439c041404590ea024c09f814b0022) (q (ReplayFast.packedGroup 6 0x46c00281cf02c605e410681d2804705d451e400f801a03e43af80330dfa1bfc376800f004e095436581190172153c08380290596012401b80e102b203cc011831500ca08ec13f8505022a049407640378d96046405c810721260eb40bb81e70396095a013c00f023202e4019800d0dfa1bfc3768107005203e400e84b911aa54140908009006e06aa011c31d01e5003e08c800f001a1bb437f86fd01f200740198023004e0952024c1d50092076400840498002015c1988008804f12e446a823f00fa081c01380088047003c00686ed0dfe1bf407c875f003a00cc011847b01ba095c0f1814f00b1008e00d81e50d96153c0ba82cb00461e8c416887d009208ec19c8e01022a049c28581450a422104032882908720eac0f38171038e095a024c01b03ca026c8b580ff002214acbbb831501320272011c6cb02ea209c2ee8891258a4c9c0d8823b009a0eac00882c1029e012408b811b03be0a8c08680d101f6008c7b5400f8232003c008402381be06a2007c00d01f21bfc376875f004614ac296855302ea003c0b0808301760474297852b001a1bfc37e80f901be0904aa1826d00320c9c02f408380020cc4193808302360162041c01d186a14140c883dd00b2045c446808d0351003e006875f0046154c02e80db02ea006c37e8033010642948488dab213e1b2c1f5800f063a01da041c11d048200cc041808f04d9020e048819e80bb01040bc4023803600cc041805d02ea036c12a88d5004600dc0909504806f062401b85b100ad0176019805c81071b2c08c850902ea0eb40f5871301fd008e46a9505024200240c0802280af000485282b11df500c608e817f004500360038057001a00a608e802386620002006c0570066003401180bb0472004411e80290681008e00090b505623c32006c057001a00cc43a8241046a42d4011909902563ed4018809701060c6c07780a90f26447436585c481070c740414057801a00cc305817f031a05d401180c9021e002402b82350256028c05780972996010c1f580fd063502be0af872d1f71028e84e872d03e9021e938817c801b0184006805782ea182c01981cd002202dc11e934b02123c0c01f875700ae0394365805d826a52f40ff405782ea1cb4196908d03da015c1b2815a801b00cc02e90b501ca036405d80e30b3e17f4006405d8066021c06c80bb01c6167c2fe800d016500a6014805a801b007419380b50f9e0a2402e800d22a1021e00082b105663c345f78e7a810b0534aa1835080d701f4068405f81fa0d4202dc7cf0285011607581008067004400386f70de61be40d3811f006612fc25c860d008900ce37986f7000e1be437495c1014600cc2d3856b0ad2069c00e805b003607ecaa181cd016e02cc0578c6f011a01ac08d805f027e0214972406b84ee0cb4136405b810e055a019c6f90de61ba4ae081a7000e007437b80330372010caa181cd03f602bc02d8c6f011a01ac02c811b00bd01ae0268603014202140e880e70ea25404a01405b85fa0782019c6f30dee04140b280330df257040d38007003a010caa181fb015e31bc09c804300b609b407d832d00d628dc0ce8a7083f7006c0a680fd1c6607fa043c039187a05340434105a376069c082415781e6082a082ccb900b1016e059805b021a09b406d832d02ad03ce07080f2812b169c0b2405b80b60432017c0fd005e429c08281231b5a03dc0088e170072025410782351dfe0a5c14881fb1fd5083e8538dad1f5607342f988752b8242540878b88805f03f40918dad023a08e412080f71f563bfc70b8097005e02a43c791170562344c85590a90b4e06e2106c1e3028d061692481c0818316a406081b9020103ce0ac8009062a03ca00ac185002903e607c801482e705cc00a416f82de0052052c0a5002901e648380148017002c00a4017802e01e20b6c16d002905ae0b58014806f005c01b40e1802e038400a4161802a005c0b04159802a005c0ac4179802e05e20a8c1510029030e00b80c30029082e10e8014826704cc00a4203802e5322100c3130029026604c801483ff005c12640a3802e028c00a40c5818a0052019c033002904be0978014832b065400a4147828e005208ec017023a00520fec691002907e639f801483e7005c3b941ef859200520f6c017057e0052083c017020e00520f4cb030029041600a80170209040e081801483bb1a2c00a40f581ea0052078c0f10029076e5d8801483b3005ca7741d5802e4b8a071c01701c600520e9c2710029074600b949a839f005cae840df802a005c06f40d9802a005c06c41cba91200520e3d5650029034e00a801701a5030606080148177005c05d80148387523400a41c1989600520dfcd17002906ee00b93dc8373005400b9418836b005c9ae41b1a59200520d6d1db0029069e00b90e68143028400a419d8c8200520cdc63f0029065e30b8014832719d400a418d8c2200520bfc615002905d6309801482cb005c2b1801482c7005c1e6415b802e09820abc01714c5052e00b89c68293005c5984135802e2caa098c017142d046600b825e81bb11fc00a40db89120052064c683002902e62468014815b005c5944085810a005204ec68f0029023e2e9801481131d9c00a40698c86005201dc03b0029019e349801480c7005c5554057802e0802028c017002a047409a40438296) (ReplayFast.packedGroup 6 0x6600c800b003e004c2ae80230196004401d80cd01aa029c02040238032002c015401f8042002c003801f01b6004c01782c100460112017c0210016001c00f80db0032004c01580111c6621d406580cf0b4603a40d381b5039a06dc5ce40238b3e06e200fc0210246007c719811d04823bfc14882b1006642aa00fc0130b4606ec005802b0022032c06780550369004e009800303160c5400c80ab006a09da00cc00b01ee0b040eb4013802e002c0d180210006036c4e98915018e2d041d6801114da0174047908e8003008400b811d032e0cac000400d80f605aa005c1a5002d0016010907320fa10dc6d04003802e0084044805102ea004c000801f0006167c07181b90bf60014006800b024605ec3788241054d002e01080dd04022aba002c021002e05d400980010006038c2fd85fd0afe167c0dc801f0176002c00280b901b603741008a1d0346273400680c7029e0554868960900c204ca002d16f0559000e00b8021003e05d4009800101b2022402880030032048c11c8023000a2ffc0b382ad0332005412481c48047008400b8013003e00640cf81750002014412081830b2208e40b38187012e0224091803b00160eac2d480230062201c19e838d03e2088c06b40198042005c00f81750026000400580510172036c06e80cd0032030450e81a3139a003402440198042005c06d80cd01ba02e400f8013001600140bb814f005d000e010801f02ea004c000800301b603740668019155d000e00b80210112003400f817500260004028817b033e08e41208167030e060c04b81f1000616443db80d7222e081410481bf0bea013444b401f8086005c01081750026000401f80d900160224028801f048203f40b580b301d61bf48b682bb13c228cc0148a648093053c8fb8056803f012400b802102ea004c000803f02ca0144006857f0012033400f806b047e46ea024c0170042004408881750026000401f81650bf615fc0dc847b0112002c0b08895008e08fc03b91bb001a05b2023c0cf2a0500fe00b802108f605d400980010112002c2d3859f001a05b400f80cd0a2201dc0238894807b0e1c00b403986fa005a017c9cd03462872009c32d002d002e00b832d018a005c0108089003602e40b4856100a200bc191800b037e00340ed80d90176225c2e8887f0382004c07080cd003e025438c80728027008400d80b902f608e4120816700220a7c0c38183007207c400187b70026044c0cc4019818205da00bc04304da079c01e823b031e008400881110e8e031c12a851900360794003801902ea1c4c1938029000220fc12b8017007d00f600d801902160b740c7800d064e009409e40318dba034a014c021017a070a00cc011004200a4018802f03ca063c006817503ce1b74045855f003a014c00c915d007a023402480fe80330084014818f02ea0034029809b11aa0954365801920660b3c1364019811602ec3e7801927b6027a029c875034e027c12580bb0f9d0126010811102ea001c2a982550d96012428380cd252a036c4b440498042154c12a852b022205d4003890b047609e496283391076148441581c704ae00fc06d929e806300c40c740298052054a01fc2c101d605c407b81d6805f04dc01f402d8042011c09740298e76063c0148327018900a6010873b0092036c021801b000e00ec0178029037a00b40068245042a07240f48262805b00b428c92df02ba1c1c5fe96150251012639d8053014207bc024801b000e00ec0de83072115012639d800700760122029c05901d6001c029818e805300a411d405980421cec01d8007005201640f1805f0172053c11d405f808600ba02cc5d10042001c014823b03ce063c0ce871103ba21ec8e781ad0e860e4c0f24057815600240be4029831e00a400d800700a7008404d81e7302606740c2404d90fe0702024c02101721cec0ac8103014242a201fc03f002100a60038049005204ec13b802102ea1cec01d804d08f6056412b802f00421c442a78175019a10640ca81f90ba2209444784390e5e0eac3628086809b008439d803b04ae03740cd90a7215203640b94049804200a439d80db009200ec0b0818f1a2a050400690288093008406d873b03ca00ec0d0802e8053079439d8029062a04b406680eb0e8e0b04008847100e2075c07a823f01ee01060da8170805304ec0d082770062008409d827702ea036c39d803b005e00a468e806d04d900a601080db0e7600ec01780d90e76090413681e701e201b40ce8d1e804300a40104037803a031a014c029027607fc08c81f70053052c014811901120034008832d034a04c493f807f018602b40ac806300d2048c03a81ae805300b40f9813502320224028801b02620044088800d03661b2c0a4802922d602c2014c6dd0abe004408d81170a32007405b80ff0a56242c0468143003232dc03780bb00c2073200fc7090e0a1b7401d400f817608e400c400d80660034376801f2a0a2354020800f00a2002437f855301f200740218053004f12e411f8cc70055007e00686ff001a003c0288027003e1bf407c827f01c2056407983150a0a004401c8c34803f009c007832d00a2003407c801d00220b0437e86ff00b209fc07d811b022e0c7400d80092eee00a444681a9011a084411a8085003d00a606883dd02c1009e007832d001a1bf402c8011063a))) (q (ReplayFast.packedGroup 4 0x340088111006e009c020884110fe001c01781fd0045003e0088111001a001400180370056009c0348044801300640038029005600140048007001a00bc0078027009221f4033808f0045003e65c8002801b010c000801b002202dc0268035029e00dc08d801d002a003407c803b02a21b7401280ff001e14ac029804f011a223200ac015028e06d40dc9151039a02940b78218801b0004008804d023600dc00a8031000e00340e78203001201e2006c0b3000200440038039007a005c07f8051001a00840198053046a012c11e4053839a016c2b6954880a302ec11c805a809b006c0014031806200aa010d4d30041000e0018276809302fc0104045ae6a0082020d34d004100fe1f7802080630374010402f81b60082015c003166d009e0018b408047000c53640178642005a00fc003156d00660018a24802b001402180ea801b00848448da7086e41e2002c005001a024c009c00301010036002800b802e000c73840058006006c5128013003e0014011859f0bee1a6c0188694800b000c005818b122a001406580cf0022223413b40058006005c0108013003e008c00c80db002a2adc1a680050b460032011c019002e008406d81a300261744005818b0aba0044160811100e211c423a84ed09fe0f3c07b80cb07de531c03b88b9004d) (q (ReplayFast.packedGroup 1 0x34aba80e1000a00ac01680268003004c0008003006e0074006800f02c2004408882c1001200bc01380070c7a064c023803f111a0f3c0658832800f) (ReplayFast.packedGroup 0 0xf80010006002c00d40038036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38876 : (runProg 6 (evenMask 217) (s38876,get4 s38876 0) p38876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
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
  intro h16 h26 h48 h70 h78 h84 h87 h88 h90 h91 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z7737,(R u1 Z3 1)⟩,⟨Z1045,(R (R Z5263 u48 48) u112 112),Z1045,Z1045⟩,⟨Z1876,Z6442,Z1876,Z1876⟩,⟨(R u113 Z2719 113),Z7138,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z178,Z3830,Z7808,Z178⟩,⟨Z1266,(R (R Z5489 u48 48) u112 112),Z1266,Z1266⟩,⟨Z2053,(R Z6727 u70 70),Z2053,Z2053⟩,⟨Z2851,Z7400,Z2851,Z2851⟩⟩,⟨⟨Z406,Z4636,Z406,Z406⟩,⟨Z1498,(R (R Z5769 u48 48) u112 112),Z1498,Z1498⟩,⟨(R u107 Z2239 107),Z6858,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3098 124),Z7479,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4894 u48 48) u112 112),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u16 Z1631 16),(R Z6066 u70 70),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2518 113),(R Z6993 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,Z7589,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7754,(R u65 Z32 65)⟩,⟨Z1101,(R (R Z5298 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z6546,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2759,Z7189,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z237 65),Z3882,Z7835,(R u65 Z237 65)⟩,⟨(R u26 Z1317 26),(R (R Z5549 u87 87) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2085,Z6787,Z2085,Z2085⟩,⟨(R u88 Z2875 88),Z7417,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4739 u91 91),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1520 26),(R (R Z5802 u48 48) u112 112),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),Z6883,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3153 u126 126),Z7513,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4961 u48 48) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1674 u80 80),Z6166,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2550 113),(R Z7010 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3432,Z7609,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,Z7771,(R u65 Z70 65)⟩,⟨(R u88 Z1134 88),(R (R Z5362 u84 84) u91 91),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1980,Z6598,Z1980,Z1980⟩,⟨Z2796,Z7217,Z2796,Z2796⟩⟩,⟨⟨Z322,(R (R Z4236 u48 48) u112 112),Z322,Z322⟩,⟨Z1371,(R Z5653 u91 91),Z1371,Z1371⟩,⟨Z2155,Z6808,Z2155,Z2155⟩,⟨(R u113 Z2937 113),Z7444,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4793 u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1574,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1574,Z1574⟩,⟨(R u109 Z2325 109),(R Z6937 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3234,Z7530,Z3234,Z3234⟩⟩,⟨⟨Z906,Z5023,Z906,Z906⟩,⟨Z1774,Z6318,Z1774,Z1774⟩,⟨(R u113 Z2604 113),Z7068,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,Z7691,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,Z7787,(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),(R Z5393 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2022,Z6662,Z2022,Z2022⟩,⟨Z2821,Z7256,Z2821,Z2821⟩⟩,⟨⟨Z353,(R Z4470 u91 91),Z353,Z353⟩,⟨(R u124 Z1458 124),(R Z5715 u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2214 43),Z6842,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),Z7460,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,Z4850,Z618,Z618⟩,⟨Z1590,Z6006,Z1590,Z1590⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6961 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3266,Z7551,Z3266,Z3266⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R (R Z5203 u48 48) u84 84) u112 112),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1837,Z6372,Z1837,Z1837⟩,⟨Z2660,Z7094,Z2660,Z2660⟩,⟨Z3542,Z7711,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7741,(R u65 Z19 65)⟩,⟨Z1065,Z5270,Z1065,Z1065⟩,⟨Z1882,Z6496,Z1882,Z1882⟩,⟨Z2731,Z7142,Z2731,Z2731⟩⟩,⟨⟨Z189,Z3861,Z7814,Z189⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5502 u48 48) u112 112),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2061,Z6740,Z2061,Z2061⟩,⟨Z2861,Z7404,Z2861,Z2861⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4674 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,(R (R Z5774 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z6865,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3102 124),Z7483,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4932 u48 48) u112 112),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u16 Z1641 16),(R Z6074 u70 70),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2522,(R Z6997 u70 70),Z2522,Z2522⟩,⟨Z3353,Z7593,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z7758,(R u1 Z38 1)⟩,⟨Z1105,(R Z5308 u126 126),Z1105,Z1105⟩,⟨Z1943,Z6564,Z1943,Z1943⟩,⟨Z2772,Z7194,Z2772,Z2772⟩⟩,⟨⟨(R Z268 u14 14),Z3886,Z7841,(R Z268 u14 14)⟩,⟨(R u26 Z1321 26),(R Z5558 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2094,Z6791,Z2094,Z2094⟩,⟨(R u88 Z2879 88),Z7421,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4746 u48 48) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1528,(R (R Z5818 u48 48) u112 112),Z1528,Z1528⟩,⟨(R u109 Z2313 109),(R Z6897 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3173,Z7517,Z3173,Z3173⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R (R Z4974 u48 48) u87 87) u112 112),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6220,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7021 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3437,Z7619,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z7775,(R u1 Z89 1)⟩,⟨Z1159,(R Z5373 u84 84),Z1159,Z1159⟩,⟨Z1990,Z6616,Z1990,Z1990⟩,⟨Z2804,Z7239,Z2804,Z2804⟩⟩,⟨⟨Z328,(R Z4300 u84 84),Z328,Z328⟩,⟨Z1385,(R (R (R Z5667 u48 48) u91 91) u112 112),Z1385,Z1385⟩,⟨Z2178,Z6813,Z2178,Z2178⟩,⟨(R u26 Z2964 26),Z7448,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z594,(R Z4798 u84 84),Z594,Z594⟩,⟨Z1578,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1578,Z1578⟩,⟨Z2329,(R Z6941 u70 70),Z2329,Z2329⟩,⟨Z3239,Z7534,Z3239,Z3239⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z5032,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1780,Z6326,Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z7073,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3506,Z7696,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3811,Z7791,Z159⟩,⟨(R u88 Z1247 88),(R (R (R Z5403 u48 48) u84 84) u112 112),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2032,Z6696,Z2032,Z2032⟩,⟨(R Z2835 u87 87),Z7264,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4534 u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1468,(R (R Z5733 u48 48) u112 112),Z1468,Z1468⟩,⟨(R u107 Z2226 107),Z6846,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3082 124),Z7464,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4859,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1602,Z6014,Z1602,Z1602⟩,⟨(R u113 Z2506 113),(R Z6966 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3295 124),Z7560,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z997,(R Z5224 u87 87),Z997,Z997⟩,⟨Z1852,Z6406,Z1852,Z1852⟩,⟨(R u124 Z2668 124),Z7118,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3566,Z7721,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7745,(R u65 Z23 65)⟩,⟨Z1078,Z5276,Z1078,Z1078⟩,⟨Z1887,Z6520,Z1887,Z1887⟩,⟨Z2745,Z7151,Z2745,Z2745⟩⟩,⟨⟨(R Z193 u84 84),Z3874,Z7819,(R Z193 u84 84)⟩,⟨(R u26 Z1309 26),(R (R Z5531 u87 87) u91 91),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2072,Z6763,Z2072,Z2072⟩,⟨(R Z2865 u24 24),Z7408,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z459,(R (R Z4694 u48 48) u112 112),Z459,Z459⟩,⟨Z1509,(R (R Z5782 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6871,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3108 45),Z7487,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z761,(R Z4942 u84 84),Z761,Z761⟩,⟨(R u88 Z1653 88),(R Z6088 u70 70),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2526 49),(R Z7001 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,Z7597,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,Z7763,(R u1 Z42 1)⟩,⟨Z1115,(R (R Z5333 u84 84) u87 87),Z1115,Z1115⟩,⟨Z1955,Z6578,Z1955,Z1955⟩,⟨(R Z2781 u126 126),Z7199,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4030 u48 48) u112 112),Z7848,(R Z272 u14 14)⟩,⟨(R u26 Z1325 26),(R (R Z5570 u87 87) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2100 u112 112),Z6796,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u88 Z2885 88),Z7436,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4779 u48 48) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1537 26),(R (R Z5831 u48 48) u112 112),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2317 109),(R Z6910 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3180,Z7522,Z3180,Z3180⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4994 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z6298,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R Z7030 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,Z7627,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,Z7779,(R u65 Z115 65)⟩,⟨Z1163,(R (R Z5380 u84 84) u126 126),Z1163,Z1163⟩,⟨(R Z1994 u70 70),Z6630,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2809,Z7246,Z2809,Z2809⟩⟩,⟨⟨Z335,(R (R Z4351 u48 48) u112 112),Z335,Z335⟩,⟨(R u26 Z1416 26),(R (R (R Z5682 u48 48) u91 91) u112 112),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2199,Z6831,Z2199,Z2199⟩,⟨(R (R Z2997 u90 90) u126 126),Z7452,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z607,(R Z4816 u87 87),Z607,Z607⟩,⟨Z1582,Z5972,Z1582,Z1582⟩,⟨(R u109 Z2360 109),(R Z6945 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3252,Z7538,Z3252,Z3252⟩⟩,⟨⟨Z953,(R (R Z5047 u48 48) u112 112),Z953,Z953⟩,⟨(R u43 Z1789 43),Z6336,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z7078,Z2628,Z2628⟩,⟨Z3521,Z7702,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z163,Z3820,Z7796,Z163⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z5417 u84 84) u126 126),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2043,Z6710,Z2043,Z2043⟩,⟨(R Z2839 u87 87),Z7279,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z366,(R (R Z4569 u48 48) u112 112),Z366,Z366⟩,⟨Z1487,(R (R Z5746 u48 48) u112 112),Z1487,Z1487⟩,⟨(R u107 Z2230 107),Z6850,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3089 124),Z7468,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4868,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1620 u87 87) u91 91),(R Z6036 u70 70),(R (R Z1620 u87 87) u91 91),(R (R Z1620 u87 87) u91 91)⟩,⟨(R u113 Z2510 113),(R Z6970 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,Z7566,Z3317,Z3317⟩⟩,⟨⟨Z1004,(R (R (R Z5230 u48 48) u87 87) u112 112),Z1004,Z1004⟩,⟨Z1859,Z6420,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z7127,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3574,Z7728,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,Z7749,(R u65 Z27 65)⟩,⟨Z1093,Z5288,Z1093,Z1093⟩,⟨(R u45 Z1892 45),Z6532,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2751,Z7166,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z206 1),Z3878,Z7829,(R u1 Z206 1)⟩,⟨(R u26 Z1313 26),(R Z5543 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2078,Z6783,Z2078,Z2078⟩,⟨(R u88 Z2870 88),Z7413,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4706 u48 48) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1516,Z5792,Z1516,Z1516⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6877,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3145 109),Z7494,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4950 u84 84) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1662 88),Z6120,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2530 49),(R Z7005 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3382,Z7601,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,Z7767,(R u65 Z63 65)⟩,⟨(R u88 Z1125 88),(R (R Z5339 u84 84) u87 87),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1964,Z6588,Z1964,Z1964⟩,⟨(R Z2785 u126 126),Z7206,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z309,(R (R Z4102 u48 48) u112 112),Z309,Z309⟩,⟨(R u26 Z1330 26),(R (R (R Z5580 u48 48) u87 87) u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6801,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),Z7440,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4788 u84 84),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u78 Z1559 78),(R (R Z5846 u48 48) u112 112),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2321 109),(R Z6932 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3184,Z7526,Z3184,Z3184⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5003,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1769,Z6310,Z1769,Z1769⟩,⟨(R u49 Z2579 49),(R Z7035 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,Z7632,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,Z7783,(R u65 Z125 65)⟩,⟨Z1167,(R Z5384 u84 84),Z1167,Z1167⟩,⟨Z2017,Z6650,Z2017,Z2017⟩,⟨Z2815,Z7251,Z2815,Z2815⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4376 u87 87) u91 91),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1424 26),(R (R (R Z5698 u48 48) u91 91) u112 112),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2204,Z6838,Z2204,Z2204⟩,⟨(R u43 Z3019 43),Z7456,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4824 u87 87) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1586,Z5996,Z1586,Z1586⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6954 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3261,Z7543,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R (R Z5194 u84 84) u87 87),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R u107 Z1819 107),Z6348,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,Z7087,Z2651,Z2651⟩,⟨Z3536,Z7706,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z167,Z3825,Z7802,Z167⟩,⟨(R u26 Z1255 26),(R (R Z5468 u48 48) u112 112),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2048,(R Z6721 u70 70),Z2048,Z2048⟩,⟨Z2843,Z7288,Z2843,Z2843⟩⟩,⟨⟨Z386,(R (R Z4602 u48 48) u112 112),Z386,Z386⟩,⟨Z1493,(R (R Z5763 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u107 Z2235 107),Z6854,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3094 124),Z7474,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4878 u48 48) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1624 u87 87) u91 91),(R Z6050 u70 70),(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,⟨(R u113 Z2514 113),(R Z6988 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3322,Z7585,Z3322,Z3322⟩⟩,⟨⟨(R Z1011 u24 24),(R Z5248 u91 91),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1867,Z6434,Z1867,Z1867⟩,⟨(R u113 Z2712 113),Z7133,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3589,Z7733,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7738,(R u1 Z4 1)⟩,⟨Z1056,Z5264,Z1056,Z1056⟩,⟨Z1877,Z6446,Z1877,Z1877⟩,⟨(R u113 Z2720 113),Z7139,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z180,Z3831,Z7810,Z180⟩,⟨Z1299,(R (R Z5494 u48 48) u112 112),Z1299,Z1299⟩,⟨Z2055,(R Z6730 u70 70),Z2055,Z2055⟩,⟨Z2852,Z7401,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z414 1),(R Z4644 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,Z5770,Z1499,Z1499⟩,⟨(R u107 Z2240 107),Z6861,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3099 124),Z7480,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z4896 u48 48) u112 112) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1632,(R Z6068 u70 70),Z1632,Z1632⟩,⟨(R u113 Z2519 113),(R Z6994 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3340,Z7590,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,Z7755,(R u65 Z34 65)⟩,⟨Z1102,(R (R Z5303 u48 48) u112 112),Z1102,Z1102⟩,⟨(R u109 Z1931 109),Z6554,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2763,Z7191,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z239 65),Z3883,Z7836,(R u65 Z239 65)⟩,⟨(R u26 Z1318 26),(R Z5550 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2087,Z6788,Z2087,Z2087⟩,⟨(R u88 Z2876 88),Z7418,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z509 u90 90),Z4740,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1523,(R (R Z5807 u48 48) u112 112),Z1523,Z1523⟩,⟨(R u45 Z2310 45),(R Z6886 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3162,Z7514,Z3162,Z3162⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4967 u87 87) u91 91),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6174,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7012 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3433,Z7611,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,Z7772,(R u65 Z71 65)⟩,⟨(R u88 Z1136 88),(R Z5363 u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1981,Z6600,Z1981,Z1981⟩,⟨Z2797,Z7225,Z2797,Z2797⟩⟩,⟨⟨Z323,Z4252,Z323,Z323⟩,⟨Z1381,(R (R (R Z5658 u48 48) u91 91) u112 112),Z1381,Z1381⟩,⟨Z2175,Z6809,Z2175,Z2175⟩,⟨Z2942,Z7445,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z583 16),(R (R (R Z4794 u48 48) u84 84) u112 112),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1575,(R (R Z5856 u48 48) u112 112),Z1575,Z1575⟩,⟨(R u109 Z2326 109),(R Z6938 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3235,Z7531,Z3235,Z3235⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z5024 u48 48) u112 112),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1775,Z6320,Z1775,Z1775⟩,⟨(R u113 Z2605 113),Z7069,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,Z7693,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z7788,Z139⟩,⟨(R u88 Z1241 88),(R (R Z5395 u84 84) u126 126),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2025,Z6670,Z2025,Z2025⟩,⟨Z2827,Z7257,Z2827,Z2827⟩⟩,⟨⟨Z354,(R (R (R Z4494 u48 48) u91 91) u112 112),Z354,Z354⟩,⟨(R (R (R Z1460 u84 84) u90 90) u91 91),Z5716,(R (R (R Z1460 u84 84) u90 90) u91 91),(R (R (R Z1460 u84 84) u90 90) u91 91)⟩,⟨(R u43 Z2222 43),Z6843,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),Z7461,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4854 u48 48) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1591,Z6008,Z1591,Z1591⟩,⟨(R u49 Z2490 49),(R Z6962 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3268,Z7552,Z3268,Z3268⟩⟩,⟨⟨Z991,(R Z5207 u84 84),Z991,Z991⟩,⟨Z1844,Z6378,Z1844,Z1844⟩,⟨(R u124 Z2662 124),Z7097,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3543,Z7717,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7742,(R u65 Z20 65)⟩,⟨Z1067,(R (R Z5272 u48 48) u112 112),Z1067,Z1067⟩,⟨Z1884,Z6500,Z1884,Z1884⟩,⟨Z2734,Z7143,Z2734,Z2734⟩⟩,⟨⟨(R Z190 u84 84),Z3866,Z7816,(R Z190 u84 84)⟩,⟨(R Z1305 u90 90),(R (R Z5521 u87 87) u91 91),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2062,Z6742,Z2062,Z2062⟩,⟨(R Z2862 u24 24),Z7405,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4675 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R Z5777 u126 126),Z1504,Z1504⟩,⟨(R u43 Z2246 43),Z6868,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3103 124),Z7484,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z724,(R (R Z4938 u84 84) u87 87),Z724,Z724⟩,⟨(R u16 Z1644 16),(R Z6078 u70 70),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2523 49),(R Z6998 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,Z7594,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,Z7759,(R u1 Z39 1)⟩,⟨Z1112,(R (R (R Z5322 u48 48) u84 84) u112 112),Z1112,Z1112⟩,⟨Z1944,Z6566,Z1944,Z1944⟩,⟨Z2773,Z7195,Z2773,Z2773⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z3955 u48 48) u112 112),Z7842,(R Z269 u14 14)⟩,⟨(R u26 Z1322 26),(R (R (R Z5561 u48 48) u87 87) u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2096 u112 112),Z6792,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u88 Z2881 88),Z7422,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u43 Z531 43),Z4750,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1530 26),(R (R Z5823 u48 48) u112 112),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2314 109),(R Z6900 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3174,Z7518,Z3174,Z3174⟩⟩,⟨⟨Z830,(R (R Z4977 u87 87) u126 126),Z830,Z830⟩,⟨Z1731,Z6232,Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z7023 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3439,Z7622,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,Z7776,(R u1 Z91 1)⟩,⟨Z1160,(R Z5374 u84 84),Z1160,Z1160⟩,⟨(R Z1991 u70 70),Z6620,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2806,Z7240,Z2806,Z2806⟩⟩,⟨⟨Z330,Z4340,Z330,Z330⟩,⟨Z1413,(R (R Z5670 u91 91) u126 126),Z1413,Z1413⟩,⟨Z2180,Z6817,Z2180,Z2180⟩,⟨(R u26 Z2965 26),Z7449,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z599,(R (R Z4808 u48 48) u112 112),Z599,Z599⟩,⟨Z1579,(R Z5871 u126 126),Z1579,Z1579⟩,⟨(R u45 Z2334 45),(R Z6942 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3241,Z7535,Z3241,Z3241⟩⟩,⟨⟨(R Z934 u90 90),Z5035,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1781,Z6328,Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z7074,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3512,Z7697,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z160,Z3813,Z7792,Z160⟩,⟨(R u88 (R (R Z1248 u84 84) u87 87) 88),(R (R (R Z5408 u48 48) u84 84) u112 112),(R u88 (R (R Z1248 u84 84) u87 87) 88),(R u88 (R (R Z1248 u84 84) u87 87) 88)⟩,⟨Z2035,Z6698,Z2035,Z2035⟩,⟨(R Z2836 u87 87),Z7270,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z360,(R (R Z4536 u48 48) u112 112),Z360,Z360⟩,⟨Z1471,(R (R Z5738 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u107 Z2227 107),Z6847,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3083 124),Z7465,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4861,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1608,Z6018,Z1608,Z1608⟩,⟨(R u113 Z2507 113),(R Z6967 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3297 124),Z7562,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z998,(R Z5225 u87 87),Z998,Z998⟩,⟨Z1853,Z6410,Z1853,Z1853⟩,⟨(R u124 Z2671 124),Z7119,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3569,Z7722,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7746,(R u65 Z24 65)⟩,⟨(R Z1089 u87 87),(R (R Z5280 u48 48) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1888,Z6526,Z1888,Z1888⟩,⟨Z2748,Z7157,Z2748,Z2748⟩⟩,⟨⟨Z194,Z3875,Z7821,Z194⟩,⟨(R u26 Z1310 26),(R Z5532 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2073 u48 48),Z6779,(R Z2073 u48 48),(R Z2073 u48 48)⟩,⟨(R Z2866 u24 24),Z7409,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4696 u48 48) u112 112),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1513,(R Z5784 u126 126),Z1513,Z1513⟩,⟨(R u107 Z2272 107),Z6872,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3115 45),Z7488,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z764,(R Z4944 u84 84),Z764,Z764⟩,⟨Z1655,(R Z6098 u70 70),Z1655,Z1655⟩,⟨(R u49 Z2527 49),(R Z7002 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,Z7764,(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1956,Z6582,Z1956,Z1956⟩,⟨(R Z2782 u126 126),Z7200,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4032 u48 48) u112 112),Z7850,(R Z273 u14 14)⟩,⟨(R u26 Z1326 26),(R (R (R Z5572 u48 48) u87 87) u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2101 u112 112),Z6797,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u88 Z2886 88),Z7437,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4782 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1547,(R (R Z5838 u48 48) u112 112),Z1547,Z1547⟩,⟨(R u109 Z2318 109),(R Z6911 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3181,Z7523,Z3181,Z3181⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4997 u48 48) u91 91) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,Z6300,Z1755,Z1755⟩,⟨Z2574,(R Z7031 u70 70),Z2574,Z2574⟩,⟨Z3465,Z7628,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,Z7780,(R u65 Z116 65)⟩,⟨Z1164,(R Z5381 u84 84),Z1164,Z1164⟩,⟨(R Z1995 u70 70),Z6634,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2810,Z7247,Z2810,Z2810⟩⟩,⟨⟨Z341,(R (R Z4352 u48 48) u112 112),Z341,Z341⟩,⟨Z1418,(R (R Z5685 u91 91) u126 126),Z1418,Z1418⟩,⟨Z2201,Z6833,Z2201,Z2201⟩,⟨Z2999,Z7453,Z2999,Z2999⟩⟩,⟨⟨Z611,(R Z4817 u87 87),Z611,Z611⟩,⟨Z1583,Z5976,Z1583,Z1583⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6948 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3255,Z7539,Z3255,Z3255⟩⟩,⟨⟨Z958,(R (R (R Z5049 u48 48) u112 112) u126 126),Z958,Z958⟩,⟨(R u43 Z1802 43),Z6342,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2647,Z7081,Z2647,Z2647⟩,⟨Z3524,Z7703,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z164,Z3821,Z7797,Z164⟩,⟨(R u88 (R (R Z1252 u84 84) u87 87) 88),(R (R (R Z5426 u48 48) u87 87) u112 112),(R u88 (R (R Z1252 u84 84) u87 87) 88),(R u88 (R (R Z1252 u84 84) u87 87) 88)⟩,⟨Z2044,Z6712,Z2044,Z2044⟩,⟨Z2840,Z7281,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4570 u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1488,Z5754,Z1488,Z1488⟩,⟨(R u107 Z2232 107),Z6851,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3091 124),Z7470,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4870,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1621 u91 91),(R Z6042 u70 70),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u113 Z2511 113),(R Z6982 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,Z7578,Z3318,Z3318⟩⟩,⟨⟨Z1005,(R (R Z5233 u87 87) u126 126),Z1005,Z1005⟩,⟨Z1862,Z6422,Z1862,Z1862⟩,⟨(R u49 Z2688 49),Z7128,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3575,Z7729,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,Z7751,(R u65 Z28 65)⟩,⟨(R Z1094 u87 87),(R Z5290 u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1918 109),Z6534,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,Z7169,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z231 65),Z3879,Z7831,(R u65 Z231 65)⟩,⟨(R u26 Z1314 26),(R Z5544 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2079,Z6784,Z2079,Z2079⟩,⟨Z2871,Z7414,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4708 u48 48) u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1517,(R Z5794 u126 126),Z1517,Z1517⟩,⟨(R u45 Z2299 45),Z6879,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3147 109),Z7496,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4951 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1664,Z6134,Z1664,Z1664⟩,⟨(R u49 Z2531 49),(R Z7006 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3386,Z7602,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7768,(R u65 Z64 65)⟩,⟨Z1128,(R (R Z5352 u84 84) u91 91),Z1128,Z1128⟩,⟨Z1970,Z6594,Z1970,Z1970⟩,⟨(R Z2786 u126 126),Z7209,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z310,(R (R Z4104 u48 48) u112 112),Z310,Z310⟩,⟨(R u26 Z1333 26),(R (R Z5582 u87 87) u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6802,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z7441,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z565,(R Z4789 u84 84),Z565,Z565⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5848 u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2322 109),(R Z6933 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z7527,Z3211,Z3211⟩⟩,⟨⟨Z883,(R (R Z5007 u48 48) u112 112),Z883,Z883⟩,⟨Z1770,Z6312,Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R Z7036 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3491,Z7688,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7784,(R u65 Z126 65)⟩,⟨Z1168,(R (R (R Z5385 u48 48) u84 84) u112 112),Z1168,Z1168⟩,⟨Z2018,Z6652,Z2018,Z2018⟩,⟨Z2816,Z7253,Z2816,Z2816⟩⟩,⟨⟨(R Z350 u87 87),(R Z4378 u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1425 26),(R (R (R (R Z5700 u48 48) u91 91) u112 112) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2206,Z6839,Z2206,Z2206⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7457,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z615,(R Z4838 u91 91),Z615,Z615⟩,⟨Z1587,Z5998,Z1587,Z1587⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6955 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3262,Z7544,Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R Z5196 u84 84) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u107 Z1827 107),Z6350,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2653 u60 60),Z7091,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3538,Z7707,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z172,Z3826,Z7803,Z172⟩,⟨(R u26 Z1257 26),Z5473,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2049,(R Z6722 u70 70),Z2049,Z2049⟩,⟨Z2845,Z7289,Z2845,Z2845⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4604 u48 48) u112 112),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1494,Z5764,Z1494,Z1494⟩,⟨(R u107 Z2236 107),Z6855,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3095 124),Z7475,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4884 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1625,(R Z6052 u70 70),Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R Z6990 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,Z7586,Z3325,Z3325⟩⟩,⟨⟨(R Z1014 u24 24),(R (R (R Z5253 u48 48) u91 91) u112 112),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1873,Z6436,Z1873,Z1873⟩,⟨(R u113 Z2713 113),Z7134,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3591,Z7734,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,Z7739,(R u1 Z8 1)⟩,⟨Z1063,Z5267,Z1063,Z1063⟩,⟨Z1878,Z6448,Z1878,Z1878⟩,⟨(R u113 Z2725 113),Z7140,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z185,Z3837,Z7811,Z185⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z5499 u48 48) u112 112),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2056,Z6738,Z2056,Z2056⟩,⟨Z2854,Z7402,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4654 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,(R Z5772 u126 126),Z1500,Z1500⟩,⟨(R u107 Z2241 107),Z6862,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3100 124),Z7481,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z4897 u48 48) u112 112),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u16 Z1635 16),(R Z6070 u70 70),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2520 113),(R Z6995 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3351,Z7591,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z7756,Z35⟩,⟨Z1103,(R (R (R Z5305 u48 48) u112 112) u126 126),Z1103,Z1103⟩,⟨(R u109 Z1936 109),Z6556,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2764,Z7192,Z2764,Z2764⟩⟩,⟨⟨(R Z244 u70 70),Z3884,Z7838,(R Z244 u70 70)⟩,⟨(R u26 Z1319 26),(R Z5552 u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2088,Z6789,Z2088,Z2088⟩,⟨Z2877,Z7419,Z2877,Z2877⟩⟩,⟨⟨Z512,Z4741,Z512,Z512⟩,⟨(R u26 Z1524 26),(R (R (R Z5809 u48 48) u112 112) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2311 45),(R Z6888 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3169,Z7515,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z785 16),(R Z4970 u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6176,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7013 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3434,Z7612,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3715,Z7773,(R Z87 u70 70)⟩,⟨Z1139,(R Z5364 u84 84),Z1139,Z1139⟩,⟨Z1983,Z6602,Z1983,Z1983⟩,⟨Z2801,Z7226,Z2801,Z2801⟩⟩,⟨⟨Z324,(R (R (R Z4294 u48 48) u84 84) u112 112),Z324,Z324⟩,⟨Z1382,(R Z5662 u91 91),Z1382,Z1382⟩,⟨Z2176,Z6811,Z2176,Z2176⟩,⟨Z2946,Z7446,Z2946,Z2946⟩⟩,⟨⟨Z589,(R Z4795 u84 84),Z589,Z589⟩,⟨Z1576,(R (R (R Z5864 u48 48) u112 112) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2327 109),(R Z6939 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3236,Z7532,Z3236,Z3236⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z5028,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1778,Z6322,Z1778,Z1778⟩,⟨(R u113 Z2612 113),Z7071,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3501,Z7694,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z7789,Z141⟩,⟨(R u88 Z1242 88),(R (R (R Z5398 u48 48) u84 84) u112 112),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2028,Z6686,Z2028,Z2028⟩,⟨Z2830,Z7261,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4496 u48 48) u91 91) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1466,(R (R Z5720 u48 48) u112 112),Z1466,Z1466⟩,⟨(R u43 Z2224 43),Z6844,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3079 124),Z7462,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4857 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1592,Z6010,Z1592,Z1592⟩,⟨(R u49 Z2495 49),(R Z6963 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3273,Z7556,Z3273,Z3273⟩⟩,⟨⟨Z992,(R (R Z5217 u48 48) u112 112),Z992,Z992⟩,⟨Z1849,Z6384,Z1849,Z1849⟩,⟨(R u124 Z2665 124),Z7098,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3563,Z7718,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7743,(R u65 Z21 65)⟩,⟨Z1076,Z5273,Z1076,Z1076⟩,⟨Z1885,Z6502,Z1885,Z1885⟩,⟨Z2736,Z7144,Z2736,Z2736⟩⟩,⟨⟨(R Z191 u84 84),Z3868,Z7817,(R Z191 u84 84)⟩,⟨(R Z1306 u91 91),(R (R Z5522 u87 87) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2065,Z6754,Z2065,Z2065⟩,⟨(R Z2863 u24 24),Z7406,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4676 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1506,(R (R Z5779 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u43 Z2251 43),Z6869,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3104 124),Z7485,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4940 u84 84) u91 91),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1647 u24 24),(R Z6082 u70 70),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u49 Z2524 49),(R Z6999 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z7595,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,Z7760,(R u1 Z40 1)⟩,⟨Z1113,(R (R (R Z5328 u84 84) u87 87) u91 91),Z1113,Z1113⟩,⟨Z1949,Z6568,Z1949,Z1949⟩,⟨Z2776,Z7196,Z2776,Z2776⟩⟩,⟨⟨Z270,Z3976,Z7845,Z270⟩,⟨(R u26 Z1323 26),(R Z5562 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2097 u112 112),Z6793,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u88 Z2882 88),Z7434,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u43 Z532 43),Z4769,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u26 Z1532 26),(R (R Z5828 u48 48) u112 112),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2315 109),(R Z6902 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3176,Z7520,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4991 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,Z6294,Z1742,Z1742⟩,⟨(R u113 Z2556 113),(R Z7026 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,Z7623,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z7777,(R u1 Z100 1)⟩,⟨Z1161,(R Z5376 u84 84),Z1161,Z1161⟩,⟨(R Z1992 u70 70),Z6626,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2807,Z7242,Z2807,Z2807⟩⟩,⟨⟨Z331,(R (R Z4349 u48 48) u112 112),Z331,Z331⟩,⟨(R u26 Z1414 26),(R Z5671 u91 91),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2196,Z6829,Z2196,Z2196⟩,⟨(R u124 Z2975 124),Z7450,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z605,(R (R Z4814 u87 87) u91 91),Z605,Z605⟩,⟨Z1580,(R Z5954 u70 70),Z1580,Z1580⟩,⟨(R u45 Z2335 45),(R Z6943 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3242,Z7536,Z3242,Z3242⟩⟩,⟨⟨Z936,(R (R Z5037 u48 48) u112 112),Z936,Z936⟩,⟨Z1782,Z6332,Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z7075,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3517,Z7700,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3816,Z7793,Z161⟩,⟨(R u88 (R (R Z1249 u84 84) u87 87) 88),(R (R (R (R Z5410 u48 48) u84 84) u112 112) u126 126),(R u88 (R (R Z1249 u84 84) u87 87) 88),(R u88 (R (R Z1249 u84 84) u87 87) 88)⟩,⟨Z2038,Z6700,Z2038,Z2038⟩,⟨(R Z2837 u87 87),Z7271,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u16 Z362 16),(R Z4546 u126 126),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1477,(R (R Z5743 u48 48) u112 112),Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z6848,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3085 124),Z7466,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4863 u48 48) u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1614,Z6026,Z1614,Z1614⟩,⟨(R u113 Z2508 113),(R Z6968 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u124 Z3308 124),Z7563,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z999,(R Z5226 u87 87),Z999,Z999⟩,⟨Z1856,Z6414,Z1856,Z1856⟩,⟨(R Z2677 u84 84),Z7125,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3570,Z7725,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z7747,(R u65 Z25 65)⟩,⟨(R Z1090 u87 87),Z5284,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1889,Z6528,Z1889,Z1889⟩,⟨Z2749,Z7159,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z195 1),Z3876,Z7822,(R u1 Z195 1)⟩,⟨(R u26 Z1311 26),(R (R (R Z5537 u48 48) u87 87) u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2074 u48 48),Z6780,(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨Z2867,Z7410,Z2867,Z2867⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4702 u48 48) u112 112) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1514,(R Z5788 u126 126),Z1514,Z1514⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6873,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3121 45),Z7491,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z767,(R Z4946 u84 84),Z767,Z767⟩,⟨(R u88 Z1656 88),(R Z6100 u70 70),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2528 49),(R Z7003 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3378,Z7599,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,Z7765,(R u1 Z44 1)⟩,⟨(R u88 Z1122 88),(R (R Z5336 u84 84) u87 87),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1959,Z6584,Z1959,Z1959⟩,⟨Z2783,Z7201,Z2783,Z2783⟩⟩,⟨⟨Z300,Z4064,Z7851,Z300⟩,⟨(R u26 Z1327 26),(R (R (R Z5577 u48 48) u87 87) u112 112),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6798,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2887,Z7438,Z2887,Z2887⟩⟩,⟨⟨(R u107 Z551 107),Z4783,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u78 Z1548 78),(R (R Z5843 u48 48) u112 112),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2319 109),(R Z6915 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3182,Z7524,Z3182,Z3182⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5000 u91 91) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z6306,Z1756,Z1756⟩,⟨Z2575,(R Z7032 u70 70),Z2575,Z2575⟩,⟨Z3472,Z7629,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z7781,(R u65 Z117 65)⟩,⟨Z1165,(R Z5382 u84 84),Z1165,Z1165⟩,⟨Z1996,Z6638,Z1996,Z1996⟩,⟨Z2811,Z7248,Z2811,Z2811⟩⟩,⟨⟨Z344,Z4356,Z344,Z344⟩,⟨Z1419,(R (R (R Z5688 u48 48) u91 91) u112 112),Z1419,Z1419⟩,⟨Z2202,Z6834,Z2202,Z2202⟩,⟨(R u43 Z3015 43),Z7454,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4818 u87 87),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1584,Z5978,Z1584,Z1584⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6949 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3258,Z7541,Z3258,Z3258⟩⟩,⟨⟨Z959,(R (R Z5050 u48 48) u112 112),Z959,Z959⟩,⟨(R u107 Z1815 107),Z6344,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2649 u60 60),Z7085,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3525,Z7704,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z165,Z3823,Z7798,Z165⟩,⟨(R u88 (R Z1253 u84 84) 88),(R (R (R Z5449 u48 48) u91 91) u112 112),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z2046,(R Z6716 u70 70),Z2046,Z2046⟩,⟨Z2841,Z7282,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4571 u48 48) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1489,(R (R Z5756 u48 48) u112 112),Z1489,Z1489⟩,⟨(R u107 Z2233 107),Z6852,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3092 124),Z7472,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4871 u48 48) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1622 u87 87),(R Z6044 u70 70),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2512 113),(R Z6984 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3320,Z7579,Z3320,Z3320⟩⟩,⟨⟨Z1009,(R Z5234 u87 87),Z1009,Z1009⟩,⟨Z1864,Z6426,Z1864,Z1864⟩,⟨(R u49 Z2694 49),Z7129,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3577,Z7730,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3653,Z7752,(R u65 Z29 65)⟩,⟨Z1095,(R (R Z5293 u48 48) u112 112),Z1095,Z1095⟩,⟨(R u109 Z1924 109),Z6538,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2756,Z7171,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z232 65),Z3880,Z7832,(R u65 Z232 65)⟩,⟨(R u26 Z1315 26),(R (R (R Z5546 u48 48) u87 87) u112 112),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2081,Z6785,Z2081,Z2081⟩,⟨Z2872,Z7415,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z498 78),(R Z4716 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1518,(R (R Z5797 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u45 Z2300 45),Z6880,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),Z7500,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4954 u91 91),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u88 Z1666 88),Z6140,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u49 Z2532 49),(R Z7007 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3388,Z7604,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,Z7769,(R u65 Z65 65)⟩,⟨Z1130,(R (R Z5353 u84 84) u91 91),Z1130,Z1130⟩,⟨Z1972,Z6596,Z1972,Z1972⟩,⟨Z2787,Z7214,Z2787,Z2787⟩⟩,⟨⟨Z320,Z4108,Z320,Z320⟩,⟨Z1361,(R Z5583 u87 87),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6803,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),Z7442,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4791 u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1572,(R Z5852 u126 126),Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R Z6935 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3220,Z7528,Z3220,Z3220⟩⟩,⟨⟨(R u26 Z894 26),Z5012,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1771,Z6314,Z1771,Z1771⟩,⟨(R u113 Z2602 113),Z7043,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3495,Z7689,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7785,(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),(R Z5389 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2020,Z6654,Z2020,Z2020⟩,⟨Z2818,Z7254,Z2818,Z2818⟩⟩,⟨⟨(R Z351 u87 87),(R (R (R Z4402 u48 48) u87 87) u112 112),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1427 26),(R (R (R Z5701 u48 48) u91 91) u112 112),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2212 43),Z6840,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7458,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4839 u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1588,Z6000,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6958 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3263,Z7545,Z3263,Z3263⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5198 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u107 Z1828 107),Z6358,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2654 u60 60),Z7092,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3539,Z7708,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z174,Z3827,Z7804,Z174⟩,⟨(R u26 Z1258 26),(R (R Z5476 u48 48) u112 112),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2050,(R Z6724 u70 70),Z2050,Z2050⟩,⟨Z2846,Z7292,Z2846,Z2846⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4630 u48 48) u112 112),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1496,(R Z5766 u126 126),Z1496,Z1496⟩,⟨(R u107 Z2237 107),Z6856,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3096 124),Z7477,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4887 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u16 Z1628 16),(R Z6062 u70 70),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2516 113),(R Z6991 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,Z7587,Z3328,Z3328⟩⟩,⟨⟨Z1042,(R Z5257 u91 91),Z1042,Z1042⟩,⟨Z1874,Z6438,Z1874,Z1874⟩,⟨(R u113 Z2714 113),Z7136,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3593,Z7735,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7740,(R u1 Z18 1)⟩,⟨Z1064,Z5269,Z1064,Z1064⟩,⟨Z1879,Z6494,Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z7141,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3854,Z7813,(R Z188 u84 84)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R (R Z5501 u48 48) u112 112) u126 126),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2059,Z6739,Z2059,Z2059⟩,⟨Z2857,Z7403,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4656 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1501,Z5773,Z1501,Z1501⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,⟨(R u124 Z3101 124),Z7482,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4922,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u16 Z1637 16),(R Z6072 u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2521 113),(R Z6996 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,Z7592,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,Z7757,(R u1 Z36 1)⟩,⟨Z1104,(R (R Z5306 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1939,Z6562,Z1939,Z1939⟩,⟨Z2770,Z7193,Z2770,Z2770⟩⟩,⟨⟨Z263,Z3885,Z7839,Z263⟩,⟨(R u26 Z1320 26),(R (R (R Z5554 u48 48) u87 87) u112 112),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2091,Z6790,Z2091,Z2091⟩,⟨Z2878,Z7420,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z519 43),Z4745,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1526 26),(R (R Z5810 u48 48) u112 112),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 Z2312 45),(R Z6892 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3171,Z7516,Z3171,Z3171⟩⟩,⟨⟨(R u16 Z794 16),(R Z4971 u87 87),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6182,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7015 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3436,Z7617,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7774,Z88⟩,⟨(R Z1146 u70 70),(R (R (R Z5368 u48 48) u84 84) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1986,Z6612,Z1986,Z1986⟩,⟨Z2803,Z7238,Z2803,Z2803⟩⟩,⟨⟨Z325,(R (R (R Z4296 u48 48) u84 84) u112 112),Z325,Z325⟩,⟨Z1383,(R Z5664 u91 91),Z1383,Z1383⟩,⟨Z2177,Z6812,Z2177,Z2177⟩,⟨(R u26 Z2953 26),Z7447,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z593,(R (R Z4797 u84 84) u126 126),Z593,Z593⟩,⟨Z1577,(R (R Z5865 u48 48) u112 112),Z1577,Z1577⟩,⟨(R u109 Z2328 109),(R Z6940 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,Z7533,Z3237,Z3237⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5031 u48 48) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1779,Z6324,Z1779,Z1779⟩,⟨(R u113 Z2613 113),Z7072,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3505,Z7695,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3810,Z7790,Z158⟩,⟨(R u88 Z1243 88),(R Z5399 u84 84),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2029,Z6688,Z2029,Z2029⟩,⟨Z2834,Z7263,Z2834,Z2834⟩⟩,⟨⟨Z357,Z4516,Z357,Z357⟩,⟨Z1467,(R (R Z5727 u48 48) u112 112),Z1467,Z1467⟩,⟨(R u43 Z2225 43),Z6845,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3080 124),Z7463,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4858,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1601,Z6012,Z1601,Z1601⟩,⟨(R u49 Z2505 49),(R Z6965 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3279,Z7558,Z3279,Z3279⟩⟩,⟨⟨Z993,(R (R Z5223 u87 87) u91 91),Z993,Z993⟩,⟨Z1850,Z6398,Z1850,Z1850⟩,⟨Z2666,Z7106,Z2666,Z2666⟩,⟨Z3564,Z7720,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7744,(R u65 Z22 65)⟩,⟨Z1077,(R Z5275 u126 126),Z1077,Z1077⟩,⟨Z1886,Z6504,Z1886,Z1886⟩,⟨Z2743,Z7148,Z2743,Z2743⟩⟩,⟨⟨(R Z192 u84 84),Z3873,Z7818,(R Z192 u84 84)⟩,⟨(R u26 Z1308 26),(R (R (R (R Z5527 u48 48) u87 87) u91 91) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2068,Z6758,Z2068,Z2068⟩,⟨(R Z2864 u24 24),Z7407,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z455,Z4680,Z455,Z455⟩,⟨Z1507,(R (R (R Z5781 u48 48) u112 112) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2270 107),Z6870,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,Z7486,Z3105,Z3105⟩⟩,⟨⟨Z750,(R Z4941 u84 84),Z750,Z750⟩,⟨Z1652,(R Z6086 u70 70),Z1652,Z1652⟩,⟨(R u49 Z2525 49),(R Z7000 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3372,Z7596,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,Z7762,(R u1 Z41 1)⟩,⟨Z1114,(R (R Z5331 u84 84) u87 87),Z1114,Z1114⟩,⟨Z1950,Z6570,Z1950,Z1950⟩,⟨Z2779,Z7198,Z2779,Z2779⟩⟩,⟨⟨(R Z271 u14 14),(R Z4004 u91 91),Z7847,(R Z271 u14 14)⟩,⟨(R u26 Z1324 26),(R (R (R Z5567 u48 48) u87 87) u112 112),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2099 u112 112),Z6795,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u88 Z2884 88),Z7435,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u107 Z542 107),Z4774,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1534,(R (R (R Z5830 u48 48) u112 112) u126 126),Z1534,Z1534⟩,⟨(R u109 Z2316 109),(R Z6907 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3179,Z7521,Z3179,Z3179⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4992 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1749,Z6296,Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R Z7027 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,Z7626,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z113,Z3738,Z7778,Z113⟩,⟨Z1162,(R (R (R Z5377 u48 48) u84 84) u112 112),Z1162,Z1162⟩,⟨(R Z1993 u70 70),Z6628,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2808,Z7244,Z2808,Z2808⟩⟩,⟨⟨Z333,(R (R Z4350 u48 48) u112 112),Z333,Z333⟩,⟨(R u26 Z1415 26),(R (R (R Z5675 u48 48) u91 91) u112 112),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2197,Z6830,Z2197,Z2197⟩,⟨(R u124 Z2986 124),Z7451,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z606,(R Z4815 u87 87),Z606,Z606⟩,⟨Z1581,Z5970,Z1581,Z1581⟩,⟨(R u45 Z2337 45),(R Z6944 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3246,Z7537,Z3246,Z3246⟩⟩,⟨⟨Z941,(R (R Z5042 u48 48) u112 112),Z941,Z941⟩,⟨Z1784,Z6334,Z1784,Z1784⟩,⟨Z2626,Z7077,Z2626,Z2626⟩,⟨Z3519,Z7701,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z162,Z3817,Z7795,Z162⟩,⟨(R u88 (R (R Z1250 u84 84) u87 87) 88),(R (R (R Z5411 u48 48) u84 84) u112 112),(R u88 (R (R Z1250 u84 84) u87 87) 88),(R u88 (R (R Z1250 u84 84) u87 87) 88)⟩,⟨Z2041,Z6706,Z2041,Z2041⟩,⟨(R Z2838 u87 87),Z7277,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4548 u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1483,(R (R (R Z5745 u48 48) u112 112) u126 126),Z1483,Z1483⟩,⟨(R u107 Z2229 107),Z6849,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3087 124),Z7467,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4867,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1619 u87 87) u91 91),Z6028,(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u113 Z2509 113),(R Z6969 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3314 u112 112) u126 126),Z7565,(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z1003,(R Z5228 u87 87),Z1003,Z1003⟩,⟨Z1858,Z6418,Z1858,Z1858⟩,⟨Z2681,Z7126,Z2681,Z2681⟩,⟨Z3572,Z7726,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z7748,(R u65 Z26 65)⟩,⟨(R Z1091 u87 87),(R (R Z5287 u48 48) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,Z6530,Z1890,Z1890⟩,⟨Z2750,Z7162,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3877,Z7826,(R u1 Z200 1)⟩,⟨(R u26 Z1312 26),(R Z5541 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2076,Z6782,Z2076,Z2076⟩,⟨Z2869,Z7412,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4704 u48 48) u112 112) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1515,(R (R Z5791 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u107 Z2277 107),Z6875,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3143 109),Z7492,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4947 u48 48) u84 84) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1660 88),Z6118,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2529 49),(R Z7004 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3380,Z7600,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,Z7766,(R u1 Z45 1)⟩,⟨(R u88 Z1123 88),(R (R (R Z5338 u84 84) u87 87) u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1962,Z6586,Z1962,Z1962⟩,⟨(R Z2784 u126 126),Z7205,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z308,(R Z4076 u91 91),Z308,Z308⟩,⟨(R u26 Z1328 26),(R (R (R (R Z5579 u48 48) u87 87) u112 112) u126 126),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6800,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2916,Z7439,Z2916,Z2916⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4785 u84 84) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u78 Z1553 78),(R (R (R Z5845 u48 48) u112 112) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2320 109),(R Z6916 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,Z7525,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5001 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,Z6308,Z1768,Z1768⟩,⟨(R u49 Z2576 49),(R Z7033 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,Z7631,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,Z7782,(R u65 Z118 65)⟩,⟨Z1166,(R Z5383 u84 84),Z1166,Z1166⟩,⟨Z2006,Z6642,Z2006,Z2006⟩,⟨Z2812,Z7249,Z2812,Z2812⟩⟩,⟨⟨(R Z347 u87 87),(R Z4364 u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1421,(R (R (R Z5693 u48 48) u91 91) u112 112),Z1421,Z1421⟩,⟨Z2203,Z6837,Z2203,Z2203⟩,⟨(R u43 Z3018 43),Z7455,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4821 u48 48) u87 87) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1585,Z5994,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6950 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3260,Z7542,Z3260,Z3260⟩⟩,⟨⟨Z960,(R Z5056 u126 126),Z960,Z960⟩,⟨(R u107 Z1818 107),Z6346,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u60 60),Z7086,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3531,Z7705,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z166,Z3824,Z7799,Z166⟩,⟨Z1254,(R (R Z5459 u48 48) u112 112),Z1254,Z1254⟩,⟨Z2047,(R Z6718 u70 70),Z2047,Z2047⟩,⟨Z2842,Z7286,Z2842,Z2842⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4572 u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1490,(R Z5759 u126 126),Z1490,Z1490⟩,⟨(R u107 Z2234 107),Z6853,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3093 124),Z7473,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4875,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z6046 u70 70),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2513 113),(R Z6986 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3321,Z7584,Z3321,Z3321⟩⟩,⟨⟨(R Z1010 u24 24),(R Z5247 u91 91),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1866,Z6430,Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z7132,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3579,Z7732,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,Z7753,(R u65 Z30 65)⟩,⟨Z1100,(R Z5296 u126 126),Z1100,Z1100⟩,⟨(R u109 Z1925 109),Z6540,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2757,Z7188,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z3881,Z7833,(R u65 Z233 65)⟩,⟨(R u26 Z1316 26),(R Z5547 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2082,Z6786,Z2082,Z2082⟩,⟨(R u88 Z2873 88),Z7416,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z500,(R Z4737 u87 87),Z500,Z500⟩,⟨Z1519,Z5798,Z1519,Z1519⟩,⟨(R u45 Z2301 45),Z6882,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),Z7512,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z776,Z4955,Z776,Z776⟩,⟨(R u88 Z1669 88),Z6160,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2549 113),(R Z7008 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3390,Z7608,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,Z7770,(R u65 Z69 65)⟩,⟨(R u88 Z1132 88),(R (R (R (R Z5358 u48 48) u84 84) u91 91) u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1975,Z6597,Z1975,Z1975⟩,⟨Z2795,Z7216,Z2795,Z2795⟩⟩,⟨⟨Z321,(R (R Z4234 u48 48) u112 112),Z321,Z321⟩,⟨Z1365,(R (R Z5586 u87 87) u126 126),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6805,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),Z7443,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,(R Z4792 u84 84),Z579,Z579⟩,⟨Z1573,(R (R Z5853 u48 48) u112 112),Z1573,Z1573⟩,⟨(R u109 Z2324 109),(R Z6936 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3232,Z7529,Z3232,Z3232⟩⟩,⟨⟨(R u26 Z898 26),(R (R Z5016 u48 48) u112 112),(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1772,Z6316,Z1772,Z1772⟩,⟨(R u113 Z2603 113),Z7044,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3496,Z7690,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7786,(R u65 Z128 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z5392 u48 48) u84 84) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2021,Z6658,Z2021,Z2021⟩,⟨Z2819,Z7255,Z2819,Z2819⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4404 u48 48) u87 87) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1430,(R (R Z5712 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u43 Z2213 43),Z6841,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7459,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4844 u48 48) u91 91) u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1589,Z6002,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6960 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3264,Z7550,Z3264,Z3264⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5201 u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1833,Z6366,Z1833,Z1833⟩,⟨(R u124 Z2659 124),Z7093,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3540,Z7710,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z176,Z3829,Z7806,Z176⟩,⟨(R u26 Z1260 26),(R (R Z5483 u48 48) u112 112),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2052,(R Z6725 u70 70),Z2052,Z2052⟩,⟨Z2848,Z7398,Z2848,Z2848⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4632 u48 48) u112 112),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1497,Z5767,Z1497,Z1497⟩,⟨(R u107 Z2238 107),Z6857,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3097 124),Z7478,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z4889 u48 48) u112 112),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1629,(R Z6064 u70 70),Z1629,Z1629⟩,⟨(R u113 Z2517 113),(R Z6992 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,Z7588,Z3337,Z3337⟩⟩,⟨⟨Z1044,Z5258,Z1044,Z1044⟩,⟨Z1875,Z6440,Z1875,Z1875⟩,⟨(R u113 Z2718 113),Z7137,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3595,Z7736,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38876 ok38876)
